// Part of this repository: the v5z membership verifier as a contract. Adapted from leanVM
// (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6, file
// crates/membership/evm/src/quotient.rs, through the earlier membership contract (`quotient.rs` here, removed); new
// here: v5z's reduction, transcript name and stream, the entry by calldata's length (no selector); with leanPCS (leanVM
// `10a632c8`), 40-byte roots; since 2026-12-19 (`docs/frame.md`) the PIOP contract of a leanPCS proof
// frame (the EIP draft's model): its input the frame's resolved claim and transcript, the circuit's commitment in its
// code (no storage, no owner, no `setIndexCommitment`), `pcs_statement` of its three claims returned. MIT OR
// Apache-2.0; see AGENTS.md. Since v5g the transcript is the stream as it is sent, on the PIOPs' one chain, the circuit's
// IV in the code.
//! The membership verifier (`quotient::v5z::verifier::reduce`, `docs/membership.md`) as the PIOP contract of a
//! leanPCS proof frame (the EIP draft, `docs/frame.md`), its ABI, and its deployment.
//!
//! The recorder runs v5z's `reduce` and the graph is compiled. The contract ([`contract`]) returns the EIP draft's
//! `pcs_statement` of the three leanPCS claims a proof leaves ([`pcs_claims`], in order: the witness claim on `W`, the
//! wiring claim on the circuit's commitment, the copy claim on `T`), which `LEANPCS_VERIFIER` compares with the frame's
//! statement and the block proves; without it ([`claims_contract`]), it returns the commitments and the claims. The
//! circuit's commitment (the wiring table's root and out-of-domain answer) is in its code, as the claim's fields and
//! through the transcript's IV: one contract a circuit, so that it runs in EIP-8141's pure context (no storage).
//!
//! # The proof frame
//!
//! `data = claim || statement (40) || transcript`, [`frame`]: `claim = 32 || 40 || piop || msg` (the key the
//! contract's address, no `piop_key`; the message the membership statement, `h40("membership-msg", y || root)`),
//! `statement` the claims' `pcs_statement`, the transcript [`TRANSCRIPT_LEN`] (248) bytes: the proof's stream as it is
//! sent and hashed (a root's 40 bytes, a scalar's 24, big-endian). The contract's input is the claim then the
//! transcript, [`INPUT_LEN`] (322) bytes:
//!
//! | bytes      | what                                                                                |
//! |------------|-------------------------------------------------------------------------------------|
//! | `0..2`     | `32, 40`: the key's and the message's lengths                                       |
//! | `2..34`    | `piop`, the key: the contract's address, then 12 zero bytes (an empty `piop_key`)   |
//! | `34..74`   | `msg`, 40 bytes                                                                     |
//! | `74..138`  | `W`'s commitment: its root (40 bytes), its out-of-domain answer (24)                |
//! | `138..202` | `T`'s commitment, likewise                                                          |
//! | `202..322` | `X`, `C`, `S`, `next_u`, `next_v`, 24 bytes each                                    |
//!
//! The transcript's seed absorbs the whole claim (`quotient::v5z::verifier::label`: the name `membership-v5g`, the
//! circuit's IV, the claim) before any challenge; its three steps absorb the input's bytes `74..138`, `138..202` and
//! `202..322`. The contract reverts on input of another length, on value, on a claim's lengths other than `32, 40`,
//! and on a proof the verifier rejects; otherwise it returns the statement, 40 bytes. A contract trusting the proof
//! tests `HASCLAIM(LEANPCS_VERIFIER, p, 74)` on the claim, never the PIOP contract's.
//!
//! **Deployment**: the creation code ([`init_code`]), no argument; one contract a circuit commitment.
//!
//! **The plain variant v5p** (`quotient::v5z::Variant::Plain`, the ML-DSA-87 benchmark): [`contract_with`], the same
//! ABI and frame, the transcript's name `quotient-v5p-plain` and v5p's claims. [`claims_contract`] and [`decode`] are
//! v5z's.

use evm_link::machine::Chain;
use pcs_claim::lean_pcs::PcsClaim;
use pcs_claim::{element_bytes, element_of};
use primitives::field::F192;
use quotient::opening::{Claim, Commitment};
use quotient::statement::{MSG_AT, MSG_BYTES, Statement};
use quotient::transcript::{Proof, TranscriptError, halves_root, root_halves};
use quotient::v5z::verifier::{Claims, Commitments, Reduced, iv, reduce_with, stream};
use quotient::v5z::{Variant, table_vars};
use revm::primitives::Address;

pub use crate::codegen::Contract;
use crate::codegen::{CLAIM_BYTES, Ending, ROOT_BYTES, SCALAR_BYTES, TRANSCRIPT, Word, compile};
use crate::contract::Recorder;
use crate::record::{Graph, Sym, record};

/// Where the stream holds the roots' first halves: `W`'s and `T`'s.
const ROOTS: [usize; 2] = [stream::WITNESS_ROOT, stream::TABLE_ROOT];

/// The transcript's length: the two roots and the other scalars.
pub const TRANSCRIPT_LEN: usize = ROOTS.len() * ROOT_BYTES + SCALAR_BYTES * (stream::LEN - 2 * ROOTS.len());

/// The contract's input's length: the resolved claim, then the transcript.
pub const INPUT_LEN: usize = CLAIM_BYTES + TRANSCRIPT_LEN;

/// Where the transcript holds the stream's scalar `j`: 24 bytes a scalar, a root's first half 16.
const fn byte_at(j: usize) -> usize {
    let mut at = SCALAR_BYTES * j;
    let mut k = 0;
    while k < ROOTS.len() {
        if ROOTS[k] < j {
            at -= SCALAR_BYTES - (ROOT_BYTES - SCALAR_BYTES);
        }
        k += 1;
    }
    at
}

/// Where the input holds the commitments' roots, `W`'s and `T`'s.
const ROOT_AT: [usize; 2] = [TRANSCRIPT + byte_at(ROOTS[0]), TRANSCRIPT + byte_at(ROOTS[1])];

/// The contract verifying v5z proofs against the circuit of `2^log_rows` rows committed as `index`: it returns
/// `pcs_statement` of the three claims a proof leaves ([`pcs_claims`], [`statement`]).
pub fn contract(log_rows: usize, index: &Commitment) -> Contract {
    contract_with(Variant::Zk, log_rows, index)
}

/// [`contract`] for either variant: the same ABI and frame; the plain variant's transcript name and claims
/// (`quotient::v5z::Variant`, `quotient::v5z::verifier::reduce_with`).
pub fn contract_with(variant: Variant, log_rows: usize, index: &Commitment) -> Contract {
    build(variant, log_rows, index, true)
}

/// The same verifier, returning the commitments and the claims ([`decode`]) instead of their statement.
pub fn claims_contract(log_rows: usize, index: &Commitment) -> Contract {
    build(Variant::Zk, log_rows, index, false)
}

/// The init code deploying `contract`: it reverts on value or on any argument, else returns the code.
pub fn init_code(contract: &Contract) -> Vec<u8> {
    evm_link::creation_code(&contract.code)
}

/// The circuit's commitment as two words: its 64 bytes, `root (40) || ood (24)`, as a claim encodes them.
pub fn index_words(index: &Commitment) -> [[u8; 32]; 2] {
    let bytes = [&index.root[..], &element_bytes(index.ood)].concat();
    [bytes[..32].try_into().unwrap(), bytes[32..].try_into().unwrap()]
}

/// Deploy `contract` on `chain` by a transaction: its address, unless the creation failed, and the transaction's init
/// code and execution gas.
pub fn deploy(chain: &mut Chain, contract: &Contract) -> (Option<Address>, (Vec<u8>, u64)) {
    let init = init_code(contract);
    let (address, outcome) = chain.deploy(&init);
    (address, (init, outcome.execution))
}

fn build(variant: Variant, log_rows: usize, index: &Commitment, returns_statement: bool) -> Contract {
    let Recorded {
        graph,
        outputs,
        ending,
        read,
    } = recorded(variant, log_rows, index, returns_statement);
    compile(variant.name(), &iv(index), &graph, &outputs, &ending, read)
}

/// What a contract is compiled from: the graph the recorder leaves, the words the contract writes (the claims'
/// fields, or what it returns), how it ends, and the input's bytes it reads (all: [`INPUT_LEN`]).
pub(crate) struct Recorded {
    pub(crate) graph: Graph,
    pub(crate) outputs: Vec<Word>,
    pub(crate) ending: Ending,
    pub(crate) read: usize,
}

/// What [`contract`] is compiled from: the graph `lean5.rs` writes as Lean (`formal/Spec/Membership/Data/Graph.lean`,
/// which `Membership.Contract.contractIsVerifier` proves equal to the verifier).
#[cfg(test)]
pub(crate) fn deployed(log_rows: usize, index: &Commitment) -> Recorded {
    recorded(Variant::Zk, log_rows, index, true)
}

fn recorded(variant: Variant, log_rows: usize, index: &Commitment, returns_statement: bool) -> Recorded {
    let ((reduced, read), graph) = record(|| {
        let mut recorder = Recorder::new();
        let reduced = reduce_with(variant, &mut recorder, log_rows)
            .unwrap_or_else(|_| panic!("2^{log_rows} rows: a size {variant:?} does not support"));
        (reduced, recorder.cursor)
    });
    let Reduced {
        roots,
        oods,
        witness,
        wiring,
        copy,
    } = reduced;
    assert_eq!(read, INPUT_LEN);
    let node = |sym: &Sym| Word::Node(sym.0);
    let (outputs, ending) = if returns_statement {
        // A root in the input as two words: its first 32 bytes, and the word whose top 8 bytes are its last 8.
        let root = |k: usize| [Word::Calldata(ROOT_AT[k]), Word::Calldata(ROOT_AT[k] + 32)];
        let claim = |root: [Word; 2], ood: Word, (point, value): &(Vec<Sym>, Sym)| evm_link::LeanClaim {
            root,
            ood,
            point: point.iter().map(node).collect(),
            value: node(value),
        };
        // The circuit's commitment as two constants: the root's first 32 bytes, then its last 8 and the answer, which
        // is the root's tail word and the answer's word at once.
        let [head, tail] = index_words(index);
        let (head, tail) = (Word::Index(0, head), Word::Index(1, tail));
        let (words, claims) = evm_link::lean_claim_outputs(&[
            claim(root(0), node(&oods[0]), &witness),
            claim([head, tail], tail, &wiring),
            claim(root(1), node(&oods[1]), &copy),
        ]);
        (words, Ending::Statement(claims))
    } else {
        let mut outputs: Vec<Word> = Vec::new();
        for (root, ood) in roots.iter().zip(&oods) {
            outputs.extend(root.iter().map(node));
            outputs.push(node(ood));
        }
        for (point, value) in [&witness, &wiring, &copy] {
            outputs.extend(point.iter().chain([value]).map(node));
        }
        (outputs, Ending::Return)
    };
    Recorded {
        graph,
        outputs,
        ending,
        read,
    }
}

/// The PCS claims whose statement [`contract`] returns, in order: those a proof leaves
/// ([`quotient::v5z::verifier::verify`]) on their commitments, as [`quotient::v5z::verifier::verify_openings`]
/// opens them.
pub fn pcs_claims(index: &Commitment, commitments: &Commitments, claims: &Claims) -> Vec<PcsClaim> {
    claims.pcs_claims(index, commitments).to_vec()
}

/// The statement [`contract`] returns: `pcs_statement` of [`pcs_claims`].
pub fn statement(index: &Commitment, commitments: &Commitments, claims: &Claims) -> [u8; 40] {
    pcs_claim::lean_pcs::pcs_statement(&pcs_claims(index, commitments, claims))
}

/// A proof's transcript in the frame: its stream as it is sent and hashed, a root's 40 bytes, a scalar's 24. A proof
/// with a root's first scalar past 128 bits, which the Rust verifier rejects, has no transcript (`NotARoot`).
pub fn transcript(proof: &Proof) -> Result<Vec<u8>, TranscriptError> {
    let stream = &proof.stream;
    if stream.len() != stream::LEN {
        return Err(if stream.len() < stream::LEN {
            TranscriptError::Exhausted
        } else {
            TranscriptError::Trailing
        });
    }
    let mut data = Vec::with_capacity(TRANSCRIPT_LEN);
    let mut j = 0;
    while j < stream::LEN {
        if ROOTS.contains(&j) {
            data.extend(halves_root(&[stream[j], stream[j + 1]])?);
            j += 2;
        } else {
            data.extend(element_bytes(stream[j]));
            j += 1;
        }
    }
    Ok(data)
}

/// The contract's input of a statement and its proof: the resolved claim, then the [`transcript`].
pub fn input(statement: &Statement, proof: &Proof) -> Result<Vec<u8>, TranscriptError> {
    Ok([&statement.resolved_claim()[..], &transcript(proof)?].concat())
}

/// The leanPCS proof frame's `data` of a statement and its proof, its statement `pcs` (the claims' `pcs_statement`):
/// `32 || 40 || piop || msg || pcs || transcript`.
pub fn frame(statement: &Statement, proof: &Proof, pcs: &[u8; 40]) -> Result<Vec<u8>, TranscriptError> {
    Ok(evm_link::frame::proof_frame(
        &statement.piop,
        &statement.msg,
        pcs,
        &transcript(proof)?,
    ))
}

/// A statement and proof read back from the contract's input ([`input`]'s inverse; the claim's two length bytes not
/// read).
pub fn parse(input: &[u8]) -> (Statement, Proof) {
    assert_eq!(input.len(), INPUT_LEN);
    let mut stream = Vec::with_capacity(stream::LEN);
    let mut j = 0;
    while j < stream::LEN {
        let at = TRANSCRIPT + byte_at(j);
        if ROOTS.contains(&j) {
            stream.extend(root_halves(input[at..at + ROOT_BYTES].try_into().unwrap()));
            j += 2;
        } else {
            stream.push(element_of(input[at..at + SCALAR_BYTES].try_into().unwrap()));
            j += 1;
        }
    }
    let statement = Statement {
        piop: input[2..MSG_AT].try_into().unwrap(),
        msg: input[MSG_AT..MSG_AT + MSG_BYTES].try_into().unwrap(),
    };
    (statement, Proof { stream })
}

/// What [`claims_contract`] returned: the two commitments and the three claims.
pub fn decode(output: &[u8], log_rows: usize) -> Option<(Commitments, Claims)> {
    let words: Vec<F192> = output
        .as_chunks::<32>()
        .0
        .iter()
        .map(|word| (word[..8] == [0; 8]).then(|| element_of(word[8..].try_into().unwrap())))
        .collect::<Option<_>>()?;
    // The witness claim's point is `W`'s masked layout's (`m + 2` coordinates), the others' their tables'.
    let [w, wiring, table] = table_vars(log_rows);
    let mut rest = &words[..];
    let mut take = |n: usize| {
        let (head, tail) = rest.split_at_checked(n)?;
        rest = tail;
        Some(head.to_vec())
    };
    let mut commitment = || {
        let c = take(3)?;
        Some(Commitment {
            root: halves_root(&[c[0], c[1]]).ok()?,
            ood: c[2],
        })
    };
    let (witness_c, table_c) = (commitment()?, commitment()?);
    let mut claim = |vars: usize| {
        let mut point = take(vars + 1)?;
        let value = point.pop()?;
        Some(Claim { point, value })
    };
    let (witness, wiring, copy) = (claim(w)?, claim(wiring)?, claim(table)?);
    rest.is_empty().then_some(())?;
    Some((
        Commitments {
            witness: witness_c,
            table: table_c,
        },
        Claims { witness, wiring, copy },
    ))
}

#[cfg(test)]
#[path = "v5z_tests.rs"]
mod tests;
