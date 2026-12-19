// Part of this repository: the v5z membership verifier as a contract. Adapted from leanVM
// (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6, file
// crates/membership/evm/src/quotient.rs, through the earlier membership contract (`quotient.rs` here, removed); new
// here: v5z's reduction, transcript name and stream, the entry by calldata's length (no selector); with leanPCS (leanVM
// `10a632c8`), 40-byte roots; since 2026-12-19 (`docs/night/eipfaithful.md`) the PIOP contract of a leanPCS proof
// frame (the EIP draft's model): its input the frame's resolved claim and transcript, the circuit's commitment in its
// code (no storage, no owner, no `setIndexCommitment`), `pcs_statement` of its three claims returned. MIT OR
// Apache-2.0; see AGENTS.md.
//! The membership verifier (`quotient::v5z::verifier::reduce`, `docs/membership/V5Z.md`) as the PIOP contract of a
//! leanPCS proof frame (the EIP draft, `docs/night/eipfaithful.md`), its ABI, and its deployment.
//!
//! The recorder runs v5z's `reduce` and the graph is compiled. The contract ([`contract`]) returns the EIP draft's
//! `pcs_statement` of the three leanPCS claims a proof leaves ([`pcs_claims`], in order: the witness claim on `W`, the
//! wiring claim on the circuit's commitment, the copy claim on `T`), which `LEANPCS_VERIFIER` compares with the frame's
//! statement and the block proves; without it ([`claims_contract`]), it returns the commitments and the claims. The
//! circuit's commitment (the wiring table's root and out-of-domain answer) is a constant of its code: one contract a
//! circuit, so that it runs in EIP-8141's pure context (no storage).
//!
//! # The proof frame
//!
//! `data = claim || statement (40) || transcript`, [`frame`]: `claim = 32 || 64 || piop || y || root` (the key the
//! contract's address, no `piop_key`; the message the membership statement), `statement` the claims' `pcs_statement`,
//! the transcript [`TRANSCRIPT_LEN`] (248) bytes. The contract's input is the claim then the transcript,
//! [`INPUT_LEN`] (346) bytes:
//!
//! | bytes      | what                                                                                          |
//! |------------|-----------------------------------------------------------------------------------------------|
//! | `0..2`     | `32, 64`: the key's and the message's lengths                                                 |
//! | `2..34`    | `piop`, the key: the contract's address, then 12 zero bytes (an empty `piop_key`)             |
//! | `34..66`   | `y`                                                                                           |
//! | `66..98`   | `root`                                                                                        |
//! | `98..178`  | the roots of `W`'s commitment and of `T`'s, 40 bytes each                                     |
//! | `178..346` | the proof's seven other scalars, 24 bytes each, big-endian, in the stream's order: `W`'s and `T`'s out-of-domain answers, `X`, `C`, `S`, `next_u`, `next_v` |
//!
//! The transcript's label absorbs the whole claim (`quotient::v5z::verifier::label`: the name `membership-v5d`, the
//! circuit's commitment, the claim) before any challenge. The contract reverts on input of another length, on value,
//! on a claim's lengths other than `32, 64`, and on a proof the verifier rejects; otherwise it returns the statement,
//! 40 bytes. A contract trusting the proof tests `HASCLAIM(LEANPCS_VERIFIER, p, 98)` on the claim, never the PIOP
//! contract's.
//!
//! **Deployment**: the creation code ([`init_code`]), no argument; one contract a circuit commitment.

use evm_link::machine::Chain;
use pcs_claim::lean_pcs::PcsClaim;
use pcs_claim::{element_bytes, element_of};
use primitives::field::F192;
use quotient::opening::{Claim, Commitment};
use quotient::statement::{MSG_AT, Statement};
use quotient::transcript::{Proof, TranscriptError, halves_root, root_halves};
use quotient::v5z::verifier::{Claims, Commitments, Reduced, reduce, stream};
use quotient::v5z::{NAME, table_vars};
use revm::primitives::Address;

use crate::codegen::{CLAIM_BYTES, COMMITMENT, Ending, ROOT_BYTES, SCALAR_BYTES, SCALARS, Word, compile};
pub use crate::codegen::{Contract, creation_code};
use crate::contract::Recorder;
use crate::record::{Graph, Sym, record};

/// An element as a contract holds it, a word: limb 0 lowest, the top 64 bits zero.
pub fn element_word(x: F192) -> [u8; 32] {
    evm_link::op::word([x.c0, x.c1, x.c2])
}

/// The proof's scalars that are not roots' halves: the two out-of-domain answers and the five revealed values (v5c: `X`, `C`, `S`, `next_u`, `next_v`).
pub const INPUTS: usize = stream::LEN - 4;

/// The contract's input's length: the resolved claim, two roots, the other scalars.
pub const INPUT_LEN: usize = SCALARS + SCALAR_BYTES * INPUTS;

/// The transcript's length: the two roots and the other scalars.
pub const TRANSCRIPT_LEN: usize = INPUT_LEN - CLAIM_BYTES;

/// Where the stream holds the roots' halves.
const ROOT_SCALARS: [usize; 4] = [
    stream::WITNESS_ROOT,
    stream::WITNESS_ROOT + 1,
    stream::TABLE_ROOT,
    stream::TABLE_ROOT + 1,
];

/// The contract verifying v5z proofs against the circuit of `2^log_rows` rows committed as `index`: it returns
/// `pcs_statement` of the three claims a proof leaves ([`pcs_claims`], [`statement`]).
pub fn contract(log_rows: usize, index: &Commitment) -> Contract {
    build(log_rows, index, true)
}

/// The same verifier, returning the commitments and the claims ([`decode`]) instead of their statement.
pub fn claims_contract(log_rows: usize, index: &Commitment) -> Contract {
    build(log_rows, index, false)
}

/// The init code deploying `contract`: its creation code.
pub fn init_code(contract: &Contract) -> Vec<u8> {
    creation_code(contract)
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

fn build(log_rows: usize, index: &Commitment, returns_statement: bool) -> Contract {
    let Recorded {
        graph,
        outputs,
        ending,
        inputs,
    } = recorded(log_rows, index, returns_statement);
    compile(NAME, &graph, &outputs, &ending, inputs, index_words(index))
}

/// What a contract is compiled from: the graph the recorder leaves, the words the contract writes (the claims'
/// fields, or what it returns), how it ends, and how many scalars of the proof it reads.
pub(crate) struct Recorded {
    pub(crate) graph: Graph,
    pub(crate) outputs: Vec<Word>,
    pub(crate) ending: Ending,
    pub(crate) inputs: usize,
}

/// What [`contract`] is compiled from (`formal/Evm5` is about this graph). Used by the test that emits it as Lean
/// (`lean5.rs`).
#[cfg(test)]
pub(crate) fn deployed(log_rows: usize, index: &Commitment) -> Recorded {
    recorded(log_rows, index, true)
}

fn recorded(log_rows: usize, index: &Commitment, returns_statement: bool) -> Recorded {
    let ((reduced, read), graph) = record(|| {
        let mut recorder = Recorder::new();
        let reduced = reduce(&mut recorder, log_rows).unwrap_or_else(|_| unreachable!("a recorder rejects nothing"));
        (reduced, recorder.read)
    });
    let Reduced {
        roots,
        oods,
        witness,
        wiring,
        copy,
    } = reduced;
    assert_eq!(read as usize, INPUTS);
    let node = |sym: &Sym| Word::Node(sym.0);
    let (outputs, ending) = if returns_statement {
        // A root in the input as two words: its first 32 bytes, and the word whose top 8 bytes are its last 8.
        let root = |k: usize| {
            let at = COMMITMENT + ROOT_BYTES * k;
            [Word::Calldata(at), Word::Calldata(at + 32)]
        };
        let claim = |root: [Word; 2], ood: Word, (point, value): &(Vec<Sym>, Sym)| evm_link::LeanClaim {
            root,
            ood,
            point: point.iter().map(node).collect(),
            value: node(value),
            frame: 0,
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
        inputs: read as usize,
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

/// A proof's transcript in the frame: the two roots (40 bytes each), then the other scalars in the stream's order. A
/// proof with a root's first scalar past 128 bits, which the Rust verifier rejects, has no transcript (`NotARoot`).
pub fn transcript(proof: &Proof) -> Result<Vec<u8>, TranscriptError> {
    let stream = &proof.stream;
    let mut data = Vec::new();
    for pair in ROOT_SCALARS.chunks(2) {
        let halves = [
            *stream.get(pair[0]).ok_or(TranscriptError::Exhausted)?,
            *stream.get(pair[1]).ok_or(TranscriptError::Exhausted)?,
        ];
        data.extend(halves_root(&halves)?);
    }
    for (i, scalar) in stream.iter().enumerate() {
        if !ROOT_SCALARS.contains(&i) {
            data.extend(element_bytes(*scalar));
        }
    }
    Ok(data)
}

/// The contract's input of a statement and its proof: the resolved claim, then the [`transcript`].
pub fn input(statement: &Statement, proof: &Proof) -> Result<Vec<u8>, TranscriptError> {
    Ok([&statement.resolved_claim()[..], &transcript(proof)?].concat())
}

/// The leanPCS proof frame's `data` of a statement and its proof, its statement `pcs` (the claims' `pcs_statement`):
/// `32 || 64 || piop || y || root || pcs || transcript`.
pub fn frame(statement: &Statement, proof: &Proof, pcs: &[u8; 40]) -> Result<Vec<u8>, TranscriptError> {
    Ok(evm_link::frame::proof_frame(&statement.piop, &statement.msg(), pcs, &transcript(proof)?))
}

/// A statement and proof read back from the contract's input ([`input`]'s inverse; the claim's two length bytes not
/// read).
pub fn parse(input: &[u8]) -> (Statement, Proof) {
    assert_eq!(input.len(), INPUT_LEN);
    let scalar = |i: usize| element_of(input[SCALARS + SCALAR_BYTES * i..][..SCALAR_BYTES].try_into().unwrap());
    let mut stream = Vec::new();
    for k in 0..2 {
        let root: [u8; ROOT_BYTES] = input[COMMITMENT + ROOT_BYTES * k..][..ROOT_BYTES].try_into().unwrap();
        stream.extend(root_halves(&root));
        stream.push(scalar(k));
    }
    stream.extend((2..INPUTS).map(scalar));
    let statement = Statement {
        piop: input[2..MSG_AT].try_into().unwrap(),
        y: input[MSG_AT..MSG_AT + 32].try_into().unwrap(),
        root: input[MSG_AT + 32..MSG_AT + 64].try_into().unwrap(),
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
