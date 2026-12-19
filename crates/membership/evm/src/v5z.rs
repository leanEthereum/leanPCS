// Part of this repository: the v5z membership verifier as a contract. Adapted from leanVM
// (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6, file
// crates/membership/evm/src/quotient.rs, through the earlier membership contract (`quotient.rs` here, removed: its
// ABI, deployment and `setIndexCommitment` moved here unchanged); new here: v5z's reduction, transcript name and
// stream, the checks of the declared claims, the entry by calldata's length (no selector), the index commitment in
// storage; with leanPCS (leanVM `10e6fd15`), 40-byte roots and the claims' list's 40-byte `K320` payload. MIT OR
// Apache-2.0; see AGENTS.md.
//! The membership verifier (`quotient::v5z::verifier::reduce`, `docs/membership/V5Z.md`) as a contract, its ABI,
//! and its deployment.
//!
//! The recorder runs v5z's `reduce` and the graph is compiled. The contract ([`contract`]) checks that its
//! transaction declares the three leanPCS claims a proof leaves ([`pcs_claims`]: `crates/pcs_claim`'s `lean_pcs`) in
//! its frame of PCS claims (`evm_link::machine`: its one 40-byte payload `K320(claim_1 || claim_2 || claim_3)`, since
//! 2026-12-19, `docs/night/listhash.md`), and returns the word 1; without the
//! checks
//! ([`claims_contract`]), it returns the commitments and the claims. Its code depends on the circuit's size alone:
//! the circuit's commitment (the wiring table's root and out-of-domain answer) is in storage, where its owner can
//! change it.
//!
//! # ABI
//!
//! **The verifier**: `(bytes32 y, bytes32 root, bytes proof)` **packed**, no selector, then the index of the
//! transaction's frame of PCS claims: calldata is exactly [`CALLDATA_LEN`] (313) bytes,
//!
//! | bytes      | what                                                                                          |
//! |------------|-----------------------------------------------------------------------------------------------|
//! | `0..32`    | `y`                                                                                           |
//! | `32..64`   | `root`                                                                                        |
//! | `64..144`  | the roots of `W`'s commitment and of `T`'s, 40 bytes each                                     |
//! | `144..312` | the proof's seven other scalars, 24 bytes each, big-endian, in the stream's order: `W`'s and `T`'s out-of-domain answers, `X`, `C`, `S`, `next_u`, `next_v` |
//! | `312`      | the index of the transaction's frame of PCS claims                                            |
//!
//! `proof` is bytes `64..312`, as [`calldata`] writes them. The contract reverts on calldata of another length, on
//! value, and on a proof the verifier rejects or whose claims the transaction does not declare (the frame byte 312
//! names must be a dependency verification frame of PCS claims of `1 + 40` bytes, and its payload the `K320` of the
//! three claims' encodings concatenated, in order: the witness claim on `W`, the wiring claim on the circuit's commitment, the copy
//! claim on `T`);
//! otherwise it returns [`VERIFIED`], the word 1, as `abi.encode(true)`. It writes nothing, so a `STATICCALL` will
//! do:
//!
//! ```solidity
//! (bool ok, bytes memory ret) = verifier.staticcall(abi.encodePacked(y, root, proof, uint8(frameIndex)));
//! require(ok && ret.length == 32 && abi.decode(ret, (bool)));
//! ```
//!
//! **`setIndexCommitment(bytes32 indexRoot, bytes32 indexOod)`**, selector [`SET_INDEX`], ABI-encoded (68 bytes, not
//! the verifier's length): from the owner, with no value, it stores the circuit's commitment in slots 0 and 1 and
//! returns nothing; otherwise it reverts. The owner is fixed at deployment; an owner of 0 fixes the commitment for
//! good. The two words are the commitment's 64 bytes ([`index_words`]): `indexRoot` the root's first 32 bytes,
//! `indexOod` its last 8 then the out-of-domain answer's 24 (the ABI's names kept).
//!
//! **Deployment**: `constructor(bytes32 indexRoot, bytes32 indexOod, address owner)`. The init code ([`init_code`])
//! is the creation code, then the three arguments ABI-encoded (96 bytes); it stores the circuit's commitment (its two
//! words, [`index_words`]) in slots 0 and 1, writes `owner` into the code, and reverts on value or on arguments of
//! another length.

use evm_link::machine::Chain;
use pcs_claim::lean_pcs::PcsClaim;
use pcs_claim::{element_bytes, element_of};
use primitives::field::F192;
use quotient::opening::{Claim, Commitment};
use quotient::statement::Statement;
use quotient::transcript::{Proof, TranscriptError, halves_root, root_halves};
use quotient::v5z::verifier::{Claims, Commitments, Reduced, reduce, stream};
use quotient::v5z::{NAME, table_vars};
use revm::primitives::Address;

use crate::codegen::{COMMITMENT, Ending, ROOT_BYTES, SCALAR_BYTES, SCALARS, Word, compile};
pub use crate::codegen::{Contract, SET_INDEX, creation_code};
use crate::contract::Recorder;
use crate::record::{Graph, Sym, record};

/// An element as a contract holds it, a word: limb 0 lowest, the top 64 bits zero.
pub fn element_word(x: F192) -> [u8; 32] {
    evm_link::op::word([x.c0, x.c1, x.c2])
}

/// What the contract returns on a proof it accepts: the word 1, `abi.encode(true)`.
pub const VERIFIED: [u8; 32] = {
    let mut word = [0; 32];
    word[31] = 1;
    word
};

/// The proof's scalars that are not roots' halves: the two out-of-domain answers and the five revealed values (v5c: `X`, `C`, `S`, `next_u`, `next_v`).
pub const INPUTS: usize = stream::LEN - 4;

/// The verifying calldata's length: the statement, two roots, the other scalars, the frame's index.
pub const CALLDATA_LEN: usize = SCALARS + SCALAR_BYTES * INPUTS + 1;

/// Where the stream holds the roots' halves.
const ROOT_SCALARS: [usize; 4] = [
    stream::WITNESS_ROOT,
    stream::WITNESS_ROOT + 1,
    stream::TABLE_ROOT,
    stream::TABLE_ROOT + 1,
];

/// The contract verifying v5z proofs against the circuit of `2^log_rows` rows whose commitment the deployment
/// stores: it reverts unless its transaction declares the three claims a proof leaves ([`pcs_claims`]), and returns
/// [`VERIFIED`].
pub fn contract(log_rows: usize) -> Contract {
    build(log_rows, true)
}

/// The same verifier, returning the commitments and the claims ([`decode`]) instead of checking them.
pub fn claims_contract(log_rows: usize) -> Contract {
    build(log_rows, false)
}

/// The init code deploying `contract` (either of the two above) for the circuit committed as `index`, owned by
/// `owner`: its creation code, then the constructor's three arguments.
pub fn init_code(contract: &Contract, index: &Commitment, owner: Address) -> Vec<u8> {
    let [root, ood] = index_words(index);
    [&creation_code(contract)[..], &root, &ood, owner.into_word().as_slice()].concat()
}

/// The circuit's commitment as the two storage words: its 64 bytes, `root (40) || ood (24)`, as a claim encodes them.
pub fn index_words(index: &Commitment) -> [[u8; 32]; 2] {
    let bytes = [&index.root[..], &element_bytes(index.ood)].concat();
    [bytes[..32].try_into().unwrap(), bytes[32..].try_into().unwrap()]
}

/// Deploy `contract` on `chain` for the circuit committed as `index`, owned by `owner`, by a transaction: its
/// address, unless the creation failed, and the transaction's init code and execution gas.
pub fn deploy(
    chain: &mut Chain,
    contract: &Contract,
    index: &Commitment,
    owner: Address,
) -> (Option<Address>, (Vec<u8>, u64)) {
    let init = init_code(contract, index, owner);
    let (address, outcome) = chain.deploy(&init);
    (address, (init, outcome.execution))
}

fn build(log_rows: usize, declared: bool) -> Contract {
    let Recorded {
        graph,
        outputs,
        ending,
        inputs,
    } = recorded(log_rows, declared);
    compile(NAME, &graph, &outputs, &ending, inputs)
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
pub(crate) fn deployed(log_rows: usize) -> Recorded {
    recorded(log_rows, true)
}

fn recorded(log_rows: usize, declared: bool) -> Recorded {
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
    let (outputs, ending) = if declared {
        // A root in calldata as two words: its first 32 bytes, and the word whose top 8 bytes are its last 8.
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
        // The circuit's commitment in its two slots: the root's first 32 bytes, then its last 8 and the answer, which
        // is the root's tail word and the answer's word at once.
        let (words, claims) = evm_link::lean_claim_outputs(&[
            claim(root(0), node(&oods[0]), &witness),
            claim([Word::StoredRoot, Word::StoredOod], Word::StoredOod, &wiring),
            claim(root(1), node(&oods[1]), &copy),
        ]);
        (words, Ending::Declared(claims))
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

/// The PCS claims [`contract`] checks declared, in order: those a proof leaves
/// ([`quotient::v5z::verifier::verify`]) on their commitments, as [`quotient::v5z::verifier::verify_openings`]
/// opens them.
pub fn pcs_claims(index: &Commitment, commitments: &Commitments, claims: &Claims) -> Vec<PcsClaim> {
    claims.pcs_claims(index, commitments).to_vec()
}

/// The calldata of `setIndexCommitment(index)`.
pub fn set_index_calldata(index: &Commitment) -> Vec<u8> {
    let [root, ood] = index_words(index);
    [&SET_INDEX[..], &root, &ood].concat()
}

/// The index of the transaction's frame of PCS claims that calldata names ([`calldata`]): the first frame.
pub const PCS_FRAME: u8 = 0;

/// A statement and its proof as calldata verifying them: the statement, the two roots (40 bytes each), the other
/// scalars in the stream's order, then the frame's index ([`PCS_FRAME`]). A proof with a root's first scalar past 128
/// bits, which the Rust verifier rejects, has no calldata (`NotARoot`).
pub fn calldata(statement: &Statement, proof: &Proof) -> Result<Vec<u8>, TranscriptError> {
    let stream = &proof.stream;
    let mut data = [&statement.y[..], &statement.root].concat();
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
    data.push(PCS_FRAME);
    Ok(data)
}

/// A statement and proof read back from the verifier's arguments ([`calldata`]'s inverse, without the frame's index).
pub fn parse(arguments: &[u8]) -> (Statement, Proof) {
    assert_eq!(arguments.len(), CALLDATA_LEN - 1);
    let scalar = |i: usize| {
        element_of(
            arguments[SCALARS + SCALAR_BYTES * i..][..SCALAR_BYTES]
                .try_into()
                .unwrap(),
        )
    };
    let mut stream = Vec::new();
    for k in 0..2 {
        let root: [u8; ROOT_BYTES] = arguments[COMMITMENT + ROOT_BYTES * k..][..ROOT_BYTES]
            .try_into()
            .unwrap();
        stream.extend(root_halves(&root));
        stream.push(scalar(k));
    }
    stream.extend((2..INPUTS).map(scalar));
    let statement = Statement {
        y: arguments[..32].try_into().unwrap(),
        root: arguments[32..64].try_into().unwrap(),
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
mod tests {
    use std::sync::LazyLock;

    use super::*;
    use crate::codegen::{INDEX_OOD_SLOT, INDEX_ROOT_SLOT};
    use evm_link::machine::{CALLER, DEPLOYER, Frame, PcsFrame, transaction_gas};
    use quotient::circuit::{LOG_ROWS, membership, membership_inputs};
    use quotient::statement::{DEPTH, Secret};
    use quotient::v5z::circuit::HalfCircuit;
    use quotient::v5z::index::Index;
    use quotient::v5z::prover::prove_with_seed;
    use quotient::v5z::verifier::{label, open, verify, verify_openings};
    use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};
    use revm::primitives::{TxKind, U256};

    /// Who may change the circuit's commitment.
    const OWNER: Address = Address::with_last_byte(0x0e);

    /// The deployed circuit on the half domain, its index and its commitment, made once for all the proofs.
    static CIRCUIT: LazyLock<(HalfCircuit, Index, Commitment)> = LazyLock::new(|| {
        let circuit = HalfCircuit::of(&membership());
        let index = Index::new(&circuit);
        let commitment = Commitment::of(index.commit());
        (circuit, index, commitment)
    });

    /// A full-size v5z membership proof; its openings checked if `open_too`.
    fn proof(rng: &mut StdRng, open_too: bool) -> (Commitment, Statement, Proof) {
        let mut bytes = || std::array::from_fn(|_| rng.next_u64() as u8);
        let secret = Secret {
            x: bytes(),
            siblings: std::array::from_fn::<_, DEPTH, _>(|_| bytes()),
            directions: 0x5A3C_96F0,
        };
        let statement = secret.statement();
        let (circuit, index, commitment) = &*CIRCUIT;
        let cells = membership().cells(&membership_inputs(&secret));
        let seed = std::array::from_fn(|_| rng.next_u64() as u8);
        let proved = prove_with_seed(circuit, index, commitment, &statement, &cells, &seed);
        if open_too {
            let openings = open(proved.tables, &proved.claims, index);
            assert_eq!(
                verify_openings(LOG_ROWS, commitment, &proved.commitments, &proved.claims, &openings),
                Ok(())
            );
        }
        (*commitment, statement, proved.proof)
    }

    /// The tests' proof (its openings verified), made once for all of them.
    static HONEST: LazyLock<(Commitment, Statement, Proof)> =
        LazyLock::new(|| proof(&mut StdRng::seed_from_u64(0xE8), true));

    fn deployed(contract: &Contract, index: &Commitment) -> (Chain, Address) {
        let mut chain = Chain::default();
        let (address, _) = deploy(&mut chain, contract, index, OWNER);
        (chain, address.expect("a deployment"))
    }

    fn block_of(claims: &[PcsClaim]) -> PcsFrame {
        PcsFrame::k320(claims.iter().map(PcsClaim::encode))
    }

    /// A block declaring the claims the Rust verifier leaves, if it leaves any.
    fn block_for(index: &Commitment, statement: &Statement, proof: &Proof) -> PcsFrame {
        match verify(index, statement, proof, LOG_ROWS) {
            Ok((commitments, claims)) => block_of(&pcs_claims(index, &commitments, &claims)),
            Err(_) => PcsFrame::default(),
        }
    }

    /// The seed's layout is v5z's label: the name (14 bytes), the circuit's commitment, the statement.
    #[test]
    fn label_is_the_seeds_layout() {
        let some = Commitment {
            root: [0xa5; 40],
            ood: F192::new(1, 2, 3),
        };
        let statement = Statement {
            y: [0x11; 32],
            root: [0x22; 32],
        };
        let expected = [
            NAME,
            &some.root,
            &element_bytes(some.ood),
            &statement.y,
            &statement.root,
        ]
        .concat();
        assert_eq!(label(&some, &statement), expected);
        assert_eq!(NAME.len(), 14);
    }

    /// `calldata` and `parse` are inverse, and the stream's layout is what [`ROOT_SCALARS`] and [`INPUTS`] say.
    #[test]
    fn calldata_round_trips() {
        let (_, statement, proof) = HONEST.clone();
        assert_eq!(proof.stream.len(), stream::LEN);
        let data = calldata(&statement, &proof).unwrap();
        assert_eq!((data.len(), data[CALLDATA_LEN - 1]), (CALLDATA_LEN, PCS_FRAME));
        assert_eq!(CALLDATA_LEN, 313);
        let (back, again) = parse(&data[..CALLDATA_LEN - 1]);
        assert_eq!((back, again.stream), (statement, proof.stream));
    }

    /// The contract without its checks and the Rust verifier leave the same commitments and claims: on the honest
    /// proof, on every calldata byte but the frame's index flipped at bit 0 and at bit 7 (statement, roots, every
    /// scalar), and the contract reverts on calldata of another length.
    #[test]
    fn contract_is_the_verifier() {
        let (index, statement, proof) = HONEST.clone();
        let (chain, address) = deployed(&claims_contract(LOG_ROWS), &index);
        let data = calldata(&statement, &proof).unwrap();
        let returned = |data: &[u8]| {
            let output = chain.call(address, data, &PcsFrame::default()).output;
            output.as_deref().and_then(|output| decode(output, LOG_ROWS))
        };
        let expected = verify(&index, &statement, &proof, LOG_ROWS).expect("a reduction");
        assert_eq!(returned(&data), Some(expected.clone()));
        for byte in 0..CALLDATA_LEN - 1 {
            for bit in [0x01, 0x80] {
                let mut other = data.clone();
                other[byte] ^= bit;
                let (statement, proof) = parse(&other[..CALLDATA_LEN - 1]);
                let rust = verify(&index, &statement, &proof, LOG_ROWS).ok();
                assert!(rust.as_ref() != Some(&expected), "{byte} {bit}");
                assert_eq!(returned(&other), rust, "{byte} {bit}");
            }
        }
        let mut long = data.clone();
        long.push(0);
        let none = PcsFrame::default();
        assert!(chain.call(address, &long, &none).output.is_none());
        assert!(chain.call(address, &data[..data.len() - 1], &none).output.is_none());
    }

    /// The `next_u` that makes the copy claim's denominator `ζ + D_u D_v(s)` vanish: `D_u D_v` is affine in it (`α`,
    /// `s` drawn before it), read off the copy claim's last two coordinates (`ζ/(1 + ζ)`, `D_u D_v/(ζ + D_u D_v)`) at
    /// two choices of it.
    fn degenerate_next_u(index: &Commitment, statement: &Statement, proof: &Proof) -> F192 {
        let at = |next_u: F192| {
            let mut stream = proof.stream.clone();
            stream[stream::NEXT] = next_u;
            let (_, claims) = verify(index, statement, &Proof { stream }, LOG_ROWS).expect("a reduction");
            let point = &claims.copy.point;
            let (t, kappa) = (point[point.len() - 2], point[point.len() - 1]);
            let zeta = t * (F192::ONE + t).inv();
            (kappa * zeta * (F192::ONE + kappa).inv(), zeta)
        };
        let n1 = proof.stream[stream::NEXT];
        let n2 = n1 + F192::ONE;
        let ((d1, zeta), (d2, _)) = (at(n1), at(n2));
        n1 + (zeta + d1) * ((n1 + n2) * (d1 + d2).inv())
    }

    /// A proof driven to `ζ + D_u D_v(s) = 0` by its `next_u`: the Rust verifier returns `Degenerate`, both contracts
    /// revert (against the honest frame too); one value off it, they agree with the Rust verifier again.
    #[test]
    fn a_degenerate_proof_reverts() {
        let (index, statement, proof) = HONEST.clone();
        let mut stream = proof.stream.clone();
        stream[stream::NEXT] = degenerate_next_u(&index, &statement, &proof);
        let degenerate = Proof { stream };
        assert_eq!(
            verify(&index, &statement, &degenerate, LOG_ROWS).err(),
            Some(quotient::scalar::VerifyError::Degenerate)
        );
        let data = calldata(&statement, &degenerate).unwrap();
        let (claims_chain, claims_at) = deployed(&claims_contract(LOG_ROWS), &index);
        assert!(
            claims_chain
                .call(claims_at, &data, &PcsFrame::default())
                .output
                .is_none()
        );
        let (chain, address) = deployed(&contract(LOG_ROWS), &index);
        let honest = block_for(&index, &statement, &proof);
        assert!(chain.call(address, &data, &honest).output.is_none());
        assert!(chain.call(address, &data, &PcsFrame::default()).output.is_none());

        let mut off = degenerate.clone();
        off.stream[stream::NEXT] += F192::ONE;
        let expected = verify(&index, &statement, &off, LOG_ROWS).expect("a reduction");
        let data = calldata(&statement, &off).unwrap();
        let output = claims_chain.call(claims_at, &data, &PcsFrame::default()).output;
        assert_eq!(output.and_then(|output| decode(&output, LOG_ROWS)), Some(expected));
        let block = block_for(&index, &statement, &off);
        assert_eq!(chain.call(address, &data, &block).output, Some(VERIFIED.to_vec()));
    }

    /// The contract succeeds, returning the word 1, exactly when the frame declares the three claims the Rust verifier
    /// leaves, in order: the honest proof with its frame; the frame's attacks (claims missing, swapped, on another
    /// commitment, of another value, an extra one); every calldata byte flipped at bit 0 and at bit 7 against the
    /// honest frame (rejected) and against its own claims (as the Rust verifier).
    #[test]
    fn contract_checks_the_declared_claims() {
        let (index, statement, proof) = HONEST.clone();
        let (chain, address) = deployed(&contract(LOG_ROWS), &index);
        let data = calldata(&statement, &proof).unwrap();
        let succeeds = |data: &[u8], block: &PcsFrame| {
            let output = chain.call(address, data, block).output;
            assert!(output.as_ref().is_none_or(|output| *output == VERIFIED));
            output.is_some()
        };
        let honest = block_for(&index, &statement, &proof);
        assert!(succeeds(&data, &honest));

        let (commitments, claims) = verify(&index, &statement, &proof, LOG_ROWS).expect("a reduction");
        let all = pcs_claims(&index, &commitments, &claims);
        assert!(!succeeds(&data, &PcsFrame::default()));
        for missing in 0..all.len() {
            let mut some = all.clone();
            some.remove(missing);
            assert!(!succeeds(&data, &block_of(&some)), "{missing}");
        }
        for (i, j) in [(0, 1), (0, 2), (1, 2)] {
            let mut swapped = all.clone();
            swapped.swap(i, j);
            assert!(!succeeds(&data, &block_of(&swapped)), "{i} {j}");
        }
        // Each claim on another commitment: `W`'s and `T`'s exchanged, the wiring claim on `W`.
        for (k, root) in [
            (0, commitments.table.root),
            (1, commitments.witness.root),
            (2, commitments.witness.root),
        ] {
            let mut elsewhere = all.clone();
            elsewhere[k].root = root;
            assert!(!succeeds(&data, &block_of(&elsewhere)), "{k}");
        }
        for k in 0..all.len() {
            let mut valued = all.clone();
            valued[k].value += F192::ONE;
            assert!(!succeeds(&data, &block_of(&valued)), "{k}");
            let mut answered = all.clone();
            answered[k].ood += F192::ONE;
            assert!(!succeeds(&data, &block_of(&answered)), "{k}");
            let mut moved = all.clone();
            moved[k].point[0] += F192::ONE;
            assert!(!succeeds(&data, &block_of(&moved)), "{k}");
        }
        // The claims declared twice in the list, or with a claim more; each claim in a payload of its own (the format
        // before 2026-12-19: a frame of `1 + 40 · 3` bytes); the claims split over two frames.
        let twice = [&all[..], &all[..]].concat();
        assert!(!succeeds(&data, &block_of(&twice)));
        let mut more = all.clone();
        more.push(all[0].clone());
        assert!(!succeeds(&data, &block_of(&more)));
        let mut per_claim = vec![evm_link::op::PCS_SCHEME];
        all.iter().for_each(|c| per_claim.extend(c.payload()));
        let mut old = PcsFrame::default();
        old.before = vec![Frame { mode: honest.mode, data: per_claim }];
        assert!(!succeeds(&data, &old));
        let mut split = block_of(&all[..2]);
        split.then([all[2].encode()]);
        assert!(!succeeds(&data, &split));
        // Another frame named: none there. The frame of another mode or scheme. The claims in a frame after another,
        // the calldata naming the first, then the right one.
        let mut elsewhere = data.clone();
        elsewhere[CALLDATA_LEN - 1] = 1;
        assert!(!succeeds(&elsewhere, &honest));
        let mut moded = honest.clone();
        moded.mode ^= 1;
        assert!(!succeeds(&data, &moded));
        let mut schemed = honest.clone();
        schemed.scheme ^= 1;
        assert!(!succeeds(&data, &schemed));
        let mut later = honest.clone();
        later.before.push(Frame {
            mode: honest.mode,
            data: vec![honest.scheme; 1 + 40],
        });
        assert!(!succeeds(&data, &later));
        assert!(succeeds(&elsewhere, &later));

        for byte in 0..CALLDATA_LEN - 1 {
            for bit in [0x01, 0x80] {
                let mut other = data.clone();
                other[byte] ^= bit;
                assert!(!succeeds(&other, &honest), "{byte} {bit}");
                let (statement, proof) = parse(&other[..CALLDATA_LEN - 1]);
                let verifies = verify(&index, &statement, &proof, LOG_ROWS).is_ok();
                assert_eq!(
                    succeeds(&other, &block_for(&index, &statement, &proof)),
                    verifies,
                    "{byte} {bit}"
                );
            }
        }
    }

    /// The frame's length is checked, exactly `1 + 40` (`evm_link::pcs_frame_check`): `FRAMEDATALOAD` pads with zeros,
    /// so without it a frame cut inside its payload would pass when the payload's missing bytes are zero (the final
    /// review's attack, M1), and bytes after the payload would pass too. Here the honest frame's bytes are
    /// kept and its last bytes zeroed then cut (the bytes the contract reads unchanged, but for the zeroed ones), cut,
    /// or lengthened: all rejected.
    #[test]
    fn frame_length_is_exact() {
        let (index, statement, proof) = HONEST.clone();
        let (chain, address) = deployed(&contract(LOG_ROWS), &index);
        let data = calldata(&statement, &proof).unwrap();
        let honest = block_for(&index, &statement, &proof);
        let raw = honest.data();
        assert_eq!(raw.len(), 1 + 40);
        let accepts = |frame: Vec<u8>| {
            let mut pcs = PcsFrame::default();
            pcs.before = vec![Frame {
                mode: honest.mode,
                data: frame,
            }];
            pcs.mode = 0;
            chain.call(address, &data, &pcs).output == Some(VERIFIED.to_vec())
        };
        assert!(accepts(raw.clone()), "the honest frame's bytes, as frame 0");
        let n = raw.len();
        for zeros in [1, 2, 8, 9, 40] {
            // Zeroed and cut: what `FRAMEDATALOAD` reads of the cut frame is the zeroed frame, which declares another
            // payload; the zeroed frame itself is rejected for its payload, the cut one for its length.
            let mut zeroed = raw.clone();
            zeroed[n - zeros..].fill(0);
            assert!(!accepts(zeroed.clone()), "{zeros} bytes zeroed");
            assert!(!accepts(zeroed[..n - zeros].to_vec()), "{zeros} zero bytes cut");
            assert!(!accepts(raw[..n - zeros].to_vec()), "{zeros} bytes cut");
        }
        for junk in [1, 7, 32, 40] {
            assert!(!accepts([&raw[..], &vec![0; junk][..]].concat()), "{junk} zero bytes appended");
            assert!(!accepts([&raw[..], &vec![0xee; junk][..]].concat()), "{junk} bytes appended");
        }
        assert!(!accepts(vec![evm_link::op::PCS_SCHEME]), "no payload");
        assert!(!accepts(vec![]), "an empty frame");
    }

    /// Two proofs in one transaction, each in its own frame of PCS claims, the calldata's last byte naming it: two
    /// membership proofs (frames 0 and 1, each accepted with its own index and rejected with the other's), and a
    /// membership proof beside another application's frame of PCS claims (a list of six claims), before or after it.
    #[test]
    fn two_proofs_one_transaction() {
        let (index, statement, proof) = HONEST.clone();
        let (other_statement, other_proof) = {
            let (other_index, other_statement, other_proof) = self::proof(&mut StdRng::seed_from_u64(0xE9), false);
            assert_eq!(other_index, index, "one circuit");
            (other_statement, other_proof)
        };
        let (chain, address) = deployed(&contract(LOG_ROWS), &index);
        let with_index = |statement: &Statement, proof: &Proof, frame: u8| {
            let mut data = calldata(statement, proof).unwrap();
            *data.last_mut().unwrap() = frame;
            data
        };
        let accepts = |data: &[u8], pcs: &PcsFrame| chain.call(address, data, pcs).output == Some(VERIFIED.to_vec());
        let (a, b) = (block_for(&index, &statement, &proof), block_for(&index, &other_statement, &other_proof));
        let mut both = b.clone();
        both.before = a.frames();
        for (k, (s, p)) in [(&statement, &proof), (&other_statement, &other_proof)].into_iter().enumerate() {
            assert!(accepts(&with_index(s, p, k as u8), &both), "proof {k} with its frame's index");
            assert!(!accepts(&with_index(s, p, 1 - k as u8), &both), "proof {k} with the other's");
            assert!(!accepts(&with_index(s, p, 2), &both), "proof {k} naming no frame");
        }
        // Another application's frame of PCS claims (a list of six claims), after the membership frame or before it.
        let foreign = PcsFrame::k320((0..6).map(|j| vec![0x5a + j as u8; 8]));
        let mut after = foreign.clone();
        after.before = a.frames();
        assert!(accepts(&with_index(&statement, &proof, 0), &after));
        assert!(!accepts(&with_index(&statement, &proof, 1), &after), "the other frame, another list");
        let mut before = a.clone();
        before.before = foreign.frames();
        assert!(accepts(&with_index(&statement, &proof, 1), &before));
        assert!(!accepts(&with_index(&statement, &proof, 0), &before));
    }

    /// Written by the adversarial review of the deployed benchmark (2026-12-19): **every bit** of every calldata
    /// byte but the frame's index (`contract_is_the_verifier` flips two bits a byte). Flipped, the claims contract
    /// leaves what the Rust verifier leaves, which is never the honest proof's claims (no calldata bit is outside
    /// the transcript or the claims), and the contract rejects it against the honest frame. And the frame's index:
    /// with one frame in the transaction, every other value of the byte is rejected.
    #[test]
    fn every_calldata_bit_is_the_verifiers() {
        let (index, statement, proof) = HONEST.clone();
        let (claims_chain, claims_at) = deployed(&claims_contract(LOG_ROWS), &index);
        let (chain, address) = deployed(&contract(LOG_ROWS), &index);
        let data = calldata(&statement, &proof).unwrap();
        let honest = block_for(&index, &statement, &proof);
        let expected = verify(&index, &statement, &proof, LOG_ROWS).expect("a reduction");
        assert_eq!(chain.call(address, &data, &honest).output, Some(VERIFIED.to_vec()));
        for byte in 0..CALLDATA_LEN - 1 {
            for bit in 0..8 {
                let mut other = data.clone();
                other[byte] ^= 1 << bit;
                let (statement, proof) = parse(&other[..CALLDATA_LEN - 1]);
                let rust = verify(&index, &statement, &proof, LOG_ROWS).ok();
                assert!(rust.as_ref() != Some(&expected), "{byte} {bit}: a bit the claims do not see");
                let output = claims_chain.call(claims_at, &other, &PcsFrame::default()).output;
                assert_eq!(output.as_deref().and_then(|output| decode(output, LOG_ROWS)), rust, "{byte} {bit}");
                assert!(chain.call(address, &other, &honest).output.is_none(), "{byte} {bit}: accepted");
            }
        }
        for frame in 1..=255u8 {
            let mut other = data.clone();
            other[CALLDATA_LEN - 1] = frame;
            assert!(chain.call(address, &other, &honest).output.is_none(), "frame {frame}");
        }
    }

    /// The entry: calldata of exactly the verifier's length, no value; `setIndexCommitment`'s calldata is not a call
    /// of the verifier; the index commitment read from storage, changed by the owner only.
    #[test]
    fn contract_checks_its_entry_and_storage() {
        let (index, statement, proof) = HONEST.clone();
        let contract = contract(LOG_ROWS);
        let (mut chain, address) = deployed(&contract, &index);
        let honest = block_for(&index, &statement, &proof);
        let data = calldata(&statement, &proof).unwrap();
        let succeeds = |chain: &Chain, data: &[u8], block: &PcsFrame| {
            let output = chain.call(address, data, block).output;
            assert!(output.as_ref().is_none_or(|output| *output == VERIFIED));
            output.is_some()
        };
        assert!(succeeds(&chain, &data, &honest));
        let mut other = data.clone();
        other[..4].copy_from_slice(&SET_INDEX);
        assert!(!succeeds(&chain, &other, &honest));
        assert!(!succeeds(&chain, &data[4..], &honest));
        assert!(!succeeds(&chain, &set_index_calldata(&index), &honest));
        assert!(!succeeds(&chain, &[], &honest));
        assert!(
            chain
                .transact(CALLER, address, &data, U256::from(1), &honest)
                .output
                .is_none()
        );
        assert_eq!(
            chain.transact(CALLER, address, &data, U256::ZERO, &honest).output,
            Some(VERIFIED.to_vec())
        );
        assert_eq!(chain.storage(address, INDEX_ROOT_SLOT), index_words(&index)[0]);
        assert_eq!(chain.storage(address, INDEX_OOD_SLOT), index_words(&index)[1]);

        // Another circuit's commitment: the claims contract leaves what the Rust verifier leaves against it.
        let other_index = Commitment {
            ood: index.ood + F192::ONE,
            ..index
        };
        let expected = verify(&other_index, &statement, &proof, LOG_ROWS).expect("a reduction");
        let (returning, at) = deployed(&claims_contract(LOG_ROWS), &other_index);
        let output = returning.call(at, &data, &PcsFrame::default()).output;
        assert_eq!(output.and_then(|output| decode(&output, LOG_ROWS)), Some(expected));
        let other_block = block_for(&other_index, &statement, &proof);
        assert!(!succeeds(&chain, &data, &other_block));

        let none = PcsFrame::default();
        let set = set_index_calldata(&other_index);
        for (from, value) in [(CALLER, 0u64), (DEPLOYER, 0), (OWNER, 1)] {
            assert!(
                chain
                    .transact(from, address, &set, U256::from(value), &none)
                    .output
                    .is_none()
            );
        }
        assert_eq!(
            chain.transact(OWNER, address, &set, U256::ZERO, &none).output,
            Some(vec![])
        );
        assert!(!succeeds(&chain, &data, &honest));
        assert!(succeeds(&chain, &data, &other_block));
    }

    /// The init code deploys the contract with exactly its three arguments and no value; the code fits EIP-170.
    #[test]
    fn deployment_and_size() {
        let contract = contract(LOG_ROWS);
        let index = Commitment {
            root: [0xa7; 40],
            ood: F192::new(5, 6, 7),
        };
        let init = init_code(&contract, &index, OWNER);
        let mut chain = Chain::default();
        let long = [&init[..], &[0]].concat();
        for init in [&init[..init.len() - 1], &long[..], &init[..init.len() - 96]] {
            assert_eq!(chain.deploy(init).0, None, "{}", init.len());
        }
        let (_, created) = chain.run(DEPLOYER, TxKind::Create, &init, U256::from(1), &PcsFrame::default());
        assert_eq!(created, None);
        let (address, _) = chain.deploy(&init);
        assert!(address.is_some());
        assert!(contract.code.len() <= 24_576, "EIP-170: {}", contract.code.len());
        assert!(claims_contract(LOG_ROWS).code.len() <= 24_576, "EIP-170");
    }

    /// The v5z contracts' bytecode, pinned: the Keccak-256 of the deployed contract's code and of the claims
    /// contract's (the deployed contract's re-pinned 2026-12-19: one `K320` of the claims' list,
    /// `docs/night/listhash.md`).
    #[test]
    fn v5z_bytecode_is_pinned() {
        let hex = |code: &[u8]| -> String {
            primitives::hash::hash(code)
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect()
        };
        let codes = [hex(&contract(LOG_ROWS).code), hex(&claims_contract(LOG_ROWS).code)];
        assert_eq!(
            codes,
            [
                "7251725d1a32b008a21c2b51cc6cfad54a5e96b1510fcda5565daa09f72f0ea6",
                "f6d4c78842e02911ddfc9987f45ae02f3f2735aa8405a6107412b5a40e8155d0",
            ]
        );
    }

    /// `n` with a comma every three digits.
    fn grouped(n: u64) -> String {
        let digits = n.to_string();
        let mut out = String::new();
        for (i, digit) in digits.chars().enumerate() {
            if i > 0 && (digits.len() - i).is_multiple_of(3) {
                out.push(',');
            }
            out.push(digit);
        }
        out
    }

    /// What a call costs (`bench.sh` reads its line `BENCH membership`):
    /// `cargo test --release -p evm -- --ignored --nocapture --exact v5z::tests::gas_report`.
    #[test]
    #[ignore]
    fn gas_report() {
        use evm_link::machine::frame_tx_gas;
        let (index, statement, proof) = proof(&mut StdRng::seed_from_u64(0x6A6), false);
        let data = calldata(&statement, &proof).unwrap();
        let block = block_for(&index, &statement, &proof);
        let contract = contract(LOG_ROWS);
        let mut chain = Chain::default();
        let (address, (init, deployment)) = deploy(&mut chain, &contract, &index, OWNER);
        let address = address.expect("a deployment");
        let outcome = chain.call(address, &data, &block);
        assert_eq!(outcome.output, Some(VERIFIED.to_vec()));
        let zeros = data.iter().filter(|&&byte| byte == 0).count();
        println!(
            "calldata   : {} bytes, {zeros} of them zero: statement 64, roots 80, scalars {}, frame 1",
            data.len(),
            SCALAR_BYTES * INPUTS
        );
        println!("FIELD_MUL  : {}", contract.field_muls);
        println!("KECCAK256  : {} (transcript), and two for the claims' list (K320)", contract.hashes);
        println!(
            "claims     : {} declared (witness on W, wiring, copy on T)",
            block.claims().len()
        );
        println!(
            "code       : {} bytes (EIP-170 limit 24,576)",
            grouped(contract.code.len() as u64)
        );
        println!("memory     : {} words", contract.memory_words);
        let gas = block.tx_gas(&data, outcome.execution);
        let piop = frame_tx_gas(&data, outcome.execution, &[], false);
        println!();
        println!("Under EIP-8141 (EIP-7976's floor) with the EIP draft's pcs_gas, without FRAME_TX_INTRINSIC_COST");
        println!(
            "and the per-frame costs; the frame of PCS claims is {} bytes:",
            block.data().len()
        );
        println!("execution {}", grouped(outcome.execution));
        println!(
            "standard  {}  (16/4 a byte of calldata and frame, execution, pcs_gas)",
            grouped(gas.standard)
        );
        println!(
            "floor     {}  (64 a byte of calldata and frame, pcs_gas)",
            grouped(gas.floor)
        );
        println!("gas       {}", grouped(gas.total));
        println!(
            "PIOP      {}  (the PIOP's frame alone: standard {}, floor {})",
            grouped(piop.total),
            grouped(piop.standard),
            grouped(piop.floor)
        );
        println!(
            "BENCH membership calldata={} piop={} claims={} total={}",
            data.len(),
            piop.total,
            block.claims().len(),
            gas.total
        );
        println!(
            "Deployment: init code {} bytes; {} gas ({} without the 21,000)",
            init.len(),
            grouped(transaction_gas(&init, deployment)),
            grouped(transaction_gas(&init, deployment) - 21_000)
        );
    }
}
