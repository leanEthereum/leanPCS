// Part of this repository: adversarial tests (commit 5ff0904), adapted to the entry by calldata's length (no selector),
// the test of calldata dropping a root's third limb turned around; moved from the earlier membership contract to v5z's
// (the degenerate proofs made from the Rust verifier's claims, not the transcript); since 2026-12-19 the PIOP contract
// of a leanPCS proof frame (`docs/frame.md`): its input the resolved claim and the transcript, run in the
// pure context, the statement of its claims returned. MIT OR Apache-2.0; see AGENTS.md.
//! Adversarial tests of the v5z PIOP contract, none of which needs a proof: the contracts' claims and statement are
//! compared with the Rust verifier's on random and tampered inputs, degenerate proofs are built from the Rust
//! verifier's claims, and the bytecode is walked for its stack, jumps, hashes and gas.

use std::collections::BTreeMap;

use evm_link::machine::{Chain, FIELD_MUL_GAS, KECCAKF1600_GAS, Outcome};
use evm_link::op::FIELD_MUL;
use pcs_claim::element_bytes;
use primitives::field::F192;
use quotient::circuit::{PUBLIC_ROWS, PUBLIC_WORDS};
use quotient::domain::point;
use quotient::opening::Commitment;
use quotient::scalar::{Channel, Stream, VerifyError};
use quotient::statement::Statement;
use quotient::transcript::{Proof, STATE_BYTES, TranscriptError, VerifierChain, halves_root, root_halves};
use quotient::v5z::circuit::pins;
use quotient::v5z::verifier::{Reduced, iv, reduce_with, stream, verify};
use quotient::v5z::{NAME, Variant};
use rand::{Rng as _, SeedableRng as _, rngs::StdRng};
use revm::primitives::Address;

use crate::codegen::{Ending, PIOP_KEY_AT, PIOP_KEY_BYTES, ROOT_BYTES, SCALAR_BYTES, TRANSCRIPT, Word, compile};
use crate::contract::Recorder;
use crate::record::{Node, Sym, record};
use crate::v5z::{INPUT_LEN, claims_contract, contract, decode, input, parse, statement};

/// The sizes of circuit the contract takes.
const LOG_ROWS: std::ops::RangeInclusive<usize> = quotient::v5z::MIN_LOG_ROWS..=quotient::v5z::MAX_LOG_ROWS;
/// Gas enough for any run.
const AMPLE: u64 = 1_000_000;
/// Where the input holds the key's `piop_key`, which must be empty.
const PIOP_KEY: std::ops::Range<usize> = PIOP_KEY_AT..PIOP_KEY_AT + PIOP_KEY_BYTES;

fn random_index(rng: &mut StdRng) -> Commitment {
    Commitment {
        root: random_bytes(rng),
    }
}

fn random_bytes<const N: usize>(rng: &mut StdRng) -> [u8; N] {
    std::array::from_fn(|_| rng.random::<u8>())
}

/// A random input: the claim's lengths `32, 40`, then random bytes (the key's address, statement, transcript), the key's
/// `piop_key` empty (12 zero bytes: a nonempty one reverts, `the_piop_key_is_empty`).
fn random_input(rng: &mut StdRng) -> Vec<u8> {
    let mut data: Vec<u8> = [32u8, 40]
        .into_iter()
        .chain((2..INPUT_LEN).map(|_| rng.random::<u8>()))
        .collect();
    data[PIOP_KEY].fill(0);
    data
}

/// Where the input holds the two roots, `W`'s and `T`'s, one after the other.
const ROOT_AT: [usize; 2] = [TRANSCRIPT, TRANSCRIPT + ROOT_BYTES];

/// Where the scalar `next_u` sits in the input: after the claim, the two roots and the revealed values before it.
const NEXT_U_AT: usize = ROOT_AT[1] + ROOT_BYTES + SCALAR_BYTES * (stream::NEXT - stream::ROW_VALUES);

/// The `next_u` that makes the copy claim's denominator `ζ + D_u D_v(s)` vanish, which the Rust verifier rejects as
/// degenerate: the prover controls it through `next_u`, sent after `s` (`D_u D_v(s)` is affine in it; `α`, `s` and so
/// `ζ` are drawn before it), solved for from the copy claim's last two coordinates (`ζ/(1 + ζ)` and
/// `κ = D_u D_v/(ζ + D_u D_v)`) at two values of it.
pub(crate) fn degenerate_next_u(index: &Commitment, statement: &Statement, proof: &Proof, log_rows: usize) -> F192 {
    let at = |next_u: F192| {
        let mut stream = proof.stream.clone();
        stream[stream::NEXT] = next_u;
        let (_, claims) = verify(index, statement, &Proof { stream }, log_rows).expect("a reduction");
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

/// Random input made degenerate by its `next_u` ([`degenerate_next_u`]).
fn degenerate(index: &Commitment, log_rows: usize, rng: &mut StdRng) -> Vec<u8> {
    let (statement, mut proof) = parse(&random_input(rng));
    proof.stream[stream::NEXT] = degenerate_next_u(index, &statement, &proof, log_rows);
    input(&statement, &proof).expect("roots of 128 bits")
}

/// The statement the Rust verifier's claims give on `data`, if it leaves any.
fn rust_statement(index: &Commitment, data: &[u8], log_rows: usize) -> Option<[u8; 40]> {
    let (statement_, proof) = parse(data);
    let (commitments, claims) = verify(index, &statement_, &proof, log_rows).ok()?;
    Some(statement(index, &commitments, &claims))
}

const CLAIMS_AT: Address = Address::with_last_byte(0xc1);
const STATEMENT_AT: Address = Address::with_last_byte(0xc2);

/// The two contracts for a circuit, on a chain: the claims contract at [`CLAIMS_AT`], the contract at
/// [`STATEMENT_AT`].
fn codes(index: &Commitment, log_rows: usize) -> Chain {
    let mut chain = Chain::default();
    chain.install(CLAIMS_AT, &claims_contract(log_rows, index).code);
    chain.install(STATEMENT_AT, &contract(log_rows, index).code);
    chain
}

/// A run of one of the contracts on `data`, in the pure context.
fn call(codes: &Chain, at: Address, data: &[u8]) -> Outcome {
    codes.execute_pure(at, data, AMPLE)
}

/// The verifiers on one input, each check one assertion: the claims contract returns what `verify` leaves; the
/// contract returns the statement of those claims exactly when `verify` accepts, and reverts otherwise.
fn agree(index: &Commitment, log_rows: usize, codes: &Chain, data: &[u8]) -> bool {
    let (statement_, proof) = parse(data);
    let expected = verify(index, &statement_, &proof, log_rows);
    assert_ne!(
        expected.as_ref().err(),
        Some(&VerifyError::Transcript(TranscriptError::NotARoot))
    );
    let returned = call(codes, CLAIMS_AT, data).output;
    assert_eq!(
        returned.as_deref().and_then(|output| decode(output, log_rows)),
        expected.clone().ok(),
        "claims contract, {data:02x?}"
    );
    let own = call(codes, STATEMENT_AT, data).output;
    assert_eq!(
        own,
        rust_statement(index, data, log_rows).map(|s| s.to_vec()),
        "contract, {data:02x?}"
    );
    expected.is_ok()
}

/// Random inputs, at every size of circuit the block knows, with random and extreme index roots.
#[test]
fn random_input_agrees() {
    let mut rng = StdRng::seed_from_u64(0xADD);
    for log_rows in LOG_ROWS {
        let extreme = |byte: u8| Commitment { root: [byte; 40] };
        for index in [extreme(0), extreme(0xff), random_index(&mut rng)] {
            let codes = codes(&index, log_rows);
            let mut extremes: Vec<Vec<u8>> = [0u8, 0xff, 0x80, 0x01]
                .iter()
                .map(|&b| [&[32u8, 40][..], &[b; INPUT_LEN - 2][..]].concat())
                .collect();
            // The claim and the roots all ones, the scalars all zeros, and the reverse.
            let mut mixed = vec![0; INPUT_LEN - 2];
            mixed[..TRANSCRIPT - 2].fill(0xff);
            ROOT_AT.iter().for_each(|&at| mixed[at - 2..at - 2 + ROOT_BYTES].fill(0xff));
            extremes.push([&[32u8, 40][..], &mixed.iter().map(|b| !b).collect::<Vec<_>>()[..]].concat());
            extremes.push([&[32u8, 40][..], &mixed[..]].concat());
            // The key's `piop_key` empty (a nonempty one reverts: `the_piop_key_is_empty`).
            extremes.iter_mut().for_each(|e| e[PIOP_KEY].fill(0));
            let samples = extremes.into_iter().chain((0..200).map(|_| random_input(&mut rng)));
            for data in samples {
                assert!(agree(&index, log_rows, &codes, &data));
            }
        }
    }
}

/// Every single-bit change of an input, at the smallest and the largest circuit: the verifiers agree on every
/// change from the key on, the original's statement is never the changed input's, and every change of the claim's
/// lengths or of the key's empty `piop_key` reverts.
#[test]
fn bit_flips_agree() {
    let mut rng = StdRng::seed_from_u64(0xF11);
    for log_rows in [*LOG_ROWS.start(), *LOG_ROWS.end()] {
        let index = random_index(&mut rng);
        let codes = codes(&index, log_rows);
        let base = random_input(&mut rng);
        let honest = rust_statement(&index, &base, log_rows).expect("a reduction");
        assert_eq!(call(&codes, STATEMENT_AT, &base).output, Some(honest.to_vec()));
        for bit in 0..8 * INPUT_LEN {
            let mut data = base.clone();
            data[bit / 8] ^= 1 << (bit % 8);
            if bit < 16 || PIOP_KEY.contains(&(bit / 8)) {
                // The claim's lengths, or a nonempty `piop_key`: both contracts revert, the Rust verifier rejects.
                assert_eq!(call(&codes, STATEMENT_AT, &data).output, None, "bit {bit}");
                assert_eq!(call(&codes, CLAIMS_AT, &data).output, None, "bit {bit}");
                if bit >= 16 {
                    let (statement_, proof) = parse(&data);
                    assert_eq!(
                        verify(&index, &statement_, &proof, log_rows).err(),
                        Some(VerifyError::Key),
                        "bit {bit}"
                    );
                }
            } else {
                assert!(agree(&index, log_rows, &codes, &data), "bit {bit}");
                assert_ne!(
                    call(&codes, STATEMENT_AT, &data).output,
                    Some(honest.to_vec()),
                    "bit {bit}"
                );
            }
        }
    }
}

const GIVEN_AT: Address = Address::with_last_byte(0xc3);

/// A channel whose challenges are given, not drawn: the statement and the stream read from `reads`.
struct Given<C, S> {
    reads: C,
    challenges: std::vec::IntoIter<S>,
}

impl<S, C: Channel<S>> Channel<S> for Given<C, S> {
    fn statement(&mut self) -> [S; PUBLIC_WORDS] {
        self.reads.statement()
    }

    fn next_root(&mut self) -> Result<[S; 2], TranscriptError> {
        self.reads.next_root()
    }

    fn next(&mut self) -> Result<S, TranscriptError> {
        self.reads.next()
    }

    fn sample(&mut self) -> S {
        self.challenges.next().expect("a challenge")
    }

    fn sample_wide(&mut self, count: usize) -> Vec<S> {
        self.challenges.by_ref().take(count).collect()
    }

    fn finish(&mut self) -> Result<(), TranscriptError> {
        self.reads.finish()
    }
}

/// What a reduction leaves, in the claims contract's order: the roots, then each claim's point and value.
fn words<S: Copy>(reduced: &Reduced<S>) -> Vec<S> {
    let claims = [&reduced.witness, &reduced.wiring, &reduced.copy];
    let claims = claims
        .into_iter()
        .flat_map(|(point, value)| point.iter().chain([value]));
    reduced.roots.iter().flatten().chain(claims).copied().collect()
}

/// The claims contract with the challenges `α, s, t, r` read after the input, 24 bytes each: it returns [`words`].
fn given_contract(variant: Variant, index: &Commitment, log_rows: usize) -> Vec<u8> {
    let (reduced, graph) = record(|| {
        let challenges = (0..4).map(|k| {
            let offset = (INPUT_LEN + SCALAR_BYTES * k) as u16;
            Sym::new(Node::Calldata {
                offset,
                len: SCALAR_BYTES as u8,
            })
        });
        let challenges = challenges.collect::<Vec<_>>().into_iter();
        let mut given = Given {
            reads: Recorder::new(),
            challenges,
        };
        reduce_with(variant, &mut given, log_rows).expect("a supported size")
    });
    let outputs: Vec<Word> = words(&reduced).iter().map(|sym| Word::Node(sym.0)).collect();
    compile(
        NAME,
        &iv(index),
        &graph,
        &outputs,
        &Ending::Return,
        INPUT_LEN + 4 * SCALAR_BYTES,
    )
    .code
}

/// The Rust verifier and [`given_contract`] at the challenges `α, s, t, r` on `data`: the same words, or both reject.
/// The Rust verifier's outcome.
fn agree_at(
    variant: Variant,
    codes: &Chain,
    data: &[u8],
    log_rows: usize,
    challenges: [F192; 4],
) -> Result<(), VerifyError> {
    let (statement_, proof) = parse(data);
    let reads = Stream {
        chain: VerifierChain::new([0; STATE_BYTES], &proof),
        statement: statement_,
    };
    let mut given = Given {
        reads,
        challenges: challenges.to_vec().into_iter(),
    };
    let rust = reduce_with(variant, &mut given, log_rows).map(|reduced| words(&reduced));
    // A word is an element's 24 bytes after 8 zero bytes.
    let expected: Option<Vec<u8>> = (rust.as_ref().ok()).map(|words| {
        words
            .iter()
            .flat_map(|&x| [[0; 8].as_slice(), &element_bytes(x)].concat())
            .collect()
    });
    let calldata = [data, &challenges.map(element_bytes).concat()].concat();
    assert_eq!(call(codes, GIVEN_AT, &calldata).output, expected, "{challenges:?}");
    rust.map(|_| ())
}

/// The one rejection a prover can reach without grinding a hash: both contracts revert where the Rust verifier
/// finds a zero denominator; one bit off, both agree with it again. At given challenges ([`agree_at`]), each other
/// factor of the nonzero check, `Z'(s) = 0` (`s` in the domain: `0`, a pin or another point), `1 + ζ = 0` and
/// `1 + t + s = 0`, makes both reject, in both variants; the random challenges each starts from, both accept with the
/// same claims.
/// No other test reaches the contract's nonzero check: with it compiled out (`ISZERO` and its jump replaced by a
/// `POP`), every other test of the crate passes.
#[test]
fn degenerate_proofs_revert() {
    let mut rng = StdRng::seed_from_u64(0xDE6);
    for log_rows in [*LOG_ROWS.start(), 20, *LOG_ROWS.end()] {
        let index = random_index(&mut rng);
        let codes = codes(&index, log_rows);
        for _ in 0..8 {
            let data = degenerate(&index, log_rows, &mut rng);
            let (statement_, proof) = parse(&data);
            assert_eq!(
                verify(&index, &statement_, &proof, log_rows).err(),
                Some(VerifyError::Degenerate)
            );
            assert!(!agree(&index, log_rows, &codes, &data));
            let mut near = data.clone();
            // `next_u`'s last byte: the scalar the prover chose to make the denominator vanish.
            near[NEXT_U_AT + 23] ^= 1;
            assert!(agree(&index, log_rows, &codes, &near));
        }
    }
    let sizes =
        |variant: Variant| (*LOG_ROWS.start()..=variant.max_log_rows()).map(move |log_rows| (variant, log_rows));
    for (variant, log_rows) in [Variant::Zk, Variant::Plain].into_iter().flat_map(sizes) {
        let h = log_rows + 1;
        let mut codes = Chain::default();
        codes.install(GIVEN_AT, &given_contract(variant, &random_index(&mut rng), log_rows));
        let data = random_input(&mut rng);
        let [alpha, s, t, r] = std::array::from_fn(|_| rng.random::<F192>());
        assert_eq!(agree_at(variant, &codes, &data, log_rows, [alpha, s, t, r]), Ok(()));
        let in_domain = F192::from(point(rng.random_range(1..1 << h)));
        let pin = F192::from(pins().0[rng.random_range(0..PUBLIC_ROWS)]);
        // `Y` has trace 0 in `GF(8)`, so `Z'(1 + Y) = Y^(4^h)` and `ζ = (1 + Y) Y^(4^h) = 1` when `h ≡ 1 (mod 3)`.
        let unit_zeta = (h % 3 == 1).then_some(F192::ONE + F192::Y);
        let cases = [F192::ZERO, in_domain, pin]
            .into_iter()
            .chain(unit_zeta)
            .map(|s| [alpha, s, t, r]);
        for challenges in cases.chain([[alpha, s, F192::ONE + s, r]]) {
            assert_eq!(
                agree_at(variant, &codes, &data, log_rows, challenges),
                Err(VerifyError::Degenerate)
            );
        }
    }
}

/// Input of any other length reverts, whatever it holds.
#[test]
fn other_lengths_revert() {
    let mut rng = StdRng::seed_from_u64(0x1E2);
    let index = random_index(&mut rng);
    let codes = codes(&index, 22);
    let full = random_input(&mut rng);
    assert!(call(&codes, STATEMENT_AT, &full).output.is_some());
    for len in (0..=INPUT_LEN + 64).filter(|&len| len != INPUT_LEN) {
        let mut data = full.clone();
        data.resize(len, 0);
        assert_eq!(call(&codes, CLAIMS_AT, &data).output, None, "{len}");
        assert_eq!(call(&codes, STATEMENT_AT, &data).output, None, "{len}");
    }
}

/// A commitment's word in the input is the word a claim encodes for its root, and roots and words correspond one
/// to one.
#[test]
fn root_words_are_the_input_words() {
    let mut rng = StdRng::seed_from_u64(0x5007);
    for _ in 0..1000 {
        let data = random_input(&mut rng);
        let (statement_, proof) = parse(&data);
        assert_eq!(input(&statement_, &proof), Ok(data.clone()));
        for (i, at) in [(stream::WITNESS_ROOT, ROOT_AT[0]), (stream::TABLE_ROOT, ROOT_AT[1])] {
            let root = halves_root(&[proof.stream[i], proof.stream[i + 1]]).unwrap();
            assert_eq!(root[..], data[at..at + ROOT_BYTES]);
            assert_eq!(root_halves(&root), [proof.stream[i], proof.stream[i + 1]]);
        }
    }
}

/// A proof the Rust verifier rejects for a root's first scalar wider than 128 bits (`NotARoot`) has no input:
/// `input` refuses it rather than drop the third limb, which would make it an input the contract accepts. A root's
/// second scalar (its last 24 bytes) and a proof scalar keep their third limb.
#[test]
fn input_of_a_proof_that_is_not_a_root() {
    let mut rng = StdRng::seed_from_u64(0x2007);
    let index = random_index(&mut rng);
    let data = random_input(&mut rng);
    let (statement_, proof): (Statement, Proof) = parse(&data);
    for at in [stream::WITNESS_ROOT + 1, stream::TABLE_ROOT + 1] {
        let mut wide = proof.clone();
        wide.stream[at].c2 ^= 1;
        let data = input(&statement_, &wide).expect("a root's last 24 bytes");
        assert_eq!(parse(&data).1, wide, "{at}");
    }
    for at in [stream::WITNESS_ROOT, stream::TABLE_ROOT] {
        let mut wide = proof.clone();
        wide.stream[at].c2 = 1;
        assert_eq!(
            verify(&index, &statement_, &wide, 22).err(),
            Some(VerifyError::Transcript(TranscriptError::NotARoot))
        );
        assert_eq!(input(&statement_, &wide), Err(TranscriptError::NotARoot), "{at}");
    }
    let mut wide = proof.clone();
    wide.stream[stream::ROW_VALUES].c2 ^= 1;
    assert_ne!(input(&statement_, &wide).expect("a proof scalar's 192 bits"), data);
}

/// The claim's lengths: anything but `32, 40` reverts, whatever else the input holds (`k = 52, m = 20` keeps the
/// input's length: the key `piop` and `msg`'s first 20 bytes, the message the rest).
#[test]
fn the_claims_lengths_are_checked() {
    let mut rng = StdRng::seed_from_u64(0x0DA7A);
    let index = random_index(&mut rng);
    let codes = codes(&index, 22);
    let data = random_input(&mut rng);
    assert!(call(&codes, STATEMENT_AT, &data).output.is_some());
    for (k, m) in [
        (52, 20),
        (40, 32),
        (32, 39),
        (20, 52),
        (32, 64),
        (0, 0),
        (0xff, 0xff),
        (40, 40),
    ] {
        let mut other = data.clone();
        other[..2].copy_from_slice(&[k, m]);
        assert!(call(&codes, STATEMENT_AT, &other).output.is_none(), "{k} {m}");
        assert!(call(&codes, CLAIMS_AT, &other).output.is_none(), "{k} {m}");
    }
}

/// The key's `piop_key` (its 12 bytes after the address) must be empty: any nonzero byte reverts, in both contracts,
/// whatever its value, and the Rust verifier rejects the same (`VerifyError::Key`).
#[test]
fn the_piop_key_is_empty() {
    let mut rng = StdRng::seed_from_u64(0x0E1E);
    let index = random_index(&mut rng);
    let codes = codes(&index, 22);
    let data = random_input(&mut rng);
    assert!(call(&codes, STATEMENT_AT, &data).output.is_some());
    for at in PIOP_KEY {
        for byte in [0x01u8, 0x80, 0xff] {
            let mut other = data.clone();
            other[at] = byte;
            assert!(call(&codes, STATEMENT_AT, &other).output.is_none(), "{at} {byte}");
            assert!(call(&codes, CLAIMS_AT, &other).output.is_none(), "{at} {byte}");
            let (statement_, proof) = parse(&other);
            assert_eq!(
                verify(&index, &statement_, &proof, 22).err(),
                Some(VerifyError::Key),
                "{at} {byte}"
            );
        }
    }
}

/// What a walk of the straight-line path finds.
#[derive(Debug, Default)]
struct Walk {
    /// Execution gas by opcode, its dynamic part (words copied or hashed, memory) included.
    gas: BTreeMap<&'static str, u64>,
    max_stack: usize,
    memory_words: u64,
    /// The offset of each `KECCAKF1600`.
    permuted: Vec<u64>,
    /// Where each `JUMPI` would go.
    jumps: Vec<u64>,
    end: usize,
}

fn memory_cost(words: u64) -> u64 {
    3 * words + words * words / 512
}

/// Walk `code` from its start to its `STOP` or `RETURN`, no jump taken, pricing each instruction as Cancun (and
/// Prague, Osaka) does, and `KECCAKF1600` as EIP-8563. Offsets and sizes must be pushed constants. Any instruction the
/// pure context forbids (state, calls, frames) panics: the walk knows none.
fn walk(code: &[u8]) -> Walk {
    let mut walk = Walk::default();
    let mut stack: Vec<Option<u64>> = vec![];
    let mut pc = 0;
    let pop = |stack: &mut Vec<Option<u64>>| stack.pop().expect("no underflow");
    let expand = |walk: &mut Walk, offset: Option<u64>, size: Option<u64>| -> u64 {
        let size = size.expect("a constant size");
        if size == 0 {
            return 0;
        }
        let words = (offset.expect("a constant offset") + size).div_ceil(32);
        if words <= walk.memory_words {
            return 0;
        }
        let cost = memory_cost(words) - memory_cost(walk.memory_words);
        walk.memory_words = words;
        cost
    };
    loop {
        let op = code[pc];
        let (name, cost): (&'static str, u64) = match op {
            0x5f => {
                stack.push(Some(0));
                ("PUSH", 2)
            }
            0x60..=0x7f => {
                let n = (op - 0x5f) as usize;
                let bytes = &code[pc + 1..pc + 1 + n];
                let value = (n <= 8).then(|| bytes.iter().fold(0u64, |acc, &b| acc << 8 | b as u64));
                stack.push(value);
                pc += n;
                ("PUSH", 3)
            }
            0x80 => {
                let top = *stack.last().unwrap();
                stack.push(top);
                ("DUP", 3)
            }
            0x81 | 0x82 => {
                let at = stack[stack.len() - 2 - (op - 0x81) as usize];
                stack.push(at);
                ("DUP", 3)
            }
            0x90 | 0x91 => {
                let len = stack.len();
                stack.swap(len - 1, len - 2 - (op - 0x90) as usize);
                ("SWAP", 3)
            }
            FIELD_MUL => {
                pop(&mut stack);
                pop(&mut stack);
                stack.push(None);
                ("FIELD_MUL", FIELD_MUL_GAS)
            }
            0x16..=0x18 | 0x1b | 0x1c => {
                pop(&mut stack);
                pop(&mut stack);
                stack.push(None);
                ("logic", 3)
            }
            0x15 | 0x35 => {
                pop(&mut stack);
                stack.push(None);
                (if op == 0x15 { "ISZERO" } else { "CALLDATALOAD" }, 3)
            }
            0x34 | 0x36 | 0x3d | 0x5a => {
                stack.push(None);
                ("env", 2)
            }
            0x50 => {
                pop(&mut stack);
                ("POP", 2)
            }
            0x51 => {
                let offset = pop(&mut stack);
                let cost = 3 + expand(&mut walk, offset, Some(32));
                stack.push(None);
                ("MLOAD", cost)
            }
            0x52 => {
                let offset = pop(&mut stack);
                pop(&mut stack);
                ("MSTORE", 3 + expand(&mut walk, offset, Some(32)))
            }
            0x53 => {
                let offset = pop(&mut stack);
                pop(&mut stack);
                ("MSTORE8", 3 + expand(&mut walk, offset, Some(1)))
            }
            0x20 => {
                let (offset, size) = (pop(&mut stack), pop(&mut stack));
                let cost = 30 + 6 * size.unwrap().div_ceil(32) + expand(&mut walk, offset, size);
                stack.push(None);
                ("KECCAK256", cost)
            }
            0x21 => {
                let offset = pop(&mut stack);
                walk.permuted.push(offset.expect("a constant offset"));
                ("KECCAKF1600", KECCAKF1600_GAS + expand(&mut walk, offset, Some(200)))
            }
            0x5e => {
                let (dest, src, size) = (pop(&mut stack), pop(&mut stack), pop(&mut stack));
                let far = dest.max(src);
                let cost = 3 + 3 * size.unwrap().div_ceil(32) + expand(&mut walk, far, size);
                ("MCOPY", cost)
            }
            0x37 | 0x39 => {
                let (dest, _, size) = (pop(&mut stack), pop(&mut stack), pop(&mut stack));
                let cost = 3 + 3 * size.unwrap().div_ceil(32) + expand(&mut walk, dest, size);
                (if op == 0x37 { "CALLDATACOPY" } else { "CODECOPY" }, cost)
            }
            0x57 => {
                let dest = pop(&mut stack).expect("a pushed destination");
                pop(&mut stack);
                walk.jumps.push(dest);
                ("JUMPI", 10)
            }
            0x00 => {
                walk.end = pc;
                return walk;
            }
            0xf3 => {
                let (offset, size) = (pop(&mut stack), pop(&mut stack));
                let cost = expand(&mut walk, offset, size);
                *walk.gas.entry("RETURN").or_default() += cost;
                walk.end = pc;
                return walk;
            }
            _ => panic!("opcode {op:#04x} at {pc}"),
        };
        *walk.gas.entry(name).or_default() += cost;
        walk.max_stack = walk.max_stack.max(stack.len());
        pc += 1;
    }
}

/// Where instructions start, as a jump's analysis finds them.
fn boundaries(code: &[u8]) -> Vec<bool> {
    let mut starts = vec![false; code.len()];
    let mut pc = 0;
    while pc < code.len() {
        starts[pc] = true;
        pc += 1 + if (0x60..=0x7f).contains(&code[pc]) {
            (code[pc] - 0x5f) as usize
        } else {
            0
        };
    }
    starts
}

/// The code's straight line: a stack far from its limit, every jump to the one revert, after it, deployable size, the
/// gas revm charges equal to an independent pricing of each instruction, and the hashes of the contract's statement:
/// SHAKE256-320 of each of the three claims' leanPCS encodings after `leanPCS-claim`'s 32-byte `tag32`, then of the
/// statement's `tag32`, the three 40-byte hashes and the count byte (`h40`, a permutation a block of each padded
/// input). Prints both contracts' gas by opcode:
/// `cargo test --release -p evm -- --nocapture gas_by_opcode`.
#[test]
fn gas_by_opcode() {
    let mut rng = StdRng::seed_from_u64(0x6A5);
    for log_rows in LOG_ROWS {
        let index = random_index(&mut rng);
        let returning = claims_contract(log_rows, &index);
        let stating = contract(log_rows, &index);
        let codes = codes(&index, log_rows);
        let data = random_input(&mut rng);
        let mut totals = vec![];
        for (name, compiled, at) in [
            ("returning", &returning, CLAIMS_AT),
            ("statement", &stating, STATEMENT_AT),
        ] {
            let code = &compiled.code;
            let walk = walk(code);
            assert!(walk.max_stack <= 1024);
            assert_eq!(walk.memory_words as usize, compiled.memory_words);
            let starts = boundaries(code);
            let revert = walk.jumps[0] as usize;
            assert!(walk.jumps.iter().all(|&at| at as usize == revert));
            assert!(revert > walk.end && starts[revert]);
            assert_eq!(&code[revert..revert + 4], &[0x5b, 0x5f, 0x5f, 0xfd]);
            assert_eq!(revert + 4, code.len());
            let outcome = call(&codes, at, &data);
            assert!(outcome.output.is_some());
            let total: u64 = walk.gas.values().sum();
            assert_eq!(total, outcome.execution, "{name}, 2^{log_rows} rows");
            totals.push(total);
            if log_rows == 22 {
                println!(
                    "{name}: {} bytes of code (EIP-170: 24576), stack at most {}, memory {} words, gas {total}",
                    code.len(),
                    walk.max_stack,
                    walk.memory_words
                );
                println!("  {:?}", walk.gas);
            }
            assert!(code.len() <= 24_576, "{name}: {} bytes", code.len());
        }
        // The statement last: `h40` of each claim, each by the sponge on one state (from its hash's place, 40 bytes
        // after the one before), then of their hashes on another, a permutation a block of the padded input.
        let permuted = walk(&stating.code).permuted;
        let vars = quotient::v5z::table_vars(log_rows);
        let blocks = |len: usize| primitives::hash::permutations(evm_link::wire::TAG_BYTES + len);
        let mut hashes: Vec<usize> = (0..3)
            .map(|k| blocks(evm_link::wire::lean_claim_len(vars[k])))
            .collect();
        hashes.push(blocks(3 * evm_link::wire::H40_BYTES + 1));
        // Every permutation is the transcript's or the statement's: the chain's five in both contracts (the seed's,
        // one a step on 64 bytes, two on the revealed values' 120), then the statement's.
        let chain = returning.permutations;
        assert_eq!((chain, stating.permutations), (5, 5));
        assert_eq!(walk(&returning.code).permuted.len(), chain);
        assert_eq!(permuted.len(), chain + hashes.iter().sum::<usize>());
        let mut last = &permuted[permuted.len() - hashes.iter().sum::<usize>()..];
        let mut states = vec![];
        for count in hashes {
            let (hash, rest) = last.split_at(count);
            assert!(hash.iter().all(|&at| at == hash[0]), "one state a hash");
            states.push(hash[0]);
            last = rest;
        }
        assert!(
            states[1] == states[0] + 40 && states[2] == states[1] + 40,
            "each claim's state at its hash's place"
        );
        assert!(states[3] < states[0], "the statement's state apart");
        if log_rows == 22 {
            println!("difference: {}", totals[1] - totals[0]);
        }
    }
}

/// The plain contract (`contract_with(Variant::Plain, …)`) = `verify_with(Variant::Plain, …)` at every supported size,
/// on random inputs, degenerate proofs (`next_u` solved for `ζ + D_u D_v = 0`, and one bit off), every bit flipped and
/// every other input length at the smallest and largest sizes (the lengths and the `piop_key` reverting); v5z's
/// contract of the same index never returns the plain statement.
#[test]
fn the_plain_contract_agrees_at_every_size() {
    use crate::v5z::contract_with;
    use quotient::v5z::Variant;
    use quotient::v5z::verifier::verify_with;
    let plain = Variant::Plain;
    let mut rng = StdRng::seed_from_u64(0x9A1A);
    let rust = |index: &Commitment, data: &[u8], log_rows: usize| -> Result<[u8; 40], VerifyError> {
        let (statement_, proof) = parse(data);
        let (commitments, claims) = verify_with(plain, index, &statement_, &proof, log_rows)?;
        let [w, i, t] = plain.table_vars(log_rows);
        assert_eq!(
            [claims.witness.point.len(), claims.wiring.point.len(), claims.copy.point.len()],
            [w, i, t]
        );
        Ok(statement(index, &commitments, &claims))
    };
    let mut accepted = 0;
    for log_rows in quotient::v5z::MIN_LOG_ROWS..=plain.max_log_rows() {
        let index = random_index(&mut rng);
        let mut chain = Chain::default();
        chain.install(STATEMENT_AT, &contract_with(plain, log_rows, &index).code);
        let zk = (log_rows <= quotient::v5z::MAX_LOG_ROWS).then(|| {
            let mut chain = Chain::default();
            chain.install(STATEMENT_AT, &contract(log_rows, &index).code);
            chain
        });
        let check = |data: &[u8]| -> bool {
            let expected = rust(&index, data, log_rows);
            let own = call(&chain, STATEMENT_AT, data).output;
            assert_eq!(own, expected.ok().map(|s| s.to_vec()), "2^{log_rows} {data:02x?}");
            if let (Some(zk), Some(own)) = (&zk, &own) {
                assert_ne!(call(zk, STATEMENT_AT, data).output.as_ref(), Some(own), "zk == plain");
            }
            own.is_some()
        };
        let ends = log_rows == plain.max_log_rows() || log_rows == quotient::v5z::MIN_LOG_ROWS;
        let n = if ends { 300 } else { 40 };
        for _ in 0..n {
            let data = random_input(&mut rng);
            if check(&data) {
                accepted += 1;
            }
        }
        for _ in 0..6 {
            let (statement_, mut proof) = parse(&random_input(&mut rng));
            let at = |next_u: F192| {
                let mut stream = proof.stream.clone();
                stream[stream::NEXT] = next_u;
                let proof = Proof { stream };
                let (_, claims) = verify_with(plain, &index, &statement_, &proof, log_rows).expect("a reduction");
                let point = &claims.copy.point;
                let (t, kappa) = (point[point.len() - 2], point[point.len() - 1]);
                let zeta = t * (F192::ONE + t).inv();
                (kappa * zeta * (F192::ONE + kappa).inv(), zeta)
            };
            let n1 = proof.stream[stream::NEXT];
            let n2 = n1 + F192::ONE;
            let ((d1, zeta), (d2, _)) = (at(n1), at(n2));
            proof.stream[stream::NEXT] = n1 + (zeta + d1) * ((n1 + n2) * (d1 + d2).inv());
            let data = input(&statement_, &proof).unwrap();
            assert_eq!(rust(&index, &data, log_rows).err(), Some(VerifyError::Degenerate));
            assert!(!check(&data));
            let mut near = data.clone();
            near[NEXT_U_AT + 23] ^= 1;
            assert!(check(&near));
        }
        if ends {
            let base = random_input(&mut rng);
            let honest = rust(&index, &base, log_rows).expect("a reduction");
            for bit in 0..8 * INPUT_LEN {
                let mut data = base.clone();
                data[bit / 8] ^= 1 << (bit % 8);
                if bit < 16 || PIOP_KEY.contains(&(bit / 8)) {
                    assert_eq!(call(&chain, STATEMENT_AT, &data).output, None, "bit {bit}");
                } else {
                    assert!(check(&data));
                    assert_ne!(call(&chain, STATEMENT_AT, &data).output, Some(honest.to_vec()));
                }
            }
            for len in (0..=INPUT_LEN + 64).filter(|&len| len != INPUT_LEN) {
                let mut data = base.clone();
                data.resize(len, 0);
                assert_eq!(call(&chain, STATEMENT_AT, &data).output, None, "{len}");
            }
        }
    }
    assert!(accepted > 100, "{accepted} accepted");
}
