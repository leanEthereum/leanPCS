// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! What a sumcheck costs on chain, for `docs/night/gkr.md` (a multilinear or GKR proof system for π2): a sumcheck
//! verifier recorded on the recording scalar, compiled by this crate's code generator (`evm_link`) and run on revm with
//! `FIELD_MUL`, as π1's and π2's contracts are.
//!
//! - `contract_is_the_rust_verifier`: the compiled sumcheck verifier returns the Rust verifier's point and last claim
//!   on an honest proof, and rejects every proof with a byte flipped, as the Rust verifier does.
//! - `sumcheck_round_gas`: a round's calldata and execution, by its polynomial's coefficients and whether an `eq`
//!   factor is folded out, from two lengths' difference (the model `gkr.md` §2 prices every sumcheck with).
//! - (ignored) `flock_keccak_at_8_signatures`: Flock's verifier for the Keccak-f block at π2's count of Keccak-f (128
//!   at `log_n = 24`, its smallest block; 256 at 25), recorded, compiled and run: the on-chain cost of proving π2's
//!   Keccak-f by sumcheck.
//!
//! `cargo test --release -p leanvm_statement --test sumcheck_gas -- --include-ignored --nocapture`.

use leanvm_statement::VerifierError;
use leanvm_statement::evm::codegen::{Ending, Entry, STREAM_AT, Word, compile};
use leanvm_statement::evm::deploy::measure_fragment;
use leanvm_statement::evm::machine::{call, element_word};
use leanvm_statement::evm::record::{Recorder, Sym, record};
use leanvm_statement::field::E;
use leanvm_statement::flock_min::{self, Variant};
use leanvm_statement::keccak_flock::Keccak;
use leanvm_statement::multilinear::poly_eval;
use leanvm_statement::scalar::Scalar;
use leanvm_statement::transcript::{Channel, Checks, FsShape, KeccakChannel, KeccakWriter, keccak_seed, sumcheck};

const NAME: [u8; 16] = *b"sumcheck-gas-gkr";
const IV: [u8; 32] = [0x31; 32];
const PUBLIC: [u8; 32] = [0x5a; 32];

/// Round `i`'s `eq` factor when one is folded out: a constant standing for the zerocheck point's coordinate.
fn eq_factor(i: usize) -> E {
    E::new(0x9e37_79b9 + i as u64, 7, 1)
}

/// The verifier under test: a claim, `rounds` rounds of a sumcheck whose round polynomial has `count` coefficients
/// (with an `eq` factor folded out of each round when `eq`), then the summand at the point, required equal to the last
/// claim. Returns the point and the last claim.
fn verify<S: Scalar>(
    channel: &mut impl Channel<S>,
    rounds: usize,
    count: usize,
    eq: bool,
) -> Result<Vec<S>, VerifierError> {
    let claim = channel.next_scalar()?;
    let equalities: Vec<Option<S>> = (0..rounds).map(|i| eq.then(|| S::constant(eq_factor(i)))).collect();
    let (mut point, last) = sumcheck(channel, claim, count, &equalities)?;
    let end = channel.next_scalar()?;
    channel.require_zero(last + end, VerifierError::StackBatchTerminal)?;
    point.push(last);
    Ok(point)
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn e(&mut self) -> E {
        E::new(self.next(), self.next(), self.next())
    }
}

/// An honest proof: any round polynomial the verifier completes is one a summand has, so random coefficients, the
/// claim chained through the challenges, and the last claim as the summand's value.
fn prove(rounds: usize, count: usize, eq: bool, seed: u64) -> Vec<u8> {
    let mut rng = Rng(seed | 1);
    let mut writer = KeccakWriter::new(keccak_seed(&NAME, &IV, &PUBLIC));
    let mut claim = rng.e();
    writer.send(claim);
    for i in 0..rounds {
        let message = if eq {
            let tail: Vec<E> = (1..count).map(|_| rng.e()).collect();
            tail.iter().for_each(|&c| writer.send(c));
            [vec![claim + eq_factor(i) * E::sum(tail.iter().copied())], tail].concat()
        } else {
            let constant = rng.e();
            let tail: Vec<E> = (2..count).map(|_| rng.e()).collect();
            writer.send(constant);
            tail.iter().for_each(|&c| writer.send(c));
            [vec![constant, claim + E::sum(tail.iter().copied())], tail].concat()
        };
        claim = poly_eval(&message, writer.sample());
    }
    writer.send(claim);
    writer.stream
}

fn rust_verifier(rounds: usize, count: usize, eq: bool, stream: &[u8]) -> Result<Vec<E>, VerifierError> {
    let mut channel = KeccakChannel::new(keccak_seed(&NAME, &IV, &PUBLIC), stream, Checks::Enforce);
    let out = verify::<E>(&mut channel, rounds, count, eq)?;
    channel.finish()?;
    Ok(out)
}

/// The contract compiled from the recorded verifier, and its stream's length.
fn contract(rounds: usize, count: usize, eq: bool) -> (Vec<u8>, usize) {
    let ((outputs, stream_len), graph) = record(|| {
        let mut recorder = Recorder::new();
        let outputs = verify::<Sym>(&mut recorder, rounds, count, eq).expect("recorded");
        (outputs, recorder.cursor as usize)
    });
    let entry = Entry {
        name: &NAME,
        iv: IV,
        stream_len,
        measure: false,
        claim_key: None,
    };
    let words: Vec<Word> = outputs.iter().map(|sym| Word::Node(sym.0)).collect();
    (compile(&graph, &words, &Ending::Return, &entry).code, stream_len)
}

/// The contract's output, or `None` if it reverted.
fn run(code: &[u8], stream: &[u8]) -> Option<Vec<u8>> {
    let mut calldata = PUBLIC.to_vec();
    calldata.resize(STREAM_AT, 0);
    calldata.extend(stream);
    call(code, &[], &calldata).output
}

#[test]
fn contract_is_the_rust_verifier() {
    let rounds = 5;
    for (count, eq) in [(3, false), (3, true), (4, false), (4, true), (5, true)] {
        let (code, stream_len) = contract(rounds, count, eq);
        let stream = prove(rounds, count, eq, 0x5eed + count as u64);
        assert_eq!(stream.len(), stream_len, "count {count}, eq {eq}");
        let rust = rust_verifier(rounds, count, eq, &stream).expect("the honest proof verifies");
        let words: Vec<u8> = rust.iter().flat_map(|&x| element_word(x)).collect();
        assert_eq!(
            run(&code, &stream),
            Some(words),
            "count {count}, eq {eq}: the contract returns the verifier's"
        );
        for byte in 0..stream.len() {
            for bit in [0, 7] {
                let mut bad = stream.clone();
                bad[byte] ^= 1 << bit;
                assert!(
                    rust_verifier(rounds, count, eq, &bad).is_err(),
                    "Rust, byte {byte} bit {bit}"
                );
                assert_eq!(
                    run(&code, &bad),
                    None,
                    "contract, count {count}, eq {eq}, byte {byte} bit {bit}"
                );
            }
        }
        assert_eq!(run(&code, &stream[..stream.len() - 1]), None, "a short stream");
    }
}

/// A sumcheck round's calldata and execution: the difference of two lengths, `(rounds, count, eq)`.
fn round_gas(count: usize, eq: bool) -> (usize, u64) {
    let at = |rounds: usize| measure_fragment(|recorder| verify::<Sym>(recorder, rounds, count, eq).expect("recorded"));
    let (short, long) = (at(8), at(24));
    let bytes = (long.stream_bytes - short.stream_bytes) / 16;
    let gas = (long.execution - short.execution) / 16;
    (bytes, gas)
}

/// The model `gkr.md` prices sumchecks with: a round of `d` sent coefficients is `24 d` bytes of calldata, so `1,536 d`
/// gas at the floor (64 a byte), and its execution (one `KECCAK256` of the state and the round's bytes, `d` products to
/// evaluate the polynomial, the `eq` factor's) well under the floor's `48` gas a byte past the standard cost.
#[test]
fn sumcheck_round_gas() {
    for (count, eq) in [(3, true), (3, false), (4, true), (4, false), (5, true)] {
        let (bytes, gas) = round_gas(count, eq);
        let sent = count - 1;
        println!(
            "sumcheck round, {count} coefficients ({sent} sent), eq {eq}: {bytes} B of calldata ({} gas at the floor), \
             execution {gas} gas",
            64 * bytes
        );
        assert_eq!(bytes, 24 * sent);
        assert!(
            gas < 48 * bytes as u64,
            "the floor binds: execution {gas} under 48 gas a byte"
        );
    }
}

/// Flock's verifier for the Keccak-f block (π1's, with the structured terminal and the ring switch), at π2's count of
/// Keccak-f: what the Keccak-f block of π2 costs on chain if a sumcheck proves it (`gkr.md` §2, option (c)).
#[test]
#[ignore]
fn flock_keccak_at_8_signatures() {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(|| {
            // `2^24` is the smallest block Flock's Keccak-f verifier takes (its fixed challenges): 128 Keccak-f.
            for (log_n, permutations) in [(24, 128), (25, 256)] {
                for skip in [3, 6] {
                    let variant = Variant {
                        skip,
                        fs: FsShape::Rec3,
                    };
                    let fragment = measure_fragment(|recorder| {
                        let (point, slices) =
                            flock_min::verify_walked::<Sym, Keccak>(log_n, variant, recorder, None).expect("recorded");
                        let flock_min::End { map, target } = flock_min::ring_end(&slices, recorder);
                        point.into_iter().chain(map).chain([target]).collect()
                    });
                    println!(
                        "Flock for {permutations} Keccak-f (log_n {log_n}, skip {skip}): stream {} B ({} scalars, \
                         {} gas at the floor), execution {}, KECCAK256 {}, FIELD_MUL {}",
                        fragment.stream_bytes,
                        fragment.stream_bytes / 24,
                        64 * fragment.stream_bytes,
                        fragment.execution,
                        fragment.hashes,
                        fragment.field_muls,
                    );
                }
            }
        })
        .expect("a thread")
        .join()
        .expect("no panic");
}
