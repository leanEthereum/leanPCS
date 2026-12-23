// Part of this repository (from the adversarial review of the recursion benchmark as deployed, 2026-12-19: π1-rec4 →
// π2v8, `main-speed`). MIT OR Apache-2.0; see AGENTS.md.
//! Attack tests of the recursion end to end, on the real π1-rec4 proofs.
//!
//! - `the_graph_is_the_rust_verifier_on_any_stream`: π2's circuit is compiled from π1's *recorded* verifier, and the
//!   existing tests tie the graph to the Rust verifier on accepted proofs only (`counts.rs`). Here the graph, evaluated
//!   (`eval::evaluate`), and the Rust verifier (`contract::rust_verifier_with`, its checks collected) are compared on
//!   streams that are no proof: every value required zero, in order, and every claim, on the real stream with one
//!   byte changed (every region of the stream), on random streams and on other public inputs. A data-dependent branch
//!   of the Rust verifier, or an operation the recorder does not see, would show here.
//! - `false_statements_end_to_end` (ignored: `2^24` positions, about a minute): π2's prover run on the real circuit
//!   for statements that are false, with every cheat the test prover has: a π1 stream that fails a zero check of π1's
//!   verifier (one of each kind), a hash of a π1 claim that is not the circuit's, another public input, a
//!   zero port's limbs forced to zero against their producers, a hole moved, a `one` slot's consumer cleared. In every
//!   case π2's claim on `Q` is false on the committed table, its opening by the honest opener is rejected by
//!   `lean_pcs_verifier`, and the statement the contract returns hashes exactly that false claim (so the block cannot
//!   prove it).
//!
//! - `trace_to_contract_with_every_opening` (ignored, `LEANVM_TRACE=<trace>`): one run from the trace to the contract in
//!   which each of the six declared claims has an opening the reference verifier accepts: π1-rec4's proof made from
//!   the trace (Flock's copied-block skip on, the low-memory prover), its three openings verified
//!   (`prover::prove::verify`: the Rust verifier's claims, `lean_pcs_verifier`), the claims they prove being exactly
//!   those whose hashes π2's circuit computes; π2's proof of that stream, its three openings verified; the contract
//!   returning the statement of the six. The pipeline's test times this path but verifies neither π1's openings nor the
//!   contract; `pi2_real.rs` takes π1's claims from a committed vector.
//!
//! `cargo test --release -p leanvm_rec --test review_recursion -- --include-ignored --nocapture`

#![allow(clippy::needless_range_loop)]

mod support;

use support::xorshift;

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::circuit::compile::{Compiled, Inputs, LOG_WIDTH, pi2};
use leanvm_rec::circuit::spec::{Failure, Source};
use leanvm_rec::eval::{call_inputs, checks, evaluate};
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::contract::{self, Instance, calldata, record_verifier};
use leanvm_rec::pi2::prover::{self, Cheat, PublicValue, Setup, claims_hold, open, prove_cheating, verify_openings};
use leanvm_rec::pi2::verifier::Spec;
use leanvm_statement::field::E;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_statement::transcript::keccak_seed;
use leanvm_univariate::contract::{NAME, Recorded, expected_claims, record_verifier_with, rust_verifier_with};
use pcs_claim::lean_pcs::PcsClaim;
use primitives::field::F64;

/// The graph's and the Rust verifier's zero checks and claims on `(public, stream)`, asserted equal: the zero checks'
/// values (in order) and the encoded claims.
fn both(
    v: &vectors::Vector,
    recorded: &Recorded,
    public: &[u8; 32],
    stream: &[u8],
    label: &str,
) -> (Vec<E>, Vec<Vec<u8>>) {
    let variant = vectors::variant_of(&v.config);
    let roots = vectors::setup_roots(v);
    let (reduced, zero, nonzero) = rust_verifier_with(&v.shape, &PROGRAM_IV, &roots, public, stream, variant)
        .unwrap_or_else(|e| panic!("{label}: the Rust verifier, its checks collected, fails: {e:?}"));
    let rust_claims: Vec<Vec<u8>> = expected_claims(recorded, &reduced, stream)
        .iter()
        .map(PcsClaim::encode)
        .collect();
    let seed = keccak_seed(&NAME, &recorded.iv(&PROGRAM_IV), public);
    let values = evaluate(&recorded.graph, seed, public, stream);
    let (graph_zero, graph_nonzero) = checks(&recorded.graph, &values);
    let graph_claims = call_inputs(recorded, &values, stream);
    assert_eq!(
        zero, graph_zero,
        "{label}: the values required zero, the Rust verifier's and the graph's"
    );
    assert_eq!(nonzero, graph_nonzero, "{label}: the values required nonzero");
    assert_eq!(rust_claims, graph_claims, "{label}: the claims");
    (zero, rust_claims)
}

#[test]
fn the_graph_is_the_rust_verifier_on_any_stream() {
    vectors::deep(|| {
        for name in ["keccak128_rec4", "keccak_rec4", "keccak128_rec3", "keccak"] {
            let v = vectors::committed(name);
            let variant = vectors::variant_of(&v.config);
            let recorded = record_verifier_with(&v.shape, variant, &vectors::setup_roots(&v));
            let stream = v.stream().to_vec();
            let (zero, claims) = both(&v, &recorded, &v.public, &stream, name);
            assert!(
                zero.iter().all(|x| *x == E::default()),
                "{name}: the real proof's checks hold"
            );
            assert_eq!(claims, v.claims, "{name}: the real proof's claims");
            let mut seed = 0x1234_5678_9abc_def1u64;
            // One byte changed: a sweep of the whole stream (every 7th byte) and random ones; random streams; other
            // public inputs.
            let (mut failing, mut moved, mut same) = (0usize, 0usize, Vec::new());
            let mut by_check = vec![0usize; zero.len()];
            let positions: Vec<usize> = (0..stream.len())
                .step_by(7)
                .chain((0..200).map(|_| xorshift(&mut seed) as usize % stream.len()))
                .collect();
            for &at in &positions {
                let mut s = stream.clone();
                s[at] ^= 1 << (xorshift(&mut seed) % 8);
                let (z, c) = both(&v, &recorded, &v.public, &s, &format!("{name}, byte {at} changed"));
                let broken: Vec<usize> = (0..z.len()).filter(|&k| z[k] != E::default()).collect();
                for &k in &broken {
                    by_check[k] += 1;
                }
                if !broken.is_empty() {
                    failing += 1;
                } else if c != claims {
                    moved += 1;
                } else {
                    same.push(at);
                }
            }
            for k in 0..8 {
                let s = leanvm_univariate::contract::sample_stream(stream.len(), 0x5eed + k);
                both(&v, &recorded, &v.public, &s, &format!("{name}, random stream {k}"));
                let mut public = v.public;
                public[(xorshift(&mut seed) % 32) as usize] ^= 1 << (xorshift(&mut seed) % 8);
                let (z, _) = both(
                    &v,
                    &recorded,
                    &public,
                    &stream,
                    &format!("{name}, another public input"),
                );
                assert!(
                    z.iter().any(|x| *x != E::default()),
                    "{name}: the real stream under another public input"
                );
            }
            println!(
                "{name}: {} streams of one changed byte: {failing} fail a zero check (by check: {by_check:?}), {moved} \
                 pass them with other claims, {} with the same claims (bytes {:?}); the graph is the Rust verifier on all",
                positions.len(),
                same.len(),
                &same[..same.len().min(16)]
            );
            // A stream that passes every check with the real proof's claims would be a second proof of them: none is
            // expected of a one-byte change (every byte is hashed, or a claim's value).
            assert!(
                same.is_empty(),
                "{name}: a changed byte that moves neither a check nor a claim"
            );
        }
    });
}

/// The real circuit of `name`, compiled on `stream` (any bytes of the stream's length).
fn compiled(recorded: &Recorded, public: [u8; 32], stream: &[u8]) -> Compiled {
    pi2(
        recorded,
        &Inputs {
            program_iv: PROGRAM_IV,
            public,
            stream,
        },
        LOG_WIDTH,
    )
}

#[test]
#[ignore = "π2's prover on the real circuit (2^24 positions), a dozen times"]
fn false_statements_end_to_end() {
    let name = std::env::var("PI2_VECTOR").unwrap_or_else(|_| leanvm_rec::PI1_VECTOR_128.into());
    vectors::deep(move || {
        let v = vectors::committed(&name);
        let variant = vectors::variant_of(&v.config);
        let recorded1 = record_verifier_with(&v.shape, variant, &vectors::setup_roots(&v));
        let stream1 = v.stream().to_vec();
        let honest = compiled(&recorded1, v.public, &stream1);
        assert_eq!(
            honest.finished.circuit.check(&honest.finished.witness, &honest.public),
            Ok(())
        );
        let circuit = adapt::adapt(&honest.finished.circuit);
        let spec = Spec::of(&circuit);
        let setup = Setup::new(&circuit);
        let calls = honest.finished.circuit.calls.clone();
        let inst = Instance::new(&circuit, &spec, setup.root(), setup.ood(), &honest.pi1_iv, &calls);
        let iv = inst.iv;
        let recorded2 = record_verifier(&spec);
        let log_n = circuit.log_n;

        // One attempt: π2's prover on `w` with the public data `(public_input, values)` and `cheat`; π1's claims as
        // the block proves them. Returns which of π2's claims hold on the committed tables, whether the honest
        // opener's openings verify, and whether the contract returns the statement of π1's claims and π2's.
        let attempt = |label: &str,
                       w: &[F64],
                       public_input: &[u8; 32],
                       values: &[PublicValue],
                       pi1: &[PcsClaim],
                       cheat: Cheat| {
            let proved = prove_cheating(
                &circuit,
                &spec,
                &setup,
                &iv,
                &contract::claim_of(public_input),
                values,
                w,
                false,
                cheat,
            );
            let hold = claims_hold(&proved, &setup);
            let stream = proved.stream.clone();
            let (reduced, roots, openings) = open(proved, &setup);
            let verified = verify_openings(log_n, &reduced, &roots, &setup.root(), setup.ood(), &openings).is_ok();
            let pi2_claims = prover::claims(log_n, &reduced, &roots, &setup.root(), setup.ood());
            let block: Vec<PcsClaim> = pi1.iter().chain(&pi2_claims).cloned().collect();
            let data = calldata(&contract::claim_of(public_input), &stream);
            // The contract's statement is that of π1's claims as π2's circuit hashes them and of π2's three: a false
            // one is then the block's to refuse.
            let accepted = contract::accepts(&inst, &recorded2, &data, &block);
            println!(
                "{label} [{cheat:?}]: claims hold {hold:?}, openings verify {verified}, contract returns their statement {accepted}"
            );
            (hold, verified, accepted)
        };
        let cheats = [
            Cheat::None,
            Cheat::AbsorbInG,
            Cheat::OverflowInQ,
            Cheat::AbsorbInK(12),
            Cheat::AbsorbInK(15),
        ];
        let pi1_honest: Vec<PcsClaim> = v.claims.iter().map(|c| PcsClaim::decode(c).expect("a claim")).collect();
        let (public_input, values) = adapt::public_values(&honest.public);
        let witness = adapt::witness(&honest.finished.witness);

        // 0. The honest proof, and the cheats on a witness (they are then the honest proof).
        for cheat in cheats {
            assert_eq!(
                attempt("honest", &witness, &public_input, &values, &pi1_honest, cheat),
                (vec![true; 3], true, true),
                "the honest proof"
            );
        }

        // 1. π1 streams that fail a zero check of π1's verifier, one of each kind found: the circuit's witness on
        // them (every internal copy holds; a zero port does not), π1's claims as that run gives them.
        let seed1 = keccak_seed(&NAME, &recorded1.iv(&PROGRAM_IV), &v.public);
        let zero_of = |s: &[u8]| checks(&recorded1.graph, &evaluate(&recorded1.graph, seed1, &v.public, s)).0;
        let mut seed = 0xfeed_f00d_dead_beefu64;
        let mut found: std::collections::BTreeMap<usize, Vec<u8>> = Default::default();
        let mut passing: Option<Vec<u8>> = None;
        for k in 0..4000 {
            let mut s = stream1.clone();
            let at = if k < 64 {
                k
            } else {
                xorshift(&mut seed) as usize % s.len()
            };
            s[at] ^= 1 << (xorshift(&mut seed) % 8);
            let z = zero_of(&s);
            match z.iter().position(|x| *x != E::default()) {
                Some(first) => {
                    found.entry(first).or_insert(s);
                }
                None => {
                    passing.get_or_insert(s);
                }
            }
        }
        println!(
            "zero checks a one-byte change breaks first: {:?} of {}",
            found.keys().collect::<Vec<_>>(),
            zero_of(&stream1).len()
        );
        assert!(found.len() >= 3, "several kinds of failing check");
        // At most one of the row-count checks, then every other kind.
        let mut kinds: Vec<(usize, Vec<u8>)> = found.into_iter().collect();
        let row_counts = 2 * 6;
        let first_other = kinds.iter().position(|(k, _)| *k >= row_counts).unwrap_or(kinds.len());
        if first_other > 1 {
            kinds.drain(1..first_other);
        }
        for (check, s) in &kinds {
            let m = compiled(&recorded1, v.public, s);
            assert_eq!(
                m.finished.circuit.sigma, honest.finished.circuit.sigma,
                "the circuit is the stream's shape's"
            );
            let failure = m.finished.circuit.check(&m.finished.witness, &m.public);
            match failure {
                Err(Failure::Public { port, .. }) => {
                    assert_eq!(
                        m.finished.circuit.ports[port as usize].source,
                        Source::Zero,
                        "a zero port fails"
                    )
                }
                other => panic!("zero check {check} broken: the circuit says {other:?}"),
            }
            let values1 = evaluate(&recorded1.graph, seed1, &v.public, s);
            let pi1: Vec<PcsClaim> = call_inputs(&recorded1, &values1, s)
                .iter()
                .map(|c| PcsClaim::decode(c).expect("a claim"))
                .collect();
            let (public_input, values) = adapt::public_values(&m.public);
            assert_eq!(
                m.public.claim_hashes,
                pi1.iter()
                    .map(|c| leanvm_rec::statement::claim_hash(&c.encode()))
                    .collect::<Vec<_>>(),
                "the circuit's claim hashes are that run's claims'"
            );
            let w = adapt::witness(&m.finished.witness);
            for cheat in cheats {
                let (hold, verified, _) = attempt(
                    &format!("π1's zero check {check} fails"),
                    &w,
                    &public_input,
                    &values,
                    &pi1,
                    cheat,
                );
                assert_eq!(
                    hold,
                    [true, true, false],
                    "π1's zero check {check} fails, {cheat:?}: the claim on Q is false"
                );
                assert!(
                    !verified,
                    "π1's zero check {check} fails, {cheat:?}: Q's opening is rejected"
                );
            }
            // The same witness with the failing zero ports' limbs forced to zero (the ports then push zero, their
            // limbs are no longer their producers' pushes).
            let c = &m.finished.circuit;
            let mut forced = m.finished.witness.clone();
            let width = c.width();
            for port in c.ports.iter().filter(|p| p.source == Source::Zero) {
                let row = port.position as usize & !(width - 1);
                for cell in 0..3 {
                    forced[row + cell] = leanvm_statement::field::K(0);
                }
            }
            assert!(
                matches!(c.check(&forced, &m.public), Err(Failure::Push { .. })),
                "a copy into a zero port is broken"
            );
            let w = adapt::witness(&forced);
            for cheat in cheats {
                let (hold, verified, _) = attempt(
                    &format!("zero check {check}: the ports' limbs forced to zero"),
                    &w,
                    &public_input,
                    &values,
                    &pi1,
                    cheat,
                );
                assert_eq!(hold, [true, true, false], "forced zero ports, {cheat:?}");
                assert!(!verified, "forced zero ports, {cheat:?}");
            }
        }

        // 1b. A π1 stream that passes every zero check with other claims: π2's proof of it is a true proof (π1's
        // verifier does accept that stream, leaving those claims), and the statement is of *those* claims: not of the
        // real proof's.
        if let Some(s) = passing {
            let m = compiled(&recorded1, v.public, &s);
            assert_eq!(m.finished.circuit.check(&m.finished.witness, &m.public), Ok(()));
            let values1 = evaluate(&recorded1.graph, seed1, &v.public, &s);
            let pi1: Vec<PcsClaim> = call_inputs(&recorded1, &values1, &s)
                .iter()
                .map(|c| PcsClaim::decode(c).expect("a claim"))
                .collect();
            assert_ne!(
                pi1, pi1_honest,
                "a changed stream that passes the checks leaves other claims"
            );
            let (public_input, values) = adapt::public_values(&m.public);
            let w = adapt::witness(&m.finished.witness);
            assert_eq!(
                attempt(
                    "a stream passing π1's checks with other claims, its own claims declared",
                    &w,
                    &public_input,
                    &values,
                    &pi1,
                    Cheat::None
                ),
                (vec![true; 3], true, true)
            );
            let (hold, _, accepted) = attempt(
                "the same, the real proof's claims declared",
                &w,
                &public_input,
                &values,
                &pi1_honest,
                Cheat::None,
            );
            assert_eq!(hold, [true; 3]);
            assert!(
                !accepted,
                "π1's claims proven are not the circuit's: the statement is not theirs"
            );
        }

        // 2. The honest witness with a hash of one of π1's claims that is not the circuit's (each hash, a bit of each of
        // its five words), and with another public input.
        for (k, value) in values.iter().enumerate() {
            let PublicValue::Hash(word) = *value else { continue };
            for byte in [0usize, 9, 20, 31, 39] {
                let mut bad = values.clone();
                let mut changed = word;
                changed[byte] ^= 0x10;
                bad[k] = PublicValue::Hash(changed);
                for cheat in [Cheat::None, Cheat::AbsorbInG, Cheat::OverflowInQ, Cheat::AbsorbInK(12)] {
                    let (hold, verified, _) = attempt(
                        &format!("claim hash {k}'s byte {byte} changed"),
                        &witness,
                        &public_input,
                        &bad,
                        &pi1_honest,
                        cheat,
                    );
                    assert_eq!(
                        hold,
                        [true, true, false],
                        "claim hash {k}'s byte {byte} changed, {cheat:?}"
                    );
                    assert!(!verified);
                }
            }
        }
        for byte in [0usize, 8, 17, 31] {
            let mut other = public_input;
            other[byte] ^= 0x04;
            for cheat in [Cheat::None, Cheat::AbsorbInG, Cheat::OverflowInQ] {
                let (hold, verified, _) = attempt(
                    &format!("the public input's byte {byte} changed"),
                    &witness,
                    &other,
                    &values,
                    &pi1_honest,
                    cheat,
                );
                assert_eq!(
                    hold,
                    [true, true, false],
                    "the public input's byte {byte} changed, {cheat:?}"
                );
                assert!(!verified);
            }
        }

        // 3. The honest witness with a hole moved off zero, and with the consumer of a `one` slot cleared (a set bit
        // of ι, a padding one or a bit of π1's IV: whichever that slot feeds).
        let c = &honest.finished.circuit;
        let hole = c.ports[c.ports.len() / 2].position as usize;
        let mut bad = honest.finished.witness.clone();
        bad[hole] = leanvm_statement::field::K(1);
        let (hold, verified, _) = attempt(
            "a hole moved off zero",
            &adapt::witness(&bad),
            &public_input,
            &values,
            &pi1_honest,
            Cheat::None,
        );
        assert_eq!((hold, verified), (vec![true, true, false], false));
        let regions = c.row_regions();
        let one = c.regions.iter().position(|r| r.name == "one").expect("the one region") as u16;
        let one_rows: Vec<usize> = (0..regions.len()).filter(|&y| regions[y] == one).collect();
        assert!(
            one_rows.len().is_power_of_two(),
            "the one region's rows are a power of two: no padding row"
        );
        let mut seed = 0x0bad_cafe_1234_5678u64;
        for _ in 0..4 {
            let slot = one_rows[xorshift(&mut seed) as usize % one_rows.len()] * c.width()
                + (xorshift(&mut seed) as usize % c.width());
            let target = c.sigma[slot] as usize;
            assert_eq!(
                honest.finished.witness[target],
                leanvm_statement::field::K(1),
                "a one slot's push is pulled as 1"
            );
            let mut bad = honest.finished.witness.clone();
            bad[target] = leanvm_statement::field::K(0);
            for cheat in [Cheat::None, Cheat::AbsorbInG] {
                let (hold, verified, _) = attempt(
                    &format!("the one slot {slot}'s consumer {target} cleared"),
                    &adapt::witness(&bad),
                    &public_input,
                    &values,
                    &pi1_honest,
                    cheat,
                );
                assert_eq!((hold, verified), (vec![true, true, false], false));
            }
        }
        println!("{name}: every false statement leaves a false claim on Q, which its opening does not prove");
    });
}

#[test]
#[ignore = "needs LEANVM_TRACE: π1's and π2's provers on the real trace"]
fn trace_to_contract_with_every_opening() {
    let Some(dir) = std::env::var_os("LEANVM_TRACE") else {
        println!("LEANVM_TRACE is not set: nothing to prove");
        return;
    };
    vectors::deep(move || {
        use leanvm_univariate::prover::prove::{Config, prove_streaming_with, verify};
        use leanvm_univariate::prover::trace::Trace;
        pcs_claim::threads_from_env();
        parallel::init();
        let mut trace = Trace::load(std::path::Path::new(&dir)).expect("a trace");
        trace.place();
        let shape = trace.shape();
        let pi1_f = leanvm_univariate::prover::setup::SetupCommitment::new(
            &shape,
            &leanvm_univariate::prover::columns::setup_polys(&trace),
        );
        let roots = pi1_f.roots();
        let public = trace.public_input();
        let recorded1 = record_verifier_with(&shape, leanvm_rec::PI1, &roots);
        for low_memory in [true, false] {
            let config = Config {
                variant: leanvm_rec::PI1,
                low_memory,
                check: false,
                garbage: false,
                roots,
            };
            let (proof, _) = prove_streaming_with(
                &trace,
                trace.keccak_flock_with(true),
                &PROGRAM_IV,
                config,
                Some(&pi1_f),
                |_| {},
            )
            .expect("π1's proof");
            // π1: the Rust verifier's checks hold and each opening proves the claim the verifier leaves.
            verify(&shape, &PROGRAM_IV, &roots, &public, &proof, leanvm_rec::PI1)
                .expect("π1's proof and openings verify");
            let pi1: Vec<PcsClaim> = proof.openings.iter().map(|o| o.claim()).collect();
            // π2's circuit on that stream: the payloads it computes are those of the claims π1's openings prove.
            let c = compiled(&recorded1, public, &proof.stream);
            assert_eq!(c.finished.circuit.check(&c.finished.witness, &c.public), Ok(()));
            assert_eq!(c.finished.circuit.hashed, [0, 1, 2]);
            assert_eq!(
                c.public.claim_hashes,
                pi1.iter()
                    .map(|c| leanvm_rec::statement::claim_hash(&c.encode()))
                    .collect::<Vec<_>>(),
                "π2's circuit hashes the claims π1's openings prove"
            );
            let circuit = adapt::adapt(&c.finished.circuit);
            let spec = Spec::of(&circuit);
            let setup = Setup::new(&circuit);
            let calls = c.finished.circuit.calls.clone();
            let inst = Instance::new(&circuit, &spec, setup.root(), setup.ood(), &c.pi1_iv, &calls);
            let recorded2 = record_verifier(&spec);
            let (public_input, values) = adapt::public_values(&c.public);
            let witness = adapt::witness(&c.finished.witness);
            let claim = contract::claim_of(&public_input);
            let proved = prover::prove(&circuit, &spec, &setup, &inst.iv, &claim, &values, &witness);
            assert_eq!(claims_hold(&proved, &setup), [true; 3]);
            let stream = proved.stream.clone();
            let (reduced, roots2, openings) = open(proved, &setup);
            assert_eq!(
                verify_openings(circuit.log_n, &reduced, &roots2, &setup.root(), setup.ood(), &openings),
                Ok(())
            );
            let pi2_claims = prover::claims(circuit.log_n, &reduced, &roots2, &setup.root(), setup.ood());
            let block: Vec<PcsClaim> = pi1.iter().chain(&pi2_claims).cloned().collect();
            let data = calldata(&claim, &stream);
            assert!(
                contract::accepts(&inst, &recorded2, &data, &block),
                "the contract returns the statement of the six opened claims"
            );
            // π1's proof with one opening's claim moved (its value): `verify` refuses it, and the statement of it
            // is not the circuit's.
            let mut moved = block.clone();
            moved[0].value += primitives::field::F192::ONE;
            assert!(
                !contract::accepts(&inst, &recorded2, &data, &moved),
                "a π1 claim its opening does not prove"
            );
            let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
            println!(
                "low_memory {low_memory}: π1 stream keccak {}, π2 stream keccak {}; 6 claims, 6 openings verified, the contract accepts ({} B of calldata)",
                &hex(&primitives::hash::hash(&proof.stream))[..8],
                &hex(&primitives::hash::hash(&stream))[..8],
                data.len()
            );
        }
    });
}
