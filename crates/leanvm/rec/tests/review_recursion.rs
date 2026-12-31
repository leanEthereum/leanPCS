// Part of this repository (from the adversarial review of the recursion benchmark as deployed, 2026-12-19: π1-rec4 →
// π2v8, `main-speed`). MIT OR Apache-2.0; see AGENTS.md.
//! Attack tests of the recursion end to end, on M's real proof of the prepared guest in `LEANVM_GUEST`.
//!
//! - `the_graph_is_the_rust_verifier_on_any_stream`: π2's circuit is compiled from M's *recorded* verifier, and the
//!   existing tests tie the graph to the Rust verifier on accepted proofs only (`middle.rs`). Here the graph, evaluated
//!   (`eval::evaluate`), and the Rust verifier (`leanvm_middle::verifier::verify`, its checks collected) are compared on
//!   streams that are no proof: every value required zero, in order, and every claim, on the real stream with one
//!   byte changed (every region of the stream), on random streams and on other public inputs. A data-dependent branch
//!   of the Rust verifier, or an operation the recorder does not see, would show here.
//! - `false_statements_end_to_end` (ignored: `2^23` positions, about a minute): π2's prover run on the real circuit
//!   for statements that are false, with every cheat the test prover has: an M stream that fails a zero check of M's
//!   verifier (one of each kind), a hash of an M claim that is not the circuit's, another public input, a
//!   zero port's limbs forced to zero against their producers, a hole moved, a `one` slot's consumer cleared. In every
//!   case π2's claim on `Q` is false on the committed table, its opening by the honest opener is rejected by
//!   `lean_pcs_verifier`, and the statement the contract returns hashes exactly that false claim (so the block cannot
//!   prove it).
//!
//! `LEANVM_GUEST=<prepared guest> cargo test --release -p leanvm_rec --test review_recursion -- --include-ignored --nocapture`

#![allow(clippy::needless_range_loop)]

mod support;

use support::{deep, middle_pass, xorshift};

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

use leanvm_middle::setup::Layout;
use leanvm_middle::verifier as middle;
use leanvm_rec::circuit::compile::{Compiled, Inputs, LOG_WIDTH, pi2};
use leanvm_rec::circuit::spec::{Failure, Source};
use leanvm_rec::eval::{call_inputs, checks, evaluate};
use leanvm_rec::inner::Recording;
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::contract::{self, Instance, calldata, record_verifier};
use leanvm_rec::pi2::prover::{self, Cheat, PublicValue, Setup, claims_hold, open, prove_cheating, verify_openings};
use leanvm_rec::pi2::verifier::Spec;
use leanvm_statement::field::E;
use leanvm_statement::transcript::{ChainChannel, Checks, statement_words};
use pcs_claim::lean_pcs::PcsClaim;
use primitives::field::F64;

/// The graph's and the Rust verifier's zero checks and claims on `(public, stream)`, asserted equal: the zero checks'
/// values (in order) and the encoded claims.
fn both(
    layout: &Layout,
    recorded: &Recording,
    public: &[u8; 32],
    stream: &[u8],
    label: &str,
) -> (Vec<E>, Vec<Vec<u8>>) {
    let mut channel = ChainChannel::new(middle::seed(&recorded.iv, public), stream, Checks::collect());
    let claims = middle::verify(layout, statement_words(public), &mut channel)
        .and_then(|claims| channel.finish().map(|()| claims))
        .unwrap_or_else(|e| panic!("{label}: the Rust verifier, its checks collected, fails: {e:?}"));
    let Checks::Collect { zero, nonzero } = channel.checks else {
        unreachable!()
    };
    let rust_claims: Vec<Vec<u8>> = claims.iter().map(|c| c.pcs().encode()).collect();
    let seed = recorded.seed(public);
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
#[ignore = "needs LEANVM_GUEST"]
fn the_graph_is_the_rust_verifier_on_any_stream() {
    deep(|| {
        let name = "M";
        let (pipeline, pass) = middle_pass(LOG_WIDTH);
        let layout = &pipeline.middle.layout;
        let recorded = Recording::middle(layout, pipeline.middle.iv);
        let (public, stream) = (pass.public, pass.middle.stream.clone());
        let (zero, claims) = both(layout, &recorded, &public, &stream, name);
        assert!(
            zero.iter().all(|x| *x == E::default()),
            "{name}: the real proof's checks hold"
        );
        let accepted = middle::claims(layout, &recorded.iv, &public, &stream).expect("M's proof");
        assert_eq!(claims, accepted.map(|c| c.encode()), "{name}: the real proof's claims");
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
            let (z, c) = both(layout, &recorded, &public, &s, &format!("{name}, byte {at} changed"));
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
            let s = contract::sample_stream(stream.len(), 0x5eed + k);
            both(layout, &recorded, &public, &s, &format!("{name}, random stream {k}"));
            let mut public = public;
            public[(xorshift(&mut seed) % 32) as usize] ^= 1 << (xorshift(&mut seed) % 8);
            let (z, _) = both(
                layout,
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
    });
}

/// The real circuit of `name`, compiled on `stream` (any bytes of the stream's length).
fn compiled(recorded: &Recording, public: [u8; 32], stream: &[u8]) -> Compiled {
    pi2(recorded, &Inputs { public, stream }, LOG_WIDTH)
}

#[test]
#[ignore = "π2's prover on the real circuit (2^23 positions), a dozen times"]
fn false_statements_end_to_end() {
    deep(|| {
        let (pipeline, pass) = middle_pass(LOG_WIDTH);
        let layout = &pipeline.middle.layout;
        let recorded1 = Recording::middle(layout, pipeline.middle.iv);
        let stream1 = pass.middle.stream.clone();
        let honest = compiled(&recorded1, pass.public, &stream1);
        assert_eq!(
            honest.finished.circuit.check(&honest.finished.witness, &honest.public),
            Ok(())
        );
        let circuit = adapt::adapt(&honest.finished.circuit);
        let spec = Spec::of(&circuit);
        let setup = Setup::new(&circuit);
        let calls = honest.finished.circuit.calls.clone();
        let inst = Instance::new(&circuit, &spec, setup.root(), &honest.inner_iv, &calls);
        let iv = inst.iv;
        let recorded2 = record_verifier(&spec);
        let log_n = circuit.log_n;

        // One attempt: π2's prover on `w` with the public data `(public_input, values)` and `cheat`; M's claims as
        // the block proves them. Returns which of π2's claims hold on the committed tables, whether the honest
        // opener's openings verify, and whether the contract returns the statement of M's claims and π2's.
        let attempt = |label: &str,
                       w: &[F64],
                       public_input: &[u8; 32],
                       values: &[PublicValue],
                       inner: &[PcsClaim],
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
            let verified = verify_openings(log_n, &reduced, &roots, &setup.root(), &openings).is_ok();
            let pi2_claims = prover::claims(log_n, &reduced, &roots, &setup.root());
            let block: Vec<PcsClaim> = inner.iter().chain(&pi2_claims).cloned().collect();
            let data = calldata(&contract::claim_of(public_input), &stream);
            // The contract's statement is that of M's claims as π2's circuit hashes them and of π2's three: a false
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
        let inner_honest = middle::claims(layout, &recorded1.iv, &pass.public, &stream1).expect("M's proof");
        let (public_input, values) = adapt::public_values(&honest.public);
        let witness = adapt::witness(&honest.finished.witness);

        // 0. The honest proof, and the cheats on a witness (they are then the honest proof).
        for cheat in cheats {
            assert_eq!(
                attempt("honest", &witness, &public_input, &values, &inner_honest, cheat),
                (vec![true; 3], true, true),
                "the honest proof"
            );
        }

        // 1. M streams that fail a zero check of M's verifier, one of each kind found: the circuit's witness on
        // them (every internal copy holds; a zero port does not), M's claims as that run gives them.
        let seed1 = recorded1.seed(&pass.public);
        let zero_of = |s: &[u8]| checks(&recorded1.graph, &evaluate(&recorded1.graph, seed1, &pass.public, s)).0;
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
        assert!(!found.is_empty(), "a failing check");
        let kinds: Vec<(usize, Vec<u8>)> = found.into_iter().collect();
        for (check, s) in &kinds {
            let m = compiled(&recorded1, pass.public, s);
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
            let values1 = evaluate(&recorded1.graph, seed1, &pass.public, s);
            let inner: Vec<PcsClaim> = call_inputs(&recorded1, &values1, s)
                .iter()
                .map(|c| PcsClaim::decode(c).expect("a claim"))
                .collect();
            let (public_input, values) = adapt::public_values(&m.public);
            assert_eq!(
                m.public.claim_hashes,
                inner
                    .iter()
                    .map(|c| leanvm_rec::statement::claim_hash(&c.encode()))
                    .collect::<Vec<_>>(),
                "the circuit's claim hashes are that run's claims'"
            );
            let w = adapt::witness(&m.finished.witness);
            for cheat in cheats {
                let (hold, verified, _) = attempt(
                    &format!("M's zero check {check} fails"),
                    &w,
                    &public_input,
                    &values,
                    &inner,
                    cheat,
                );
                assert_eq!(
                    hold,
                    [true, true, false],
                    "M's zero check {check} fails, {cheat:?}: the claim on Q is false"
                );
                assert!(
                    !verified,
                    "M's zero check {check} fails, {cheat:?}: Q's opening is rejected"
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
                    &inner,
                    cheat,
                );
                assert_eq!(hold, [true, true, false], "forced zero ports, {cheat:?}");
                assert!(!verified, "forced zero ports, {cheat:?}");
            }
        }

        // 1b. An M stream that passes every zero check with other claims: π2's proof of it is a true proof (M's
        // verifier does accept that stream, leaving those claims), and the statement is of *those* claims: not of the
        // real proof's.
        if let Some(s) = passing {
            let m = compiled(&recorded1, pass.public, &s);
            assert_eq!(m.finished.circuit.check(&m.finished.witness, &m.public), Ok(()));
            let values1 = evaluate(&recorded1.graph, seed1, &pass.public, &s);
            let inner: Vec<PcsClaim> = call_inputs(&recorded1, &values1, &s)
                .iter()
                .map(|c| PcsClaim::decode(c).expect("a claim"))
                .collect();
            assert_ne!(
                inner, inner_honest,
                "a changed stream that passes the checks leaves other claims"
            );
            let (public_input, values) = adapt::public_values(&m.public);
            let w = adapt::witness(&m.finished.witness);
            assert_eq!(
                attempt(
                    "a stream passing M's checks with other claims, its own claims declared",
                    &w,
                    &public_input,
                    &values,
                    &inner,
                    Cheat::None
                ),
                (vec![true; 3], true, true)
            );
            let (hold, _, accepted) = attempt(
                "the same, the real proof's claims declared",
                &w,
                &public_input,
                &values,
                &inner_honest,
                Cheat::None,
            );
            assert_eq!(hold, [true; 3]);
            assert!(
                !accepted,
                "M's claims proven are not the circuit's: the statement is not theirs"
            );
        }

        // 2. The honest witness with a hash of one of M's claims that is not the circuit's (each hash, a bit of each of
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
                        &inner_honest,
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
                    &inner_honest,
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
        // of ι, a padding one or a bit of M's IV: whichever that slot feeds).
        let c = &honest.finished.circuit;
        let hole = c.ports[c.ports.len() / 2].position as usize;
        let mut bad = honest.finished.witness.clone();
        bad[hole] = leanvm_statement::field::K(1);
        let (hold, verified, _) = attempt(
            "a hole moved off zero",
            &adapt::witness(&bad),
            &public_input,
            &values,
            &inner_honest,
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
                    &inner_honest,
                    cheat,
                );
                assert_eq!((hold, verified), (vec![true, true, false], false));
            }
        }
        println!("every false statement leaves a false claim on Q, which its opening does not prove");
    });
}
