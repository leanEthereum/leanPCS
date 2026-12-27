// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! An adversarial review of the hybrid verifiers (docs/hybrid.md, `leanvm_rec::side`), on the committed real proof at
//! 8 signatures, for the cut `PI2_CUT=22|21` (default 22). π2's circuit is checked exactly
//! (`spec::Circuit::check`: every push and every port's limbs against the public values), with π2's witness replayed
//! by the witness plan:
//!
//! - `binding`: every byte of π1's stream the contract hashes (the segments') and every byte of the extended stream's
//!   tail (the values the contract computes, the segments' input states), flipped at bits 0 and 7 in π2's witness
//!   alone: π2's witness is unchanged (π2 does not use the byte) or the circuit rejects it against the honest public
//!   values. So no value π2 uses of the contract's side is free. Then each segment's input state changed in the public
//!   values alone (the contract's side), π2's witness honest: rejected. (At 8 signatures every flip of a byte π2 uses
//!   is rejected; the side scalars π2 reads nothing of are, in p5, `C1`'s and `C2`'s roots and out-of-domain answers:
//!   claim words only.)
//! - `false_transcripts`: every read of π1's stream inside a segment (a 24-byte scalar, a root, a row count), bytes
//!   flipped, the chain recomputed (an honest contract on the false transcript): π2's circuit holds on π2's witness
//!   and its own public values exactly when π1's Rust verifier's checks hold.
//!
//! `PI2_CUT=21 cargo test --release -p leanvm_rec --test hybrid_review -- --ignored --nocapture --test-threads 1`

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use std::sync::atomic::{AtomicUsize, Ordering};

use leanvm_rec::circuit::compile::{Inputs, S32_LOG_WIDTH, cut_plan, expand};
use leanvm_rec::circuit::plan::WitnessPlan;
use leanvm_rec::side::{Cut, CutPlan};
use leanvm_statement::evm::record::Node;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_statement::transcript::chain_seed;

struct Setup {
    v: vectors::Vector,
    recorded: leanvm_univariate::contract::Recorded,
    plan: CutPlan,
    seed: [u8; 40],
    extended: Vec<u8>,
    compiled: leanvm_rec::circuit::compile::Compiled,
    wplan: WitnessPlan,
}

fn setup(cut: Cut) -> Setup {
    let v = vectors::committed("keccak8_rec4");
    let roots = vectors::setup_roots(&v);
    let recorded = leanvm_univariate::contract::record_verifier_with(&v.shape, vectors::variant_of(&v.config), &roots);
    let plan = cut_plan(&recorded, &PROGRAM_IV, cut);
    let seed = chain_seed(&[&leanvm_univariate::contract::NAME, &recorded.iv(&PROGRAM_IV), &v.public]);
    let extended = plan.extended(seed, v.stream());
    let inputs = Inputs {
        program_iv: PROGRAM_IV,
        public: v.public,
        stream: &extended,
    };
    let (compiled, wplan, ()) = WitnessPlan::compile_cut_with(&recorded, &inputs, S32_LOG_WIDTH, Some(&plan), |_| ());
    Setup {
        v,
        recorded,
        plan,
        seed,
        extended,
        compiled,
        wplan,
    }
}

/// π1's stream ranges the contract hashes (the segments' hashes).
fn segment_ranges(s: &Setup) -> Vec<std::ops::Range<usize>> {
    let (g, _) = expand(&s.recorded.graph);
    g.nodes
        .iter()
        .enumerate()
        .filter_map(|(id, node)| match *node {
            Node::Hash(_, from, to) if s.plan.contract[id] => Some(from as usize..to as usize),
            _ => None,
        })
        .collect()
}

fn run_parallel(n: usize, f: impl Fn(usize) + Sync) {
    let next = AtomicUsize::new(0);
    let workers = 8;
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= n {
                        break;
                    }
                    f(i);
                }
            });
        }
    });
}

#[test]
#[ignore]
fn binding() {
    let cut = Cut::from_env().unwrap_or(Cut::Hybrid22);
    vectors::deep(move || {
        let s = setup(cut);
        let circuit = &s.compiled.finished.circuit;
        let inputs = |stream: &[u8]| -> (Vec<leanvm_statement::field::K>, leanvm_rec::circuit::spec::PublicInputs) {
            s.wplan.witness(&Inputs {
                program_iv: PROGRAM_IV,
                public: s.v.public,
                stream,
            })
        };
        let (w0, p0) = inputs(&s.extended);
        assert_eq!(
            w0, s.compiled.finished.witness,
            "the plan replays the compiler's witness"
        );
        assert_eq!(circuit.check(&w0, &p0), Ok(()), "the honest witness");
        let pi1_len = s.recorded.stream_len;
        let mut bytes: Vec<usize> = segment_ranges(&s).into_iter().flatten().collect();
        bytes.extend(pi1_len..s.extended.len());
        println!(
            "{}: {} bytes to flip ({} in segments, tail {})",
            cut.name(),
            bytes.len(),
            bytes.len() - (s.extended.len() - pi1_len),
            s.extended.len() - pi1_len
        );
        let unused = AtomicUsize::new(0);
        let failures = std::sync::Mutex::new(Vec::new());
        let start = std::time::Instant::now();
        run_parallel(2 * bytes.len(), |i| {
            let (at, bit) = (bytes[i / 2], if i % 2 == 0 { 0 } else { 7 });
            let mut bad = s.extended.clone();
            bad[at] ^= 1 << bit;
            let (w, _) = inputs(&bad);
            if w == w0 {
                unused.fetch_add(1, Ordering::Relaxed);
                return;
            }
            if circuit.check(&w, &p0).is_ok() {
                failures.lock().unwrap().push((at, bit));
            }
        });
        let failures = failures.into_inner().unwrap();
        println!(
            "{}: {} flips, {} leave π2's witness unchanged, {} accepted with a changed witness ({:.1} s)",
            cut.name(),
            2 * bytes.len(),
            unused.load(Ordering::Relaxed),
            failures.len(),
            start.elapsed().as_secs_f64()
        );
        assert!(failures.is_empty(), "flips accepted by π2's circuit: {failures:?}");

        // The segments' input states (π2's digests the contract starts from), changed on the contract's side alone.
        for &(_, index) in &s.plan.exported {
            for (k, limb) in [(index, 0u8), (index, 1), (index + 1, 0), (index + 1, 2)] {
                let mut p = p0.clone();
                let x = &mut p.side[k as usize];
                match limb {
                    0 => x.c0 ^= 1,
                    1 => x.c1 ^= 1 << 63,
                    _ => x.c2 ^= 1,
                }
                assert!(
                    circuit.check(&w0, &p).is_err(),
                    "input state scalar {k} limb {limb} changed"
                );
            }
        }
        // Every side scalar π2 has a port for, changed alone in the public values: rejected; the others are listed.
        let mut unported = Vec::new();
        for k in 0..p0.side.len() {
            let mut p = p0.clone();
            p.side[k].c0 ^= 1;
            if circuit.check(&w0, &p).is_ok() {
                unported.push(k);
            }
        }
        println!(
            "{}: {} side scalars ({} reads), {} not read by π2's circuit: {unported:?}",
            cut.name(),
            p0.side.len(),
            s.plan.side.read_scalars(),
            unported.len()
        );
    });
}

#[test]
#[ignore]
fn false_transcripts() {
    let cut = Cut::from_env().unwrap_or(Cut::Hybrid22);
    vectors::deep(move || {
        let s = setup(cut);
        let circuit = &s.compiled.finished.circuit;
        let ranges = segment_ranges(&s);
        let inside = |at: usize| ranges.iter().any(|r| r.contains(&at));
        // Every read of π1's stream inside a segment: its offset and length.
        let (g, _) = expand(&s.recorded.graph);
        let mut reads: Vec<(usize, usize)> = g
            .nodes
            .iter()
            .filter_map(|n| match *n {
                Node::Input { offset, len } if inside(offset as usize) => Some((offset as usize, len as usize)),
                _ => None,
            })
            .collect();
        reads.sort();
        reads.dedup();
        let flips: Vec<(usize, u8)> = reads
            .iter()
            .flat_map(|&(at, len)| {
                // Every byte of a short integer (C1's row counts), else the first, a middle and the last byte.
                let picks: Vec<usize> = if len <= 8 {
                    (0..len).collect()
                } else {
                    vec![0, len / 2, len - 1]
                };
                picks.into_iter().map(move |k| (at + k, 0u8))
            })
            .collect();
        println!(
            "{}: {} reads in segments, {} flips",
            cut.name(),
            reads.len(),
            flips.len()
        );
        let roots = vectors::setup_roots(&s.v);
        let variant = vectors::variant_of(&s.v.config);
        // π1's verifier on a stream: whether its checks hold (its claims may differ from the proof's).
        let pi1_holds = |stream: &[u8]| -> bool {
            match leanvm_univariate::contract::rust_verifier_with(
                &s.v.shape,
                &PROGRAM_IV,
                &roots,
                &s.v.public,
                stream,
                variant,
            ) {
                Ok((_, zero, nonzero)) => {
                    zero.iter().all(|x| *x == Default::default()) && nonzero.iter().all(|x| *x != Default::default())
                }
                Err(_) => false,
            }
        };
        assert!(pi1_holds(s.v.stream()), "the honest transcript");
        let mismatched = std::sync::Mutex::new(Vec::new());
        let both = AtomicUsize::new(0);
        let start = std::time::Instant::now();
        run_parallel(flips.len(), |i| {
            let (at, bit) = flips[i];
            let mut stream = s.v.stream().to_vec();
            stream[at] ^= 1 << bit;
            let extended = s.plan.extended(s.seed, &stream);
            let (w, p) = s.wplan.witness(&Inputs {
                program_iv: PROGRAM_IV,
                public: s.v.public,
                stream: &extended,
            });
            let pi2 = circuit.check(&w, &p).is_ok();
            let pi1 = pi1_holds(&stream);
            if pi1 && pi2 {
                both.fetch_add(1, Ordering::Relaxed);
            }
            if pi1 != pi2 {
                mismatched.lock().unwrap().push((at, pi1, pi2));
            }
        });
        let mismatched = mismatched.into_inner().unwrap();
        println!(
            "{}: {} false transcripts; π1's checks and π2's circuit both hold on {} (claims changed only); \
             they disagree on {}: {mismatched:?} ({:.1} s)",
            cut.name(),
            flips.len(),
            both.load(Ordering::Relaxed),
            mismatched.len(),
            start.elapsed().as_secs_f64()
        );
        assert!(mismatched.is_empty(), "π2's circuit and π1's verifier disagree");
    });
}
