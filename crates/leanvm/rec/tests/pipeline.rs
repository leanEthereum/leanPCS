// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The recursion end to end, from a Keccak VM trace (leanVM 9d50c92a3, `crates/leanvm/univariate/src/prover/
//! dump_keccak`) to π2's proof and openings, timed: π1-rec4's proof (with its three openings), π2's witness (replayed
//! on π1's stream from the circuit's witness plan, `circuit::plan`), π2's proof and its three openings. π2 runs on its own
//! thread from π1's stream on: its witness is replayed while π1's openings run, then its proof waits for them (overlapping
//! them was no faster, on x86 and on phones: `docs/PERF_PROVER.md`, "Rejected"; `docs/night/ppipe.md`). The first pass,
//! cold, is printed apart: a phone's single proof.
//!
//! What depends on the program and the shape only is computed once, before the timed passes, and reported apart (the
//! per-circuit setup): π1's setup root (its `F`), π1's recorded verifier, π2's circuit (adapted) and its witness plan,
//! its spec, its setup commitment (`σ`, `κ`) and its IV. The first pass checks (outside the timing) that the replayed
//! witness and public inputs are those of the circuit compiled on its stream (`circuit::compile::pi2`), and that
//! circuit the cached one; each pass, that π2's openings verify and that its proofs are the first pass's.
//!
//! `LEANVM_TRACE=<dir of one trace> cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture`
//! (`PIPELINE_REPEAT`, default 3; `PIPELINE_COOLDOWN`, default 2 s; `PIPELINE_FAST` for the provers keeping their
//! codewords, on Android by default when 6 GiB are available, `PIPELINE_LOW` for the low-memory ones there,
//! `PIPELINE_MEMPROF` for the big allocations at each phase's peak). Low memory (the default): `Q` committed in
//! parts, the allocations of at least `PIPELINE_ARENA` MiB (2) from the provers' allocator's first-fit arena
//! (`prover_alloc`); the trees and the openings' deeper codewords are `lean_pcs_prover`'s to keep or not.
//! `PIPELINE_SMAPS` lists the resident mappings (`docs/night/rmem2.md`). `PI2_ROWS=32`: π2's circuit in S32's rows of
//! 32 (`docs/night/s32gas.md`), D8t's rows of 8 by default.

#[global_allocator]
static ALLOC: memprof::Counting = memprof::Counting;

/// jemalloc's options read last (`malloc_conf_2_conf_harder`, a weak symbol jemalloc 5.3 reads after `allocator`'s
/// `malloc_conf` and the environment's): `retain:false` unmaps the virtual memory a freed extent leaves rather than
/// keeping it to grow into, and `narenas:1` gives every thread one arena, so that π1's freed buffers serve π2 (which
/// runs on its own thread) and each proof's serve the next: the warm passes' resident peak 15.8 GB → 10.8 GB on AVX2
/// (an Intel Core Ultra 7 265), the time the same (`docs/night/rprov.md`). A proposal for leanVM's `allocator`.
#[cfg(any(target_os = "linux", target_os = "android"))]
#[unsafe(export_name = "_rjem_malloc_conf_2_conf_harder")]
static MALLOC_CONF_LAST: &[u8; 23] = b"retain:false,narenas:1\0";

mod memprof;

use std::time::Instant;

#[path = "../../univariate/tests/vectors/mod.rs"]
mod vectors;

use leanvm_rec::circuit::compile::{Inputs, LOG_WIDTH, log_width_from_env, pi2};
use leanvm_rec::circuit::plan::WitnessPlan;
use leanvm_rec::pi2::adapt;
use leanvm_rec::pi2::prover::{self, Setup, open, prove, verify_openings};
use leanvm_rec::pi2::verifier::Spec;
use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_univariate::prover::prove::{Config, prove_streaming_with};
use leanvm_univariate::prover::trace::Trace;

/// At the reference trace (the 128-signature trace whose π1-rec4 proof is `keccak128_rec4.txt`), the leading bytes of
/// the Keccak-256s of π1's stream, π1's openings, π2's stream and π2's openings (the openings as their `Debug` text).
const REFERENCE_PRINTS: [&str; 4] = ["6d1721f5", "dd9036d2", "14de9120", "4d2e6758"];

/// The memory the system can give without swapping (`MemAvailable`) from which, on Android, the pipeline runs the fast
/// provers: their resident peak is 6.3 to 6.8 GB at 8 signatures (π2 at `2^24` positions), the low-memory ones' 3.4 GB.
/// A Galaxy S25 (12 GB, 6.7 GB available) runs them without swapping, 15% faster; an 8 GB phone (3.7 GB available)
/// cannot (`docs/night/ppipe.md`).
const FAST_MIN_AVAILABLE: u64 = 6 << 30;

/// `MemAvailable` from `/proc/meminfo`, in bytes, where the system has it.
fn mem_available() -> Option<u64> {
    let info = std::fs::read_to_string("/proc/meminfo").ok()?;
    let kb: u64 = info
        .lines()
        .find_map(|line| line.strip_prefix("MemAvailable:"))?
        .trim()
        .trim_end_matches("kB")
        .trim()
        .parse()
        .ok()?;
    Some(kb << 10)
}

fn median(x: &[f64]) -> f64 {
    let mut x = x.to_vec();
    x.sort_by(f64::total_cmp);
    x[x.len() / 2]
}

#[test]
#[ignore]
fn trace_to_recursion() {
    let Some(dir) = std::env::var_os("LEANVM_TRACE") else {
        println!("LEANVM_TRACE is not set: nothing to prove");
        return;
    };
    vectors::deep(move || {
        let repeat: usize = std::env::var("PIPELINE_REPEAT")
            .ok()
            .map_or(3, |x| x.parse().expect("a count"));
        let cooldown: u64 = std::env::var("PIPELINE_COOLDOWN")
            .ok()
            .map_or(2, |x| x.parse().expect("seconds"));
        let threads = pcs_claim::threads_from_env();
        parallel::init();
        println!("threads {threads}");
        let tracing = std::env::var_os("PIPELINE_TRACING").is_some();
        let memprof = std::env::var_os("PIPELINE_MEMPROF").is_some();
        // The low-memory provers unless `PIPELINE_FAST` (π1's `C1` codeword and π2's `Q` codeword encoded again for
        // their openings, no stack kept between proofs: `docs/night/rprov.md`). On Android, unless `PIPELINE_LOW`, the
        // fast provers when the system has the memory for them (`FAST_MIN_AVAILABLE`).
        let available = mem_available();
        let fast = std::env::var_os("PIPELINE_FAST").is_some()
            || (cfg!(target_os = "android")
                && std::env::var_os("PIPELINE_LOW").is_none()
                && available.is_some_and(|a| a >= FAST_MIN_AVAILABLE));
        println!(
            "memory: {} provers ({:.2} GB available)",
            if fast { "fast" } else { "low-memory" },
            available.unwrap_or(0) as f64 / 1e9
        );
        // The commitments and openings are `lean_pcs_prover`'s: its trees keep no level below 4, its deeper levels'
        // codewords are kept or encoded again as it decides.
        memprof::TRACK.store(memprof, std::sync::atomic::Ordering::Relaxed);
        // Low memory: the allocations of at least `PIPELINE_ARENA` MiB (default `prover_alloc::DEFAULT_ARENA_MIB`, 2;
        // 0 for jemalloc's) from the provers' allocator's arena, first fit from its lowest address, their pages kept
        // (`prover_alloc`, `docs/night/rmem2.md`).
        if let Some(mib) = std::env::var("PIPELINE_ARENA")
            .ok()
            .map(|v| v.parse::<usize>().expect("MiB"))
        {
            prover_alloc::set_arena(mib);
        } else if fast {
            prover_alloc::set_arena(0);
        }
        // With `PIPELINE_PURGE`, the freed pages returned after each proof, inside its time (no gain with the arena
        // and the level-1 codewords encoded again: `docs/night/rmem2.md`).
        let purge = std::env::var_os("PIPELINE_PURGE").is_some();
        // With `PIPELINE_LATE_STRIPE`, Flock's lincheck stripe made from `z` after the zerocheck.
        let late_stripe = std::env::var_os("PIPELINE_LATE_STRIPE").is_some();
        if tracing {
            bench_harness::init_tracing();
        }

        // The per-circuit setup.
        let started = Instant::now();
        let mut trace = Trace::load(std::path::Path::new(&dir)).expect("a trace");
        trace.place();
        let loaded = started.elapsed().as_secs_f64();
        let started = Instant::now();
        let shape = trace.shape();
        // π1's setup commitment `F`, made once (its root the contract's), for every proof's opening of it.
        let pi1_f = leanvm_univariate::prover::setup::SetupCommitment::new(
            &shape,
            &leanvm_univariate::prover::columns::setup_polys(&trace),
        );
        let roots = pi1_f.roots();
        let config = Config {
            variant: leanvm_rec::PI1,
            low_memory: !fast,
            check: false,
            garbage: false,
            roots,
        };
        let recorded = leanvm_univariate::contract::record_verifier_with(&shape, leanvm_rec::PI1, &roots);
        let pi1_setup = started.elapsed().as_secs_f64();
        let public = trace.public_input();
        // π2's circuit and its witness plan depend on π1's verifier only: compiled on a zero stream.
        let started = Instant::now();
        let zeros = vec![0u8; recorded.stream_len];
        let log_width = log_width_from_env();
        let (compiled, plan) = WitnessPlan::compile(
            &recorded,
            &Inputs {
                program_iv: PROGRAM_IV,
                public,
                stream: &zeros,
            },
            log_width,
        );
        println!(
            "π2's circuit: rows of {}, 2^{} positions ({} used), π1's claims hashed {:?}",
            1 << log_width,
            compiled.finished.stats.log_n,
            compiled.finished.stats.positions_used,
            compiled.finished.circuit.hashed
        );
        let planned = started.elapsed().as_secs_f64();
        let circuit = adapt::adapt(&compiled.finished.circuit);
        let spec = Spec::of(&circuit);
        let setup = Setup::with_memory(
            &circuit,
            if fast {
                prover::Memory::Fast
            } else {
                prover::Memory::Low
            },
        );
        let digest = circuit.digest();
        let iv = prover::iv(&compiled.pi1_iv, &digest, &setup.root(), setup.ood(), circuit.log_n);
        let pi2_setup = started.elapsed().as_secs_f64();
        drop(compiled);
        println!(
            "{}: loaded and placed in {loaded:.2} s; per circuit: π1's setup root and recorded verifier {pi1_setup:.2} s, π2's circuit, witness plan, spec, setup commitment and IV {pi2_setup:.2} s (circuit and plan {planned:.2} s)",
            std::path::Path::new(&dir).display()
        );

        memprof::report("the per-circuit setup");
        println!("RSS after the per-circuit setup {:.2} GB", memprof::rss() as f64 / 1e9);
        println!(
            "memory after the per-circuit setup: live {:.2} GB, peak {:.2} GB",
            memprof::live() as f64 / 1e9,
            memprof::take_peak() as f64 / 1e9
        );
        let peaks: std::sync::Mutex<Vec<(&str, usize, usize, usize)>> = std::sync::Mutex::new(vec![]);
        let peaks = &peaks;
        let mark = |name: &'static str| {
            let peak = memprof::take_peak();
            peaks
                .lock()
                .unwrap()
                .push((name, peak, memprof::live(), memprof::rss()));
            memprof::report(name);
        };
        let mark = &mark;
        let mut phases: Vec<(&str, Vec<f64>)> = Vec::new();
        // The first pass's π1 stream and openings, π2 stream and openings.
        type Proofs = (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>);
        let mut first: Option<Proofs> = None;
        for pass in 0..=repeat {
            std::thread::sleep(std::time::Duration::from_secs(cooldown));
            // With `PIPELINE_TRACING`, the last pass's trace tree alone.
            let _quiet = (tracing && pass != repeat).then(bench_harness::suppress_tracing);
            peaks.lock().unwrap().clear();
            memprof::take_peak();
            memprof::report("before the pass");

            let started = Instant::now();
            // π2 on its own thread from π1's stream on (`prove_streaming` hands it over before π1's openings): its
            // witness replayed, its proof and its openings, while π1's openings run.
            let (stream_tx, stream_rx) = std::sync::mpsc::channel::<Vec<u8>>();
            let (done_tx, done_rx) = std::sync::mpsc::channel::<()>();
            let (plan, circuit, spec, setup, iv) = (&plan, &circuit, &spec, &setup, &iv);
            let (pi1_proof, streamed, pi1_done, out2) = std::thread::scope(|s| {
                // The senders moved in here, so that a failure of π1's proof drops them as it unwinds: π2's thread
                // then fails on its `recv` instead of waiting forever, and the scope's join reports both.
                let (stream_tx, done_tx) = (stream_tx, done_tx);
                let prover2 = s.spawn(move || {
                    let stream = stream_rx.recv().expect("π1's stream: π1's proof failed before it");
                    let clock = Instant::now();
                    let (witness, public2) = adapt::replay(
                        plan,
                        &Inputs {
                            program_iv: PROGRAM_IV,
                            public,
                            stream: &stream,
                        },
                    );
                    let (public_input, values) = adapt::public_values(&public2);
                    let replayed = clock.elapsed().as_secs_f64();
                    mark("π2's witness replayed");
                    // π2's proof waits for π1's openings.
                    done_rx
                        .recv()
                        .expect("π1's openings: π1's proof failed after its stream");
                    let clock = Instant::now();
                    let proved = tracing::info_span!("π2: proof").in_scope(|| {
                        prove(
                            circuit,
                            spec,
                            setup,
                            iv,
                            &leanvm_rec::pi2::contract::claim_of(&public_input),
                            &values,
                            &witness,
                        )
                    });
                    let proving = clock.elapsed().as_secs_f64();
                    // The witness kept for the first pass's check alone: a prover frees it here (134 MB).
                    let witness = (pass == 0).then_some(witness);
                    mark("π2's proof");
                    if std::env::var_os("PI2_PROFILE").is_some() {
                        for (name, secs) in &proved.timings {
                            eprintln!("    prove: {secs:7.3} s  {name}");
                        }
                    }
                    let clock = Instant::now();
                    let stream2 = proved.stream.clone();
                    let (reduced, roots2, openings) =
                        tracing::info_span!("π2: openings").in_scope(|| open(proved, setup));
                    let opening = clock.elapsed().as_secs_f64();
                    mark("π2's openings");
                    (
                        witness,
                        public2,
                        stream2,
                        reduced,
                        roots2,
                        openings,
                        [replayed, proving, opening],
                    )
                });
                let mut streamed = 0.0;
                let (proof, report) = tracing::info_span!("π1-rec4").in_scope(|| {
                    prove_streaming_with(
                        &trace,
                        trace.keccak_flock_with(!late_stripe),
                        &PROGRAM_IV,
                        config,
                        Some(&pi1_f),
                        |stream| {
                            streamed = started.elapsed().as_secs_f64();
                            mark("π1's proof to its stream");
                            stream_tx.send(stream.to_vec()).expect("π2 waits")
                        },
                    )
                    .expect("π1's proof")
                });
                let pi1_done = started.elapsed().as_secs_f64();
                if std::env::var_os("PIPELINE_NOTES").is_some() {
                    for (phase, secs) in &report.phases {
                        eprintln!("    π1 phase: {secs:7.3} s  {phase}");
                    }
                    for note in &report.notes {
                        eprintln!("    π1: {note}");
                    }
                }
                mark("π1's openings");
                // π2 may have failed: its `join` says so.
                let _ = done_tx.send(());
                (proof, streamed, pi1_done, prover2.join().expect("no panic"))
            });
            // With `purge`, the freed pages returned after each proof, inside its time.
            if purge {
                prover_alloc::release();
            }
            let total = started.elapsed().as_secs_f64();
            if pass == 0 || pass == repeat {
                for (name, peak, live, rss) in peaks.lock().unwrap().iter() {
                    println!(
                        "memory, pass {pass}: live peak {:.2} GB up to {name}, live {:.2} GB after, RSS {:.2} GB",
                        *peak as f64 / 1e9,
                        *live as f64 / 1e9,
                        *rss as f64 / 1e9
                    );
                }
                let (arena_live, arena_touched) = memprof::arena_stats();
                println!(
                    "memory, pass {pass}: arena {arena_live:.2} GB handed out, {arena_touched:.2} GB written extent; RSS {:.2} GB, live {:.2} GB",
                    memprof::rss() as f64 / 1e9,
                    memprof::live() as f64 / 1e9
                );
            }

            let (witness, public2, stream, reduced, roots2, openings, [replayed, proving, opening]) = out2;
            let laps: Vec<(&str, f64)> = vec![
                ("π1-rec4: proof, to its stream", streamed),
                (
                    "π1-rec4: its openings (π2's witness replayed meanwhile)",
                    pi1_done - streamed,
                ),
                ("π2: its witness, replayed", replayed),
                ("π2: proof", proving),
                ("π2: openings", opening),
                ("total", total),
            ];

            // Outside the timing: the first pass's witness and public inputs are the compiler's on its stream, and its
            // circuit the cached one; π2's openings verify; the proofs are the first's.
            if pass == 0 {
                let compiled = pi2(
                    &recorded,
                    &Inputs {
                        program_iv: PROGRAM_IV,
                        public,
                        stream: &pi1_proof.stream,
                    },
                    log_width,
                );
                assert!(
                    adapt::adapt(&compiled.finished.circuit).digest() == digest,
                    "the circuit is the cached one"
                );
                assert!(
                    witness.as_ref().expect("the first pass's witness") == &adapt::witness(&compiled.finished.witness)
                        && public2 == compiled.public,
                    "the replayed witness is the compiler's"
                );
            }
            assert_eq!(
                verify_openings(circuit.log_n, &reduced, &roots2, &setup.root(), setup.ood(), &openings),
                Ok(())
            );
            let opened = format!("{:?}", &openings.proofs).into_bytes();
            let opened1 = format!("{:?}", pi1_proof.openings.iter().map(|o| &o.proof).collect::<Vec<_>>()).into_bytes();
            match &first {
                None => first = Some((pi1_proof.stream.clone(), opened1, stream, opened)),
                Some((s1, o1, s2, o2)) => {
                    assert!(
                        s1 == &pi1_proof.stream && o1 == &opened1,
                        "π1's proof is the first pass's"
                    );
                    assert!(s2 == &stream && o2 == &opened, "π2's proof is the first pass's");
                }
            }
            drop((pi1_proof, witness));
            if pass == 0 {
                // The first pass, cold (its pages faulted): a phone's single proof.
                println!(
                    "first pass (cold): total {total:.3} s (π1 to its stream {streamed:.3} s, π2's proof {proving:.3} s, its openings {opening:.3} s)"
                );
                // The warm passes' resident peak apart: the first pass's checks (π2's circuit compiled again) freed,
                // their pages returned, and the high-water mark reset (Linux: `clear_refs` 5).
                println!(
                    "peak RSS {:.2} GB up to the first pass and its checks",
                    bench_harness::peak_rss_bytes() as f64 / 1e9
                );
                prover_alloc::release();
                let _ = std::fs::write("/proc/self/clear_refs", "5");
                continue;
            }
            for (k, (name, secs)) in laps.into_iter().enumerate() {
                if phases.len() <= k {
                    phases.push((name, Vec::new()));
                }
                phases[k].1.push(secs);
            }
        }
        println!("{repeat} warm passes ({cooldown} s cooldown), medians:");
        for (name, secs) in &phases {
            println!(
                "  {:7.3} s  {name}   (passes {:?})",
                median(secs),
                secs.iter().map(|t| format!("{t:.3}")).collect::<Vec<_>>()
            );
        }
        // The proofs' fingerprints: at the reference trace, π1's stream is the committed vector's
        // (`keccak128_rec4.txt`), and the four Keccak-256s below are pinned (the provers are deterministic).
        let (s1, o1, s2, o2) = first.expect("a pass");
        let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
        let prints = [
            ("pi1 stream", hex(&primitives::hash::hash(&s1))),
            ("pi1 openings", hex(&primitives::hash::hash(&o1))),
            ("pi2 stream", hex(&primitives::hash::hash(&s2))),
            ("pi2 openings", hex(&primitives::hash::hash(&o2))),
        ];
        for (name, print) in &prints {
            println!("{name} keccak {print}");
        }
        // The committed vector read at the reference shape only (from the source tree, which a phone does not have).
        let reference = (shape == leanvm_rec::REFERENCE).then(|| vectors::committed(leanvm_rec::PI1_VECTOR_128));
        let d8t = log_width == LOG_WIDTH;
        if let Some(reference) = reference.filter(|r| d8t && r.shape == shape && r.public == public) {
            assert_eq!(reference.stream(), &s1[..], "π1's stream is the committed vector's");
            println!("π1's stream is the committed vector {}'s", leanvm_rec::PI1_VECTOR_128);
            for ((name, print), pinned) in prints.iter().zip(REFERENCE_PRINTS) {
                assert!(print.starts_with(pinned), "{name}: {print}, pinned {pinned}…");
            }
        }
        println!("peak RSS {:.2} GB (the warm passes)", memprof::hwm() as f64 / 1e9);
        // With `PIPELINE_SMAPS`, the mappings holding the most resident memory now.
        if std::env::var_os("PIPELINE_SMAPS").is_some() {
            let smaps = std::fs::read_to_string("/proc/self/smaps").unwrap_or_default();
            let mut maps: Vec<(usize, String)> = vec![];
            let mut head = String::new();
            for line in smaps.lines() {
                if line
                    .split_whitespace()
                    .next()
                    .is_some_and(|w| w.contains('-') && !w.ends_with(':'))
                {
                    head = line.to_string();
                } else if let Some(kb) = line.strip_prefix("Rss:") {
                    let kb: usize = kb.trim().trim_end_matches(" kB").trim().parse().unwrap_or(0);
                    maps.push((kb, head.clone()));
                }
            }
            maps.sort_by(|a, b| b.0.cmp(&a.0));
            for (kb, head) in maps.iter().take(12) {
                println!("smaps: {:8.1} MB  {head}", *kb as f64 / 1e3);
            }
        }
    });
}
