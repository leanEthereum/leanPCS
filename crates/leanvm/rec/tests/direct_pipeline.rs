// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! **π1 on chain** (`leanvm_univariate::direct`, prototype p1 of `docs/pareto.md`), timed as `tests/pipeline.rs` times
//! the recursion: from leanVM's Keccak VM trace to π1's direct proof (its stream, the frame's transcript) and its three
//! openings, low memory, the allocations of the provers' allocator (`prover_alloc`), no π2. The per-circuit setup (the
//! trace placed, `F` committed) is made once, apart. The first pass, cold, is printed apart; each pass's proof is the
//! first's, and its openings verify (outside the timing).
//!
//! `LEANVM_TRACE=<dir> cargo test --release -p leanvm_rec --test direct_pipeline -- --ignored --nocapture`
//! (`PIPELINE_REPEAT`, default 3; `PIPELINE_COOLDOWN`, default 2 s).

#[global_allocator]
static ALLOC: memprof::Counting = memprof::Counting;

#[cfg(any(target_os = "linux", target_os = "android"))]
#[unsafe(export_name = "_rjem_malloc_conf_2_conf_harder")]
static MALLOC_CONF_LAST: &[u8; 23] = b"retain:false,narenas:1\0";

#[allow(dead_code)]
mod memprof;

use std::time::Instant;

use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_univariate::contract::record_verifier_with;
use leanvm_univariate::direct;
use leanvm_univariate::prover::prove::Config;
use leanvm_univariate::prover::trace::Trace;

fn median(x: &[f64]) -> f64 {
    let mut x = x.to_vec();
    x.sort_by(f64::total_cmp);
    x[x.len() / 2]
}

#[test]
#[ignore]
fn trace_to_direct() {
    let Some(dir) = std::env::var_os("LEANVM_TRACE") else {
        println!("LEANVM_TRACE is not set: nothing to prove");
        return;
    };
    let job = move || {
        let repeat: usize = std::env::var("PIPELINE_REPEAT")
            .ok()
            .map_or(3, |x| x.parse().expect("a count"));
        let cooldown: u64 = std::env::var("PIPELINE_COOLDOWN")
            .ok()
            .map_or(2, |x| x.parse().expect("seconds"));
        let threads = pcs_claim::threads_from_env();
        parallel::init();
        println!("threads {threads}; memory: low-memory provers");
        let started = Instant::now();
        let mut trace = Trace::load(std::path::Path::new(&dir)).expect("a trace");
        trace.place();
        let loaded = started.elapsed().as_secs_f64();
        let started = Instant::now();
        let (f, roots) = direct::setup_of(&trace);
        let config = Config {
            variant: leanvm_rec::PI1,
            low_memory: true,
            check: false,
            garbage: false,
            roots,
        };
        let shape = trace.shape();
        let recorded = record_verifier_with(&shape, leanvm_rec::PI1, &roots);
        let public = trace.public_input();
        let claim = direct::claim_of(&public);
        println!(
            "loaded and placed in {loaded:.2} s; per circuit: F committed, π1's verifier recorded in {:.2} s",
            started.elapsed().as_secs_f64()
        );
        prover_alloc::release();
        let mut phases: Vec<(String, Vec<f64>)> = Vec::new();
        let mut first: Option<(Vec<u8>, Vec<Vec<u8>>)> = None;
        for pass in 0..=repeat {
            std::thread::sleep(std::time::Duration::from_secs(cooldown));
            let started = Instant::now();
            let mut streamed = 0.0;
            let (proof, report) = direct::prove(
                &trace,
                trace.keccak_flock(),
                &PROGRAM_IV,
                config,
                Some(&f),
                &direct::PIOP,
                |_| streamed = started.elapsed().as_secs_f64(),
            )
            .expect("π1's proof");
            let total = started.elapsed().as_secs_f64();
            // Outside the timing: the proof verifies (the Rust verifier and the openings), and is the first pass's.
            direct::verify(&recorded, &PROGRAM_IV, &claim, &proof).expect("the proof verifies");
            let bytes = (
                proof.stream.clone(),
                proof.openings.iter().map(|o| o.proof.clone()).collect::<Vec<_>>(),
            );
            match &first {
                None => first = Some(bytes),
                Some(f) => assert!(*f == bytes, "the proof is the first pass's"),
            }
            if pass == 0 {
                println!(
                    "first pass (cold): total {total:.3} s (π1 to its stream {streamed:.3} s); peak RSS {:.2} GB",
                    bench_harness::peak_rss_bytes() as f64 / 1e9
                );
                prover_alloc::release();
                let _ = std::fs::write("/proc/self/clear_refs", "5");
                continue;
            }
            let mut laps: Vec<(String, f64)> = vec![
                ("π1 (direct): proof, to its stream".into(), streamed),
                ("π1 (direct): its three openings".into(), total - streamed),
                ("total".into(), total),
            ];
            laps.extend(report.phases.iter().map(|&(name, secs)| (format!("  π1's phase: {name}"), secs)));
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
        let (stream, openings) = first.expect("a pass");
        let hex = |b: &[u8]| -> String { primitives::hash::hash(b).iter().map(|x| format!("{x:02x}")).collect() };
        println!("direct stream keccak {} ({} B)", hex(&stream), stream.len());
        println!("direct openings keccak {}", hex(&openings.concat()));
        println!("peak RSS {:.2} GB (the warm passes)", memprof::hwm() as f64 / 1e9);
    };
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(job);
    thread.expect("a thread").join().expect("no panic");
}
