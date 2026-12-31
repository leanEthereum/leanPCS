// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The recursion end to end, from a prepared guest (leanVM 9d50c92a3's frontend, `mobile/e2e/stock-guest`) to π2's
//! proof and openings (`leanvm_rec::pipeline`), timed: U, M's proof (with its three openings), π2's witness (replayed
//! on M's stream from the circuit's witness plan, `circuit::plan`), π2's proof and its three openings. π2 runs on its own
//! thread from M's stream on: its witness is replayed while M's openings run, then its proof waits for them
//! (docs/prover.md). The first pass, cold, is printed apart: a phone's single proof.
//!
//! What depends on the program and the capacity only is computed once, before the timed passes, and reported apart (the
//! per-circuit setup): M's setup root (its `F`), M's recorded verifier, π2's circuit (adapted) and its witness plan,
//! its spec, its setup commitment (`σ`, `κ`) and its IV. The first pass checks (outside the timing) that the replayed
//! witness and public inputs are those of the circuit compiled on its stream (`circuit::compile::pi2`), and that
//! circuit the cached one; each pass, that the six openings verify and that its proofs are the first pass's.
//!
//! `LEANVM_GUEST=<prepared guest> cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture`
//! (`PIPELINE_REPEAT`, default 3; `PIPELINE_COOLDOWN`, default 2 s; `PIPELINE_FAST` for the provers keeping their
//! codewords, on Android by default when 6 GiB are available, `PIPELINE_LOW` for the low-memory ones there;
//! `PIPELINE_TRACING` for the last pass's span tree). Low memory (the default): `Q` committed in parts, the allocations
//! of at least 2 MiB from the provers' allocator's first-fit arena (`prover_alloc`); the trees and the openings' deeper
//! codewords are `lean_pcs_prover`'s to keep or not. `PIPELINE_FILES`: the big tables in files (by default on Android
//! below 3 GiB available, `PIPELINE_NO_FILES` to refuse; docs/prover.md). `PI2_ROWS=32`: π2's circuit in S32's rows of
//! 32 (recursion Fast-Prover/High-Gas), D8t's rows of 8 (Slow-Prover/Low-Gas) by default.

#[global_allocator]
static ALLOC: memprof::Counting = memprof::Counting;

/// jemalloc's options read last (`malloc_conf_2_conf_harder`, a weak symbol jemalloc 5.3 reads after `allocator`'s
/// `malloc_conf` and the environment's): `retain:false` unmaps the virtual memory a freed extent leaves rather than
/// keeping it to grow into, and `narenas:1` gives every thread one arena, so that M's freed buffers serve π2 (which
/// runs on its own thread) and each proof's serve the next: a lower resident peak at the same time (docs/prover.md).
#[cfg(any(target_os = "linux", target_os = "android"))]
#[unsafe(export_name = "_rjem_malloc_conf_2_conf_harder")]
static MALLOC_CONF_LAST: &[u8; 23] = b"retain:false,narenas:1\0";

mod memprof;
mod support;

use leanvm_rec::circuit::compile::log_width_from_env;
use leanvm_rec::pipeline::{CAPACITY, Guest, Options, Pipeline, Proofs};

/// The memory the system can give without swapping (`MemAvailable`) from which, on Android, the pipeline runs the fast
/// provers: their resident peak is 3.4 GB at 8 signatures (π2 at `2^23` positions), the low-memory ones' 1.9 GB.
const FAST_MIN_AVAILABLE: u64 = 6 << 30;

/// The memory available below which, on Android, the low-memory pipeline keeps the big tables in files: a 4 GB phone
/// (1.5–1.7 GB available) cannot hold the 1.9 GB of the low-memory provers, and proves with files; an 8 GB phone
/// (3.7 GB available) keeps them in memory.
const FILES_BELOW_AVAILABLE: u64 = 3 << 30;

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
#[ignore = "times the proof chain for LEANVM_GUEST"]
fn guest_to_recursion() {
    let file = std::env::var_os("LEANVM_GUEST").expect("LEANVM_GUEST: a prepared guest");
    support::deep(move || {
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
        // The low-memory provers unless `PIPELINE_FAST` (M's first codewords and π2's `Q` codeword encoded again for
        // their openings, no stack kept between proofs). On Android, unless `PIPELINE_LOW`, the fast provers when the
        // system has the memory for them (`FAST_MIN_AVAILABLE`).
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
        // codewords are kept or encoded again as it decides. Low memory: the allocations of at least
        // `prover_alloc::DEFAULT_ARENA_MIB` (2 MiB) from the provers' allocator's arena, first fit from its lowest
        // address, their pages kept (`prover_alloc`); the fast provers: jemalloc's.
        if fast {
            prover_alloc::set_arena(0);
        }
        // With `PIPELINE_FILES` (low memory), M's and π2's big tables in files in the temporary directory
        // (`prover::Setup::map_files`), and on Android by default below `FILES_BELOW_AVAILABLE` (`PIPELINE_NO_FILES`
        // to refuse); then the anonymous resident memory's peak (which those leave out) is sampled.
        let files = !fast
            && (std::env::var_os("PIPELINE_FILES").is_some()
                || (cfg!(target_os = "android")
                    && std::env::var_os("PIPELINE_NO_FILES").is_none()
                    && available.is_some_and(|a| a < FILES_BELOW_AVAILABLE)));
        let anon = files;
        if anon {
            memprof::sample_anon();
        }
        if tracing {
            bench_harness::init_tracing();
        }

        // The per-circuit setup.
        let log_width = log_width_from_env();
        let started = std::time::Instant::now();
        let guest = Guest::load(std::path::Path::new(&file)).expect("a prepared guest");
        let loaded = started.elapsed().as_secs_f64();
        let options = Options { log_width, fast, files };
        let pipeline = Pipeline::new(&guest.program, CAPACITY, options).expect("the deployment");
        println!("{}", pipeline.described);
        let t = pipeline.times;
        println!(
            "{}: loaded in {loaded:.2} s; per circuit: M's setup root and recorded verifier {:.2} s, π2's circuit, witness plan, spec, setup commitment and IV {:.2} s (circuit and plan {:.2} s); range {:?}",
            std::path::Path::new(&file).display(),
            t.middle,
            t.pi2,
            t.planned,
            pipeline.range
        );

        // The per-circuit setup's freed pages returned.
        prover_alloc::release();
        println!("RSS after the per-circuit setup {:.2} GB", memprof::rss() as f64 / 1e9);
        if anon {
            println!(
                "anonymous resident after the per-circuit setup {:.2} GB (peak {:.2} GB), file pages {:.2} GB",
                memprof::rss_anon() as f64 / 1e9,
                memprof::take_anon_peak() as f64 / 1e9,
                memprof::rss_file() as f64 / 1e9
            );
        }
        println!(
            "memory after the per-circuit setup: live {:.2} GB, peak {:.2} GB",
            memprof::live() as f64 / 1e9,
            memprof::take_peak() as f64 / 1e9
        );
        let peaks = std::sync::Mutex::new(Vec::new());
        let mark = |name: &'static str| {
            let peak = memprof::take_peak();
            let anon_peak = if anon { memprof::take_anon_peak() } else { 0 };
            peaks
                .lock()
                .unwrap()
                .push((name, peak, memprof::live(), memprof::rss(), anon_peak));
        };
        let mut phases: Vec<(&str, Vec<f64>)> = Vec::new();
        // The first pass's proofs.
        let mut first: Option<Proofs> = None;
        // The anonymous resident peak of the warm passes, sampled.
        let mut warm_anon = 0;
        for pass in 0..=repeat {
            std::thread::sleep(std::time::Duration::from_secs(cooldown));
            // With `PIPELINE_TRACING`, the last pass's trace tree alone.
            let _quiet = (tracing && pass != repeat).then(bench_harness::suppress_tracing);
            peaks.lock().unwrap().clear();
            memprof::take_peak();
            if anon {
                memprof::take_anon_peak();
            }

            // The witness kept for the first pass's check alone.
            let out = pipeline
                .prove(&guest, pass == 0, &mark)
                .expect("a run within the capacity");
            let total = out.laps.total;
            if pass == 0 || pass == repeat {
                for (name, peak, live, rss, anon_peak) in peaks.lock().unwrap().iter() {
                    println!(
                        "memory, pass {pass}: live peak {:.2} GB up to {name}, live {:.2} GB after, RSS {:.2} GB{}",
                        *peak as f64 / 1e9,
                        *live as f64 / 1e9,
                        *rss as f64 / 1e9,
                        if anon {
                            format!(", anonymous peak {:.2} GB", *anon_peak as f64 / 1e9)
                        } else {
                            String::new()
                        }
                    );
                }
                let (arena_live, arena_touched) = memprof::arena_stats();
                println!(
                    "memory, pass {pass}: arena {arena_live:.2} GB handed out, {arena_touched:.2} GB written extent; RSS {:.2} GB, live {:.2} GB",
                    memprof::rss() as f64 / 1e9,
                    memprof::live() as f64 / 1e9
                );
            }
            if pass > 0 {
                let pass_anon = peaks.lock().unwrap().iter().map(|p| p.4).max().unwrap_or(0);
                warm_anon = warm_anon.max(pass_anon);
            }
            if pass == repeat {
                for (prover, phases) in [("M", &out.middle_phases), ("π2", &out.pi2_timings)] {
                    let phases: Vec<String> = phases.iter().map(|(name, secs)| format!("{name} {secs:.3}")).collect();
                    println!("pass {pass}: {prover}'s prover: {}", phases.join(", "));
                }
            }
            let l = out.laps;
            let laps: Vec<(&str, f64)> = vec![
                ("U: proof", l.stock),
                ("U: its execution (in the proof)", l.execution),
                ("M: circuit and witness", l.circuit),
                ("M: proof, to its stream", l.middle),
                ("M: its openings (π2's witness replayed meanwhile)", l.middle_openings),
                ("π2: its witness, replayed", l.replayed),
                ("π2: proof", l.proving),
                ("π2: openings", l.opening),
                ("total", total),
            ];

            // Outside the timing: the first pass's witness and public inputs are the compiler's on its stream, and its
            // circuit the cached one; the six openings verify; the proofs are the first's.
            if pass == 0 {
                pipeline.check_replay(&out);
            }
            assert_eq!(pipeline.verify_openings(&out), Ok(()));
            let proofs = out.proofs();
            drop(out);
            match &first {
                None => first = Some(proofs),
                Some(f) => {
                    assert!(
                        f.middle_stream == proofs.middle_stream && f.middle_openings == proofs.middle_openings,
                        "M's proof is the first pass's"
                    );
                    assert!(
                        f.pi2_stream == proofs.pi2_stream && f.pi2_openings == proofs.pi2_openings,
                        "π2's proof is the first pass's"
                    );
                }
            }
            if pass == 0 {
                // The first pass, cold (its pages faulted): a phone's single proof.
                println!(
                    "first pass (cold): total {total:.3} s (U {:.3} s, M to its stream {:.3} s, π2's proof {:.3} s, its openings {:.3} s)",
                    l.stock, l.middle, l.proving, l.opening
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
        // The deployment's and the proofs' fingerprints (the provers are deterministic).
        for (name, print) in pipeline.prints().iter().chain(&first.expect("a pass").prints()) {
            println!("{name} keccak {print}");
        }
        println!("peak RSS {:.2} GB (the warm passes)", memprof::hwm() as f64 / 1e9);
        if anon {
            println!(
                "peak anonymous resident {:.2} GB (the warm passes, sampled every 5 ms); file pages now {:.2} GB",
                warm_anon as f64 / 1e9,
                memprof::rss_file() as f64 / 1e9
            );
        }
    });
}
