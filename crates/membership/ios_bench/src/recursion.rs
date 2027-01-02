// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The recursion's pipeline (`leanvm_rec_2::pipeline`, which `crates/leanvm/rec_2/tests/pipeline.rs` times on hosts and
//! Android) for the iOS app: π2 in S32's rows of 32 or D8t's of 8, the low-memory provers. The deployment's setup once, then one cold
//! proof and `repeat` warm ones; each proof's openings verified and its proofs the first's; the four prints (the
//! Keccak-256s of π1's and π2's streams and openings) are the host's at the same guest. On Apple targets, each step's
//! footprint and its peak since the step before.

use std::path::Path;
use std::sync::mpsc;
use std::time::Duration;

use leanvm_rec_2::pipeline::{CAPACITY, Guest, Options, Pipeline, Proofs};

use crate::{machine, median, memory, phases};

/// Runs the pipeline on the prepared guest `file`, π2's rows of `1 << log_width` positions (`circuit::compile::LOG_WIDTH`,
/// `S32_LOG_WIDTH`); each line of its report goes to `log`, and the summary line (medians of the warm proofs) is
/// returned.
pub fn run(file: &Path, log_width: u8, repeat: usize, log: &mut dyn FnMut(&str)) -> String {
    phases::start();
    let (tx, rx) = mpsc::channel::<String>();
    let file = file.to_owned();
    // The recorder and the compiler recurse deeply: the pipeline on a thread with a deep stack, its lines sent here.
    let worker = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || prove(&file, log_width, repeat, &tx))
        .expect("a thread");
    for line in rx {
        log(&line);
    }
    worker.join().unwrap_or_else(|e| std::panic::resume_unwind(e))
}

fn prove(file: &Path, log_width: u8, repeat: usize, tx: &mpsc::Sender<String>) -> String {
    let say = |line: String| {
        let _ = tx.send(line);
    };
    let threads = pcs_claim::threads_from_env();
    let cores = std::thread::available_parallelism().map_or(0, |n| n.get());
    say(format!("machine {}, {cores} cores, threads {threads}", machine()));
    let guest = Guest::load(file).unwrap_or_else(|e| panic!("no guest at {}: {e}", file.display()));
    let pipeline = Pipeline::new(
        &guest.program,
        CAPACITY,
        Options {
            log_width,
            fast: false,
            // π2 at `2^23` positions (D8t): its big tables in files, which iOS does not count.
            files: log_width == leanvm_rec_2::circuit::compile::LOG_WIDTH,
        },
    )
    .unwrap_or_else(|e| panic!("no deployment of the guest at {}: {e}", file.display()));
    let t = pipeline.times;
    say(pipeline.described.clone());
    say(format!(
        "setup: π1's setup and recorded verifier {:.2} s; π2's circuit, plan, spec, setup \
         commitment and IV {:.2} s; {}",
        t.pi1,
        t.pi2,
        memory()
    ));
    for line in phases::take() {
        say(format!("setup: {line}"));
    }
    let footprint = prover_alloc::footprint().is_some();
    let mut first: Option<Proofs> = None;
    let mut laps = vec![];
    for pass in 0..=repeat {
        std::thread::sleep(Duration::from_secs(2));
        let mark = |name: &'static str| {
            if footprint {
                let _ = tx.send(format!("pass {pass}: {}", phases::mark(name)));
            }
        };
        let out = pipeline.prove(&guest, false, &mark).expect("a run within the capacity");
        assert_eq!(pipeline.verify_openings(&out), Ok(()), "π2's openings verify");
        let l = out.laps;
        if pass == repeat {
            let profile: Vec<String> = (out.pi2_timings.iter())
                .map(|(name, secs)| format!("{name} {secs:.3}"))
                .collect();
            say(format!("pass {pass}: π2's prover: {}", profile.join(", ")));
        }
        let proofs = out.proofs();
        drop(out);
        say(format!(
            "pass {pass} ({}): total {:.3} s (U {:.3} s; π1's circuit {:.3} s, π1 to its stream {:.3} s, its openings \
             {:.3} s; π2's witness replayed {:.3} s, its proof {:.3} s, its openings {:.3} s); {}",
            if pass == 0 { "cold" } else { "warm" },
            l.total,
            l.stock,
            l.circuit,
            l.pi1,
            l.pi1_openings,
            l.replayed,
            l.proving,
            l.opening,
            memory()
        ));
        match &first {
            None => first = Some(proofs),
            Some(f) => assert!(f == &proofs, "pass {pass}'s proofs are the first's"),
        }
        if pass > 0 {
            laps.push(l);
        }
    }
    let prints = first.expect("a pass").prints();
    for (name, print) in &prints {
        say(format!("{name} keccak {print}"));
    }
    let m = |f: fn(&leanvm_rec_2::pipeline::Laps) -> f64| median(laps.iter().map(f).collect());
    format!(
        "median of {repeat} warm proofs: total {:.3} s (U {:.3} s, π1 to its stream {:.3} s, π2's proof {:.3} s, its \
         openings {:.3} s); prints {}; threads {threads}; {}",
        m(|l| l.total),
        m(|l| l.stock),
        m(|l| l.pi1),
        m(|l| l.proving),
        m(|l| l.opening),
        prints.iter().map(|(_, p)| &p[..8]).collect::<Vec<_>>().join("/"),
        memory()
    )
}
