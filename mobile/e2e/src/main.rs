// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! `LEANVM_GUEST=<prepared guest> e2e [--repeat N] [--memory full|medium|low] [--low-memory] [--fast] [--once]
//! [--sequential]`: the recursion
//! end to end in one process, from a prepared guest to the leanVM proof of its statement: U, π1 and π2
//! (`leanvm_rec_2::pipeline`), then the aggregation of the frame's openings (`mobile/aggregate`). `PI2_ROWS=32` for
//! S32's rows (recursion Fast-Prover/High-Gas), `LEANVM_NUM_THREADS` for the pool.
//!
//! The first proof is timed from the process's start, its setups included: what a process that proves once pays.
//! Both setups are mostly one thread's work (π2's circuit and witness plan; the aggregation guest's compilation), so
//! they are overlapped: the guest compiles on its own thread from the start, and U's and π1's proofs run while π2's
//! per-circuit setup is made (`Pipeline::new_proving`). `--sequential` runs them one after the other, as the two
//! processes of the benchmarks do (the pipeline, then `aggregate`): the baseline. Then `--repeat` warm proofs
//! (default 3). The proofs are the same bytes either way (their Keccak-256s are printed); the openings are checked
//! by π2's contract's statement and leanVM's verifier of the aggregate, outside the timing.
//!
//! Memory: `--memory` is the aggregation's memory mode (`full` by default; `--low-memory` is `--memory low`); `--fast` the pipeline's fast provers (codewords
//! kept: faster, about 1.5 GB more, under the full-memory aggregation's peak); `--once` proves once and frees the
//! pipeline's tables and pages before the aggregation (`prover_alloc::release`), so that the process's peak is the
//! larger of the two steps', not more: for a phone of 4 GB.

use std::time::Instant;

use aggregate::Memory;
use leanvm_rec_2::circuit::compile::log_width_from_env;
use leanvm_rec_2::pipeline::{CAPACITY, Guest, Options, Pass, Pipeline};

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

/// The pass's claims with their openings, as leanVM's aggregation takes them.
fn opened(pipeline: &Pipeline, pass: &Pass) -> Vec<(aggregate::PcsClaim, Vec<u8>)> {
    let decode = |bytes: Vec<u8>| aggregate::PcsClaim::decode(&bytes).expect("a claim leanVM reads");
    (pipeline.opened(pass).into_iter())
        .map(|(claim, opening)| (decode(claim.encode()), opening))
        .collect()
}

fn median(x: &[f64]) -> f64 {
    let mut x = x.to_vec();
    x.sort_by(f64::total_cmp);
    x[x.len() / 2]
}

fn main() {
    let start = Instant::now();
    let (mut repeat, mut memory, mut sequential, mut fast, mut once) = (3usize, Memory::Full, false, false, false);
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--repeat" => repeat = args.next().and_then(|v| v.parse().ok()).expect("--repeat: a count"),
            "--low-memory" => memory = Memory::Low,
            "--memory" => {
                memory = match args.next().as_deref() {
                    Some("full") => Memory::Full,
                    Some("medium") => Memory::Medium,
                    Some("low") => Memory::Low,
                    other => panic!("--memory: full, medium or low, not {other:?}"),
                }
            }
            "--sequential" => sequential = true,
            "--fast" => fast = true,
            "--once" => once = true,
            other => panic!(
                "usage: e2e [--repeat N] [--memory full|medium|low] [--low-memory] [--fast] [--once] [--sequential], \
                 not {other}"
            ),
        }
    }
    let file = std::env::var_os("LEANVM_GUEST").expect("LEANVM_GUEST: a prepared guest");
    // The recorder and the compilers recurse deeply.
    let job = move || {
        let threads = pcs_claim::threads_from_env();
        aggregate::init(0);
        let options = Options {
            log_width: log_width_from_env(),
            fast,
            files: false,
        };
        let program = Guest::load(std::path::Path::new(&file)).expect("a prepared guest");
        let rate = aggregate::MIN_LOG_INV_RATE;
        let since = |from: Instant| from.elapsed().as_secs_f64();

        // The first proof, cold, with the setups.
        let (pipeline, pass, guest, proved_at) = if sequential {
            let pipeline = Pipeline::new(&program.program, CAPACITY, options).expect("the deployment");
            let pass = pipeline
                .prove(&program, false, &|_| {})
                .expect("a run within the capacity");
            let proved_at = since(start);
            let clock = Instant::now();
            aggregate::compile_guest();
            (pipeline, pass, since(clock), proved_at)
        } else {
            std::thread::scope(|s| {
                let guest = std::thread::Builder::new()
                    .stack_size(1 << 28)
                    .spawn_scoped(s, || {
                        let clock = Instant::now();
                        aggregate::compile_guest();
                        since(clock)
                    })
                    .expect("a thread");
                let (pipeline, pass) =
                    Pipeline::new_proving(&program, CAPACITY, options).expect("a run within the capacity");
                let proved_at = since(start);
                (pipeline, pass, guest.join().expect("the guest compiles"), proved_at)
            })
        };
        let statements = [opened(&pipeline, &pass)];
        let ready = since(start);

        // Outside the timing: the statement is π2's contract's, and its openings verify.
        let claims: Vec<_> = pipeline.opened(&pass).into_iter().map(|(c, _)| c).collect();
        let statement = pcs_claim::lean_pcs::pcs_statement(&claims);
        assert_eq!(
            pipeline.contract_statement(&pass),
            Some(statement),
            "the contract's statement"
        );
        assert_eq!(pipeline.verify_openings(&pass), Ok(()));
        let prints = pass.proofs().prints();
        let deployment = pipeline.prints();
        let (t, described, pass_total) = (pipeline.times, pipeline.described.clone(), pass.laps.total);

        // The aggregation; with `--once`, the pipeline's tables and pages freed first.
        let clock = Instant::now();
        drop(pass);
        let pipeline = if once {
            drop(pipeline);
            prover_alloc::release();
            None
        } else {
            Some(pipeline)
        };
        let first = aggregate::prove(&statements, memory, rate);
        let aggregation = since(clock);
        let cold = ready + aggregation;
        println!("{described}");
        println!(
            "COLD mode={} threads={threads} memory={memory:?} fast={fast} once={once} total={cold:.3} \
             proved_at={proved_at:.3} aggregation_from={ready:.3} aggregation={aggregation:.3} pi1_setup={:.3} \
             pi2_setup={:.3} guest={guest:.3} pipeline_pass={pass_total:.3}",
            if sequential { "sequential" } else { "overlapped" },
            t.pi1,
            t.pi2,
        );
        // Outside the timing: the aggregate proof verifies and attests the statement.
        assert!(
            first.proves(&[statement]),
            "the aggregate proof verifies and attests the statement"
        );
        let aggregate_print = first.print();

        // Warm proofs.
        let (mut proving, mut aggregating, mut both) = (vec![], vec![], vec![]);
        for pipeline in pipeline.iter().flat_map(|p| std::iter::repeat_n(p, repeat)) {
            let clock = Instant::now();
            let pass = pipeline
                .prove(&program, false, &|_| {})
                .expect("a run within the capacity");
            let proved = since(clock);
            let proof = aggregate::prove(&[opened(pipeline, &pass)], memory, rate);
            let all = since(clock);
            assert!(
                pass.proofs().prints() == prints,
                "the pipeline's proofs are the first pass's"
            );
            assert!(
                proof.print() == aggregate_print,
                "the aggregate proof is the first pass's"
            );
            proving.push(proved);
            aggregating.push(all - proved);
            both.push(all);
        }
        if !both.is_empty() {
            println!(
                "WARM passes={repeat} pipeline={:.3} aggregation={:.3} total={:.3}",
                median(&proving),
                median(&aggregating),
                median(&both)
            );
        }
        for (name, print) in deployment.iter().chain(&prints) {
            println!("{name} keccak {print}");
        }
        println!("aggregate proof keccak {aggregate_print} ({} B)", first.bytes().len());
        println!("peak RSS {:.2} GB", aggregate::peak_rss() as f64 / 1e9);
    };
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(job);
    thread.expect("a thread").join().expect("no panic");
}
