// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! One recursion's leanPCS statement with the openings of its six claims (π1's three, then π2's three), as a file for
//! leanVM's aggregation (`pcs_claim::lean_pcs::statement_file`, `mobile/aggregate`). The statement is what π2's
//! contract returns on the proof's input in EIP-8141's pure context.
//!
//! `LEANVM_TRACE=<dir of one trace> cargo run --release -p leanvm_rec --example recursion_statement -- leanvm.pcs`
//! (`PI2_ROWS=32` for S32's rows, recursion Fast-Prover/High-Gas; D8t's, Slow-Prover/Low-Gas, by default; with
//! `PI2_CUT=22|21`, the hybrid cuts of docs/pareto.md, p2 and p5).

use leanvm_rec::circuit::compile::log_width_from_env;
use leanvm_rec::pipeline::{Options, Pipeline};

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

fn main() {
    let out = std::env::args().nth(1).expect("the file to write");
    let trace = std::env::var_os("LEANVM_TRACE").expect("LEANVM_TRACE: a trace's directory");
    // The recorder and the compilers recurse deeply.
    let job = move || {
        pcs_claim::threads_from_env();
        let options = Options {
            log_width: log_width_from_env(),
            fast: false,
            files: false,
            cut: leanvm_rec::side::Cut::from_env(),
            one_setup: leanvm_rec::pi2::one_setup::from_env(),
        };
        let pipeline = Pipeline::new(std::path::Path::new(&trace), options).expect("a trace");
        let pass = pipeline.prove(false, &|_| {});
        let statement = pipeline
            .contract_statement(&pass)
            .expect("the contract returns a statement");
        let opened = pipeline.opened(&pass);
        let file = pcs_claim::lean_pcs::statement_file(&statement, &opened);
        std::fs::write(&out, file).expect("written");
        let hex: String = statement.iter().map(|b| format!("{b:02x}")).collect();
        println!("{out}: {}, {} claims, statement {hex}", pipeline.described, opened.len());
    };
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(job);
    thread.expect("a thread").join().expect("no panic");
}
