// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! One recursion's leanPCS statement with the openings of its six claims (π1's three, then π2's three), as a file for
//! leanVM's aggregation (`pcs_claim::lean_pcs::statement_file`, `mobile/aggregate`). The statement is what π2's
//! contract returns on the proof's input in EIP-8141's pure context.
//!
//! `LEANVM_GUEST=<prepared guest> cargo run --release -p leanvm_rec_2 --example recursion_statement -- leanvm.pcs`
//! (`PI2_ROWS=32` for S32's rows, recursion Fast-Prover/High-Gas; D8t's, Slow-Prover/Low-Gas, by default).

use leanvm_rec_2::circuit::compile::log_width_from_env;
use leanvm_rec_2::pipeline::{CAPACITY, Guest, Options, Pipeline};

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

fn main() {
    let out = std::env::args().nth(1).expect("the file to write");
    let file = std::env::var_os("LEANVM_GUEST").expect("LEANVM_GUEST: a prepared guest");
    // The recorder and the compilers recurse deeply.
    let job = move || {
        pcs_claim::threads_from_env();
        let options = Options {
            log_width: log_width_from_env(),
            fast: false,
            files: false,
        };
        let guest = Guest::load(std::path::Path::new(&file)).expect("a prepared guest");
        let pipeline = Pipeline::new(&guest.program, CAPACITY, options).expect("the deployment");
        let pass = pipeline
            .prove(&guest, false, &|_| {})
            .expect("a run within the capacity");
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
