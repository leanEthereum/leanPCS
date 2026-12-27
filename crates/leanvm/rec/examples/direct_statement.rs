// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π1 on chain (`leanvm_univariate::direct`, prototype p1 of `docs/pareto.md`): one proof's leanPCS statement with the
//! openings of its three claims (`C1`, `C2`, `F`), as a file for leanVM's aggregation (`pcs_claim::lean_pcs::
//! statement_file`, `mobile/aggregate`). The statement is what the direct contract returns on the proof's input in
//! EIP-8141's pure context.
//!
//! `LEANVM_TRACE=<dir of one trace> cargo run --release -p leanvm_rec --example direct_statement -- direct.pcs`

use leanvm_statement::shapes::PROGRAM_IV;
use leanvm_univariate::contract::record_verifier_with;
use leanvm_univariate::direct::{self, OnChain};
use leanvm_univariate::prover::prove::Config;
use leanvm_univariate::prover::trace::Trace;

#[global_allocator]
static ALLOCATOR: prover_alloc::ProverAlloc = prover_alloc::ProverAlloc;

fn main() {
    let out = std::env::args().nth(1).expect("the file to write");
    let dir = std::env::var_os("LEANVM_TRACE").expect("LEANVM_TRACE: a trace's directory");
    let job = move || {
        pcs_claim::threads_from_env();
        let mut trace = Trace::load(std::path::Path::new(&dir)).expect("a trace");
        trace.place();
        let (f, roots) = direct::setup_of(&trace);
        let config = Config {
            variant: leanvm_rec::PI1,
            low_memory: true,
            check: false,
            garbage: false,
            roots,
        };
        let public = trace.public_input();
        let (proof, _) = direct::prove(
            &trace,
            trace.keccak_flock(),
            &PROGRAM_IV,
            config,
            Some(&f),
            &direct::PIOP,
            |_| {},
        )
        .expect("π1's proof");
        let on = OnChain::new(record_verifier_with(&trace.shape(), leanvm_rec::PI1, &roots), PROGRAM_IV);
        let (input, _) = direct::honest(&proof, &public);
        let statement = on.run(&input).expect("the contract returns a statement");
        let opened: Vec<_> = proof.openings.iter().map(|o| (o.claim(), o.proof.clone())).collect();
        let file = pcs_claim::lean_pcs::statement_file(&statement, &opened);
        std::fs::write(&out, file).expect("written");
        let hex: String = statement.iter().map(|b| format!("{b:02x}")).collect();
        println!("{out}: π1 on chain, {} claims, statement {hex}", opened.len());
    };
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(job);
    thread.expect("a thread").join().expect("no panic");
}
