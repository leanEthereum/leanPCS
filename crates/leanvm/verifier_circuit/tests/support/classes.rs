// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
#[allow(dead_code)]
#[path = "../../../rec_2/src/guest.rs"]
mod prepared;

use isa::Program;
use lean_vm_core::BaseProver;
use lean_vm_core::cpu::{from_scalar, public_input_bytes};
use leanvm_verifier::{E, Summary, verify_execution};
use std::sync::OnceLock;
use std::{env, fs};

/// The prepared guest at `LEANVM_GUEST`: the unified aggregation program, its witness streams and its public input.
fn guest() -> &'static (Program, prepared::Witness, [E; 2]) {
    static GUEST: OnceLock<(Program, prepared::Witness, [E; 2])> = OnceLock::new();
    GUEST.get_or_init(|| {
        let file = env::var_os("LEANVM_GUEST").expect("LEANVM_GUEST: a prepared guest");
        let text = fs::read_to_string(file).expect("the guest file");
        let (program, witness, input, _) = prepared::read(&text).expect("a prepared guest");
        (Program::from(program), witness, input)
    })
}

pub fn program() -> &'static Program {
    &guest().0
}

pub fn public_input() -> [u8; 32] {
    public_input_bytes(&guest().2.map(from_scalar))
}

/// The stock proof of the guest's run at the inverse rate `2^log_inv_rate`, and its summary.
pub fn proof(log_inv_rate: usize) -> (Vec<u8>, Summary) {
    let (program, witness, input) = guest();
    let (bytes, _) = BaseProver::prove(program, witness, *input, log_inv_rate).expect("the stock prover");
    let summary = verify_execution(program.bytecode(), &public_input(), &bytes).expect("an honest proof");
    (bytes, summary)
}
