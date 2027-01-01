// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
use isa::Program;
use lean_vm_core::cpu::{prove, public_input_bytes};
use leanvm_verifier::layout::gpow;
use leanvm_verifier::{Summary, verify_execution};
use primitives::field::F192;
use std::sync::OnceLock;

/// A loop of Keccak calls and a loop of field arithmetic whose counts the prover hints, so that the proofs of one program
/// fall into several classes.
pub fn program() -> &'static Program {
    static PROGRAM: OnceLock<Program> = OnceLock::new();
    PROGRAM.get_or_init(|| Program::__from_text(include_str!("classes.txt")).expect("a compiled program"))
}

pub fn input() -> [F192; 2] {
    [F192::new(3, 5, 0), F192::new(7, 11, 0)]
}

/// The stock proof of `steps` loop steps and `hashes` Keccak calls at the inverse rate `2^log_inv_rate`, and its summary.
pub fn proof((steps, hashes): (u64, u64), log_inv_rate: usize) -> (Vec<u8>, Summary) {
    let counts = [steps, hashes].map(gpow).map(|g| F192::new(g.c0, g.c1, g.c2));
    let witness = [("counts".to_string(), vec![counts.to_vec()])];
    let (bytes, _) = prove(program(), &witness, input(), log_inv_rate).expect("the stock prover");
    let summary =
        verify_execution(program().bytecode(), &public_input_bytes(&input()), &bytes).expect("an honest proof");
    (bytes, summary)
}
