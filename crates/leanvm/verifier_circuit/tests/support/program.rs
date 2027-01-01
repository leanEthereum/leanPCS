// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
use isa::Program;
use primitives::field::{F192, g_pow};
use std::sync::OnceLock;

/// leanVM's program `chain` at 1000 loop steps (leanVM 467b974b, `crates/prover/lean_vm_core/tests/compiled/chain1000.txt`): a
/// two-block Keccak and a loop of field arithmetic, so that every table and the Keccak reduction take rows.
pub fn program() -> &'static Program {
    static PROGRAM: OnceLock<Program> = OnceLock::new();
    PROGRAM.get_or_init(|| Program::__from_text(include_str!("program.txt")).expect("a compiled program"))
}

/// The public input that the program computes. Copied from leanVM 467b974b,
/// `crates/prover/lean_vm_core/tests/suite/fixture.rs`.
#[allow(dead_code)]
pub fn input() -> [F192; 2] {
    let loop_steps = 1000;
    let message: Vec<u8> = [5u64, 7]
        .repeat(5)
        .into_iter()
        .flat_map(|v| [v, 0])
        .flat_map(u64::to_le_bytes)
        .collect();
    let (low, high) = leanvm_verifier::Digest(primitives::hash::hash(&message)).halves();
    let digest = [F192::from(low), F192::from(high)];
    let mut value = digest[0];
    let mut index = F192::ONE;
    let generator = F192::from(g_pow(1));
    for _ in 0..loop_steps {
        let candidate = value + index;
        let product = candidate * generator;
        value = (if product == F192::ZERO {
            candidate
        } else {
            product + candidate
        }) + index;
        index *= generator;
    }
    [value, digest[1] * generator + digest[1]]
}
