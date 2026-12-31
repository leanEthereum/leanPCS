// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The middle prover proves a stock verifier circuit and the verifier checks its three openings.

#[path = "support/program.rs"]
mod guest;
use guest::program;
use isa::Program;
use lean_vm_core::cpu::{prove, public_input_bytes};
use leanvm_middle::prover::Memory;
use leanvm_middle::prover::tables::Tables;
use leanvm_middle::setup::Setup;
use leanvm_middle::verifier::accepts;
use leanvm_verifier::{MAX_STACKED_LOG, verify_execution};
use leanvm_verifier_circuit::{Range, Shape, build, circuit};
use primitives::field::F192;
use std::panic::catch_unwind;

/// The setup of the proof's circuit, the middle proof of its witness, and the check with the three openings.
fn middle(program: &Program, public_input: &[u8; 32], bytes: &[u8]) -> Setup {
    let bytecode = program.bytecode();
    let summary = verify_execution(bytecode, public_input, bytes).expect("an honest proof");
    let range = class_range(Shape::of(&summary));
    let (circuit, witness) = build(bytecode, &range, public_input, bytes).expect("the circuit");
    let setup = Setup::new(&circuit, program.stacked_bytecode(), &range.bytes(), Memory::Low);
    let (proof, _) = leanvm_middle::prover::prove(&setup, Tables::new(&setup, &witness), |_| ());
    assert!(accepts(&setup.layout, &setup.iv, public_input, &proof));
    println!(
        "{} Keccak-f, {} gates, {} records, stacks {:?}, stream {} bytes, openings {:?} bytes",
        circuit.permutations.len(),
        circuit.gates.len(),
        circuit.shuffles.iter().map(|s| s.to.len()).sum::<usize>(),
        setup.layout.stacks,
        proof.stream.len(),
        proof.openings.each_ref().map(Vec::len),
    );
    setup
}

fn class_range(shape: Shape) -> Range {
    Range {
        low: shape.clone(),
        high: shape,
        capacity: MAX_STACKED_LOG,
    }
}

#[test]
fn a_stock_proof_has_a_middle_proof() {
    let public_input = [F192::new(3, 5, 0), F192::new(7, 11, 0)];
    let (bytes, _) = prove(program(), &[], public_input, 1).expect("the stock prover");
    let input = public_input_bytes(&public_input);
    let setup = middle(program(), &input, &bytes);
    // Setup from the range alone must give the same fixed root, IV and port tags.
    let shape = Shape::of(&verify_execution(program().bytecode(), &input, &bytes).unwrap());
    let range = class_range(shape.clone());
    let (alone, _) = circuit(program().bytecode(), &range).unwrap();
    let words = program().stacked_bytecode();
    let mut other_program = words.to_vec();
    let instructions = words.len() >> leanvm_verifier::layout::BUS_BITS;
    other_program[4 * instructions] ^= 1;
    assert!(leanvm_verifier::Bytecode::new(&other_program).is_ok());
    let mut other_shape = shape;
    other_shape.log_inv_rate = 2;
    let other_range = class_range(other_shape);
    for (words, bytes) in [(&other_program[..], range.bytes()), (words, other_range.bytes())] {
        assert!(catch_unwind(|| Setup::new(&alone, words, &bytes, Memory::Low)).is_err());
    }
    let alone = Setup::new(&alone, program().stacked_bytecode(), &range.bytes(), Memory::Low);
    assert_eq!(
        (alone.layout.fixed, alone.iv, &alone.layout.ports),
        (setup.layout.fixed, setup.iv, &setup.layout.ports)
    );
}
