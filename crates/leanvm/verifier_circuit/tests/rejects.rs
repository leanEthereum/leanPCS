// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The circuit rejects each proof that the stock verifier rejects for its class, and a proof of a class outside its
//! range has no witness.

#[path = "support/cases.rs"]
mod cases;
#[path = "support/program.rs"]
mod guest;

use cases::{cases, verdict};
use lean_vm_core::cpu::{prove, public_input_bytes};
use leanvm_verifier::{MAX_STACKED_LOG, VerifierError, verify_execution};
use leanvm_verifier_circuit::{Range, Shape, build};
use primitives::field::F192;

#[test]
fn each_region_rejects() {
    let bytecode = guest::program().bytecode();
    let input = [F192::new(3, 5, 0), F192::new(7, 11, 0)];
    let (proof, _) = prove(guest::program(), &[], input, 2).expect("the stock prover");
    let public_input = public_input_bytes(&input);
    let summary = verify_execution(bytecode, &public_input, &proof).expect("an honest proof");
    let shape = Shape::of(&summary);
    let range = Range {
        low: shape.clone(),
        high: shape,
        capacity: MAX_STACKED_LOG,
    };
    for case in cases(bytecode, &range, public_input, &proof, &summary) {
        assert!(!verdict(bytecode, &case).satisfied, "{}", case.name);
        if case.stock.is_none() {
            let built = build(bytecode, &case.range, &case.public_input, &case.proof);
            assert_eq!(built.err(), Some(VerifierError::AnnouncedTableSizes));
        }
    }
}
