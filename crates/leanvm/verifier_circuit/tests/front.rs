// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The walk through the stacked claims on stock proofs of several classes and rates in the range of a capacity: the
//! proofs share one circuit, each witness satisfies it with the stock's public values, and a changed GKR scalar breaks
//! it.

#[path = "support/classes.rs"]
mod classes;
use classes::{input, program, proof};
use lean_vm_core::cpu::public_input_bytes;
use leanvm_rec_1::circuit::Circuit;
use leanvm_verifier::{E, Summary};
use leanvm_verifier_circuit::builder::record;
use leanvm_verifier_circuit::transcript::Transcript;
use leanvm_verifier_circuit::{Range, Shape, public_words, walk};

/// The circuit of the walk of `bytes` in `range`, whether its witness satisfies it with the stock's public values, and
/// the input words, the bytecode point and the bytecode value of `summary` as public values.
fn front(range: &Range, bytes: &[u8], summary: &Summary) -> (Circuit, bool) {
    let bytecode = program().bytecode();
    let layout = range.layout(bytecode).expect("an admitted range");
    let public_input = public_input_bytes(&input());
    let ((), circuit, witness) = record(|| {
        let words = public_words(&public_input);
        let mut transcript = Transcript::new(bytes, bytecode.fiat_shamir_iv(), words);
        let opening = walk(&mut transcript, &layout, range, words);
        opening.target.limbs().iter().for_each(|word| word.public());
    });
    let point = &summary.bytecode_point;
    let value = bytecode.evaluate(point).expect("a point of the bytecode's length");
    let stock = (public_input.as_chunks::<8>().0.iter())
        .map(|word| u64::from_be_bytes(*word))
        .chain(point.iter().chain([&value]).flat_map(|e: &E| [e.c0, e.c1, e.c2]));
    let target = circuit.public[circuit.public.len() - 3..]
        .iter()
        .map(|&cell| witness[cell as usize]);
    let public: Vec<u64> = stock.chain(target).collect();
    let satisfied = circuit.check(&witness, &public).is_ok();
    (circuit, satisfied)
}

#[test]
#[ignore = "needs a program with hinted counts compiled for the ISA of leanVM 467b974b"]
fn proofs_of_several_classes_and_rates_share_one_front() {
    let proofs = [((1024, 1), 1), ((2048, 300), 2), ((4096, 600), 4)].map(|(counts, rate)| proof(counts, rate));
    let bytecode = program().bytecode();
    let stack_logs = proofs
        .each_ref()
        .map(|(_, summary)| Shape::of(summary).layout(bytecode).unwrap().stack_log);
    let range = Range::capacity(bytecode, stack_logs.into_iter().max().unwrap()).unwrap();
    let mut circuits = Vec::new();
    for (bytes, summary) in &proofs {
        assert!(range.has(&Shape::of(summary)));
        let (circuit, satisfied) = front(&range, bytes, summary);
        assert!(satisfied, "{:?}", Shape::of(summary));
        let mut tampered = bytes.clone();
        tampered[24 * 13] ^= 1;
        assert!(!front(&range, &tampered, summary).1);
        circuits.push(circuit);
    }
    assert!(circuits.windows(2).all(|pair| pair[0] == pair[1]));
}
