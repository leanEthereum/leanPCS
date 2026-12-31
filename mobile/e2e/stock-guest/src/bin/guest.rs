// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! `guest COUNT LOG_INV_RATE FILE`: the benchmark guest of COUNT signatures, compiled once, with the witness of its
//! execution, its public input and its class at the stock rate 2^-LOG_INV_RATE, written to FILE for the pipeline
//! (`leanvm_rec::guest`).
#[path = "../fixture.rs"]
mod fixture;
#[path = "../../../../../crates/leanvm/rec/src/guest.rs"]
mod guest;

use isa::Program;
use lean_vm_core::cpu::{execute, from_scalar};
use leanvm_verifier::E;

/// The class of the execution at the stock rate 2^-`log_inv_rate`.
fn class(log_inv_rate: u64, program: &Program, witness: &guest::Witness, input: [E; 2]) -> guest::Class {
    let streams: Vec<_> = witness
        .iter()
        .map(|(name, entries)| {
            let entries = entries
                .iter()
                .map(|entry| entry.iter().copied().map(from_scalar).collect())
                .collect();
            (name.clone(), entries)
        })
        .collect();
    let run = execute(program, &streams, input.map(from_scalar)).expect("the prepared execution");
    assert!(run.unconstrained_reads.is_empty(), "unconstrained reads in the guest");
    (log_inv_rate, run.mem.len().ilog2().into(), run.rows().map(|n| n as u64))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [count, log_inv_rate, file] = args.as_slice() else {
        panic!("usage: guest COUNT LOG_INV_RATE FILE");
    };
    let count: usize = count.parse().expect("a count");
    let log_inv_rate: u64 = log_inv_rate.parse().expect("a rate's log inverse");
    let (program, mut witness, input) = fixture::leaf(0..count);
    let class = class(log_inv_rate, &program, &witness, input);
    let text = guest::write(&program, &witness, input, class);
    let (read, read_witness, read_input, read_class) = guest::read(&text);
    assert_eq!(read_class, class);
    assert_eq!(Program::from(read).stacked_bytecode(), program.stacked_bytecode());
    witness.sort_by(|a, b| a.0.cmp(&b.0));
    assert!(read_witness == witness && read_input == input, "the text reads back");
    std::fs::write(file, text).expect("written");
}
