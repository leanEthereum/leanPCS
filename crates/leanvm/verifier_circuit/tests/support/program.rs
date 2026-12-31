// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
use isa::Program;
use std::sync::OnceLock;
use zkdsl_compiler::{compile, parse_with_replacements};

/// A two-block Keccak and a loop of field arithmetic, so that every table and the Keccak reduction take rows. It
/// writes no public cell, so that each public input gives a proof of the same shape.
const SOURCE: &str = r#"
from snark_lib import *

LOOP_STEPS = LOOP_STEPS_PLACEHOLDER

def mix(value, tag):
    if tag == 0:
        return value
    return value * GEN + value

def main():
    digest = StackBuf(2)
    keccak_cells([5, 7, 5, 7, 5, 7, 5, 7, 5, 7], digest)

    chain = HeapBuf(LOOP_STEPS + 1)
    chain[1] = digest[0]
    for index in mul_range(1, GEN ** LOOP_STEPS):
        chain[index * GEN] = mix(chain[index] + index, index) + index
    return
"#;

const LOOP_STEPS: usize = 1024;

pub fn program() -> &'static Program {
    static PROGRAM: OnceLock<Program> = OnceLock::new();
    PROGRAM.get_or_init(|| {
        let replacements = [("LOOP_STEPS_PLACEHOLDER".to_string(), LOOP_STEPS.to_string())].into();
        Program::from(compile(
            &parse_with_replacements(SOURCE, &replacements).expect("a zkDSL program"),
        ))
    })
}
