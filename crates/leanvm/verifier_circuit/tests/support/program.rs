// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
use isa::Program;
use std::sync::OnceLock;

/// A two-block Keccak and a loop of field arithmetic, so that every table and the Keccak reduction take rows. It
/// writes no public cell, so that each public input gives a proof of the same shape.
pub fn program() -> &'static Program {
    static PROGRAM: OnceLock<Program> = OnceLock::new();
    PROGRAM.get_or_init(|| Program::__from_text(include_str!("program.txt")).expect("a compiled program"))
}
