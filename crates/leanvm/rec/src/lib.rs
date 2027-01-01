// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Recursion for the verifier of the middle proof M (docs/recursion.md): `π2`, a SNARK of M's
//! verifier minus its openings, its circuit compiled from that verifier's recorded graph, and the contract that runs
//! `π2`'s verifier.
//!
//! M is `crates/leanvm/middle`'s proof of the stock proof U. Its verifier, run on the recorder's symbol, is a graph
//! (`leanvm_statement::evm::record`): the stream's reads, the transcript's chain, `E`'s additions and products, the
//! checks, and the declared claims. That graph is the circuit `π2` proves, PCS openings excluded.
//!
//! - [`eval`]: the graph evaluated on a real proof's calldata, every node's value: the witness `π2`'s prover starts
//!   from.
//! - [`inner`]: that graph of M's verifier, recorded once for each program.
//! - [`circuit`]: `π2`'s circuit (D8t, rows of 8) and its witness, compiled from the graph; `circuit::spec` is the
//!   PIOP's interface (docs/recursion.md).
//! - [`pi2`]: `π2`'s PIOP: prover, verifier, contract.
//! - [`statement`]: the EIP draft's claim hashes and statement (`h40`, `pcs_statement`), which π2 returns.
//! - [`pipeline`]: the recursion end to end, from a prepared guest ([`guest`]) through U and M to π2's proof and
//!   openings.

#![forbid(unsafe_code)]

pub mod circuit;
pub mod eval;
pub mod guest;
pub mod inner;
pub mod pi2;
pub mod pipeline;
pub mod statement;
