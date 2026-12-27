// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π1-rec4: a univariate PIOP for the Keccak VM's statement (leanVM 9d50c92a3), the recursion's inner proof:
//! docs/pi1.md.
//!
//! [`verifier::reduce`] is the verifier, generic over the scalar it computes on: on `E` with the chain it
//! is the verifier in Rust; on the recorder's symbol it is the graph ([`contract`]) π2's circuit is compiled from.

#![forbid(unsafe_code)]

pub mod claims;
pub mod contract;
pub mod direct;
pub mod domain;
pub mod heap;
pub mod prover;
pub mod stacks;
pub mod verifier;

pub use leanvm_statement::flock_min::Variant;
pub use verifier::{Combination, KECCAK_REC4, Opening, Reduced, Shape, reduce, reduce_combined};
