// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The middle proof establishes satisfaction of a fixed circuit of Keccak-f calls, field gates and shuffles. See
//! `docs/middle.md`.
//!
//! The [`circuit`] module checks a witness. The [`setup`] module compiles the wiring and commits the fixed table.
//! The [`prover`] produces a stream and three openings. The [`verifier`] uses [`packed_chi`] and [`bus`] on concrete
//! scalars or on symbols for the recursive circuit.

#![forbid(unsafe_code)]

pub mod bus;
pub mod circuit;
pub mod domain;
mod layout;
pub mod prover;
pub mod setup;
mod stack;
pub mod verifier;
mod wiring;
