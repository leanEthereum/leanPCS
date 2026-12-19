// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! `π2`'s circuit (SPEC-REC.md §2.3–§2.5, milestone R2): the PIOP-facing description ([`spec`]), the layout framework
//! ([`layout`]), Keccak-f and Keccak-256 ([`keccak`]: the sponge; [`keccak8`]: D8t's template), the small units ([`units`]).
//! The circuit is in rows of 8 (D8t, `docs/night/rd8t.md`); D16v's rows of 16 (SPEC-REC.md §2.4) are removed
//! (2026-12-19), the layout framework and π2's PIOP staying generic in the rows' width.
//! The compiler ([`compile`]) makes the circuit and its witness; [`plan`] replays the witness on any stream, made once
//! per circuit.

pub mod compile;
pub mod keccak;
pub mod keccak8;
pub mod layout;
pub mod plan;
pub mod spec;
pub mod units;

#[cfg(test)]
mod tests;
