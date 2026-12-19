// Derived from leanVM (https://github.com/leanEthereum/leanVM), commit c445e3d51a5a85031df47240595698f3b24897bf, file crates/pcs/src/lib.rs.
// MIT OR Apache-2.0 (see LICENSE-MIT, LICENSE-APACHE and AGENTS.md at the repository root).
// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// Removed here: `ring_switch`, `stack_open` and `tensor_algebra` (leanVM's ring switch and stacked openings of many
// claims, which this repository's openings do not use: each claim is opened alone, `crates/pcs_claim`).
// Added here: `transcript`, the trees' hash and the transcript the WHIR prover writes (leanPCS's); `sponge`, the
// trees' batched SHAKE256-320. On leanVM 7ded2a60's `primitives` and `parallel` (git dependencies) since 2026-12-18.
//! Tower-field polynomial commitment infrastructure.
//!
//! Boolean witnesses are packed into `K = GF(2^64)` and WHIR opens them
//! over its cubic extension `E = GF(2^192)`.

pub mod merkle;
pub mod ntt;
pub mod pack;
mod sponge;
pub mod transcript;
pub mod whir;
pub mod whir_config;
mod whir_induce;
mod whir_ntt_ext;

pub use pack::{LOG_PACKING, PaddingSpec};
