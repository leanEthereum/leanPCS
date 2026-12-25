// Part of this repository. Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch
// PCS-openings-aggregation, commit 651453c6 (`flock::quotient`). MIT OR Apache-2.0; see AGENTS.md.
//! Zero-knowledge Merkle membership with SHAKE256-320 (`h40`): the membership protocol **v5z** ([`v5z`],
//! `docs/membership.md`), the statement reduced to three one-point PCS claims (the EIP's, `pcs_claim`: on the
//! witness table `W`, the circuit's wiring and the quotient table `T`) by a few field elements and no sumcheck, the
//! claims opened by leanVM's plain WHIR ([`opening`]) and the proof statistically zero knowledge by what is committed
//! (`W` masked, `T` in its kernel layout, random padding rows).
//!
//! - [`v5z`]: the protocol: its circuit on the half domain, index, layouts, prover and verifier
//!   ([`v5z::verifier::reduce`], generic in its scalar, so that the same code is the EVM contract,
//!   `crates/membership/evm`).
//! - [`circuit`]: the membership circuit (one χ gate on bits, [`circuit::membership`]) and its witness;
//!   [`statement`]: the statement and its secret.
//! - [`domain`], [`ntt`], [`half`], [`poly`]: the Cantor-basis domain, its transforms, the half domain's labels and
//!   the prover's polynomial kernels; [`scalar`]: the verifier's scalar and channel; [`transcript`]: the SHAKE256-320
//!   Fiat–Shamir chain; [`opening`]: commitments and openings.

pub mod circuit;
pub mod domain;
pub mod half;
pub mod ntt;
pub mod opening;
pub mod poly;
pub mod scalar;
pub mod statement;
pub mod transcript;
pub mod v5z;
