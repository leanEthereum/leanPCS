// Vendored from leanVM (https://github.com/leanEthereum/leanVM), commit c445e3d51a5a85031df47240595698f3b24897bf, file crates/fiat_shamir/src/lib.rs.
// MIT OR Apache-2.0 (see LICENSE-MIT, LICENSE-APACHE and AGENTS.md at the repository root).
// CREDIT: the duplex challenger of https://github.com/Plonky3/Plonky3 (`challenger`), MIT OR Apache-2.0.
// Added here: leanPCS's transcript (`lean_pcs`, after leanVM `acec1409`'s `fiat_shamir_prover`), the trees' hash as a
// trait (`merkle::TreeHash`) and the transcript a WHIR prover writes as one (`lean_pcs::WhirTranscript`).
// Removed here: leanVM `c445e3d5`'s own transcript (`FiatShamirState`, `compress`, `digest_words`, the module
// `transcript`: its `ProverState` and `Proof`) and its Keccak-256 trees and pruned paths (`merkle`): the openings are
// leanPCS's. Its tests of the duplex are `lean_pcs`'s, on leanPCS's state.
//! Fiat-Shamir state and proof transport, leanPCS's ([`lean_pcs`]). The state is a duplex sponge over
//! Keccak-f\[1600\], in overwrite mode.
//!
//! The state is 25 lanes: the rate is lanes `0..16` and the capacity lanes `16..25`. Absorbed
//! scalars wait, up to four, and a permutation takes them all: scalar `i` overwrites lanes
//! `4i..4i + 4` with its three limbs and a domain tag, the rate past the last scalar is zeroed, and
//! the capacity carries over. A fifth scalar, or a challenge, permutes what is waiting; every
//! challenge takes a permutation of its own. So sending a round's coefficients and drawing its
//! challenge is one permutation.

pub mod lean_pcs;
pub mod merkle;
