// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The EIP draft's claim hashes and statement as π2 uses them (π2v10, `docs/night/eipfaithful.md`): `evm_link::wire`'s
//! (`h40(tag, x) = keccak256(tag32 ‖ x ‖ 0x00) ‖ keccak256(tag32 ‖ x ‖ 0x01)[0..8]`, `tag32` the tag then zeros to 32 bytes, `claim_hash = h40("leanPCS-claim", ·)`,
//! `pcs_statement`; the draft's test vectors in `crates/pcs_claim/tests/eip_vectors.rs`). π2's circuit computes
//! [`claim_hash`] of π1's claims (`circuit::compile`, `Sponge::k320` of the tagged claim); π2's verifier and contract
//! return [`statement_of_hashes`] of those three hashes, then of π2's own claims (three in D8t, four in S32).

pub use evm_link::wire::{
    CLAIM_TAG, H40_BYTES as HASH_BYTES, STATEMENT_TAG, claim_hash, h40, pcs_statement, statement_of_hashes, tag32,
};
