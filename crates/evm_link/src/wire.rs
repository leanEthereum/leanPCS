// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The EIP draft's PCS claim on the wire (`eip-draft_leanPCS.md`, `docs/PCS_CLAIM.md`), leanPCS's (leanVM
//! `acec1409`): `version || n || root (40) || ood || point || value`, `90 + 24 n` bytes, an element of `E` in 24 bytes.
//! The contracts pack claims in this format ([`crate::Item::DeclaredLeanClaim`]); `crates/pcs_claim` encodes, decodes
//! and opens them.

/// The PCS version a claim's first byte names: leanPCS's `1` (`lean_pcs_verifier::VERSION`).
pub const VERSION: u8 = 1;

/// The EIP's bound on a claim's variables `n` (`MAX_PCS_VARIABLES`): a claim with more is not well-formed.
pub const MAX_PCS_VARIABLES: usize = 32;

/// The bytes of an element of `E`: the low 24 bytes of the word `FIELD_MUL` takes, big-endian.
pub const ELEMENT_BYTES: usize = 24;

/// A claim's root: 40 bytes (SHAKE256-320, `crates/pcs_claim`'s `lean_pcs`). The frame's payload of a claim is
/// `K320(claim) = keccak256(claim || 0x00) || keccak256(claim || 0x01)[0..8]`, [`LEAN_PAYLOAD_BYTES`].
pub const LEAN_ROOT_BYTES: usize = 40;

/// The bytes of a frame payload of leanPCS: `K320` of the claim.
pub const LEAN_PAYLOAD_BYTES: usize = 40;

/// The bytes of a leanPCS claim on `n` variables: `90 + 24 n`.
pub const fn lean_claim_len(n: usize) -> usize {
    2 + LEAN_ROOT_BYTES + ELEMENT_BYTES * (n + 2)
}

/// The offset in a frame's `data` of payload `index`, payloads of `width` bytes after the scheme's byte.
pub const fn payload_offset(index: usize, width: usize) -> usize {
    1 + width * index
}
