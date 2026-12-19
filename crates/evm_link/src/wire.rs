// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The EIP draft's PCS claim on the wire (`eip-draft_leanPCS.md`, `docs/PCS_CLAIM.md`), leanPCS's (leanVM
//! `5544ac75`): `version || n || root (40) || ood || point || value`, `90 + 24 n` bytes, an element of `E` in 24 bytes.
//! The contracts pack claims in this format ([`crate::Item::DeclaredLeanClaims`]); `crates/pcs_claim` encodes, decodes
//! and opens them.
//!
//! **A frame of PCS claims** declares a *list* of claims (since 2026-12-19, `docs/night/listhash.md`): its `data` is
//! `PCS_SCHEME` then one 40-byte payload, `K320(claim_1 || claim_2 || … || claim_k)`, the claims' encodings
//! concatenated (self-delimiting: each claim's length is `90 + 24 n`, `n` its second byte). One payload a frame, the
//! frame `1 + 40` bytes whatever the number of claims.

/// The PCS version a claim's first byte names: leanPCS's `1` (`lean_pcs_verifier::VERSION`).
pub const VERSION: u8 = 1;

/// The EIP's bound on a claim's variables `n` (`MAX_PCS_VARIABLES`): a claim with more is not well-formed.
pub const MAX_PCS_VARIABLES: usize = 32;

/// The bytes of an element of `E`: the low 24 bytes of the word `FIELD_MUL` takes, big-endian.
pub const ELEMENT_BYTES: usize = 24;

/// A claim's root: 40 bytes (SHAKE256-320, `crates/pcs_claim`'s `lean_pcs`). A frame's payload is `K320(list) =
/// keccak256(list || 0x00) || keccak256(list || 0x01)[0..8]` of its list of claims, [`LEAN_PAYLOAD_BYTES`].
pub const LEAN_ROOT_BYTES: usize = 40;

/// The bytes of a frame payload of leanPCS: `K320` of the frame's list of claims.
pub const LEAN_PAYLOAD_BYTES: usize = 40;

/// Where a frame's payload starts in its `data`: after the scheme's byte.
pub const PAYLOAD_AT: usize = 1;

/// The bytes of a frame of PCS claims: the scheme's byte and the one payload.
pub const FRAME_BYTES: usize = PAYLOAD_AT + LEAN_PAYLOAD_BYTES;

/// The bytes of a leanPCS claim on `n` variables: `90 + 24 n`.
pub const fn lean_claim_len(n: usize) -> usize {
    2 + LEAN_ROOT_BYTES + ELEMENT_BYTES * (n + 2)
}

/// A list of claims split into its claims by their lengths (`90 + 24 n`, `n` each claim's second byte), or `None` if
/// it is not such a list (a claim cut short, `n` past [`MAX_PCS_VARIABLES`]).
pub fn split_claims(list: &[u8]) -> Option<Vec<&[u8]>> {
    let mut claims = Vec::new();
    let mut rest = list;
    while !rest.is_empty() {
        let n = *rest.get(1)? as usize;
        if n > MAX_PCS_VARIABLES {
            return None;
        }
        let (claim, tail) = rest.split_at_checked(lean_claim_len(n))?;
        claims.push(claim);
        rest = tail;
    }
    Some(claims)
}
