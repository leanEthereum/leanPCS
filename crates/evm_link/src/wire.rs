// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The EIP draft's PCS claim on the wire (`eip-draft_leanPCS.md`, `docs/PCS_CLAIM.md`), leanPCS's (leanVM
//! `10a632c8`): `version || n || root (40) || ood || point || value`, `90 + 24 n` bytes, an element of `E` in 24 bytes;
//! a claim's hash and a statement's (`h40`, [`claim_hash`], [`pcs_statement`]), which a PIOP contract of a leanPCS
//! proof frame returns ([`crate::Item::Statement`], [`crate::frame`]). `crates/pcs_claim` encodes, decodes and opens
//! claims.
//!
//! The payload constants and [`split_claims`] are those of a frame of PCS claims (`docs/night/listhash.md`,
//! [`crate::declared_lean_claims`]): `PCS_SCHEME` then `K320(claim_1 || … || claim_k)`, the claims' encodings
//! concatenated (self-delimiting: a claim's length is `90 + 24 n`, `n` its second byte).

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

/// The tag of a claim's hash, [`claim_hash`] (the EIP draft's `h40("leanPCS-claim", c)`).
pub const CLAIM_TAG: &[u8] = b"leanPCS-claim";

/// The tag of a statement, [`pcs_statement`] (the EIP draft's `h40("leanPCS-statement", hashes)`).
pub const STATEMENT_TAG: &[u8] = b"leanPCS-statement";

/// The bytes of [`h40`]: a claim's hash, a statement.
pub const H40_BYTES: usize = 40;

/// The EIP draft's `MAX_PCS_CLAIMS_PER_STATEMENT`: one leanVM proof verifies every opening of a statement, so a
/// statement must fit one proof. `16` is provisional (leanVM has not measured it); change it here only.
pub const MAX_PCS_CLAIMS_PER_STATEMENT: usize = 16;

/// The EIP draft's `h40(tag, x) = keccak256(tag || x || 0x00) || keccak256(tag || x || 0x01)[:8]`.
pub fn h40(tag: &[u8], x: &[u8]) -> [u8; H40_BYTES] {
    let mut tagged = [tag, x, &[0]].concat();
    let h0 = primitives::hash::hash(&tagged);
    *tagged.last_mut().expect("the suffix") = 1;
    let h1 = primitives::hash::hash(&tagged);
    let mut out = [0; H40_BYTES];
    out[..32].copy_from_slice(&h0);
    out[32..].copy_from_slice(&h1[..8]);
    out
}

/// `h40("leanPCS-claim", claim)`: a claim's hash, of its complete encoding.
pub fn claim_hash(claim: &[u8]) -> [u8; H40_BYTES] {
    h40(CLAIM_TAG, claim)
}

/// The statement of a list of claims' hashes, in order: `h40("leanPCS-statement", hash_1 || … || hash_k)`.
/// Panics unless `1 <= k <= MAX_PCS_CLAIMS_PER_STATEMENT`.
pub fn statement_of_hashes(hashes: &[[u8; H40_BYTES]]) -> [u8; H40_BYTES] {
    assert!(
        (1..=MAX_PCS_CLAIMS_PER_STATEMENT).contains(&hashes.len()),
        "a statement of 1 to {MAX_PCS_CLAIMS_PER_STATEMENT} claims, not {}",
        hashes.len()
    );
    h40(STATEMENT_TAG, hashes.as_flattened())
}

/// The EIP draft's `pcs_statement(claims)`: [`statement_of_hashes`] of each claim's [`claim_hash`], in order,
/// duplicates kept. Panics unless `1 <= k <= MAX_PCS_CLAIMS_PER_STATEMENT`.
pub fn pcs_statement<C: AsRef<[u8]>>(claims: &[C]) -> [u8; H40_BYTES] {
    let hashes: Vec<[u8; H40_BYTES]> = claims.iter().map(|c| claim_hash(c.as_ref())).collect();
    statement_of_hashes(&hashes)
}

/// Whether `claim` is a well-formed PCS claim of the EIP draft: version [`VERSION`], `1 <= n <=`
/// [`MAX_PCS_VARIABLES`], `90 + 24 n` bytes (leanPCS's verifier also asks `n` in its tables, `16..=32`).
pub fn well_formed(claim: &[u8]) -> bool {
    match claim {
        [VERSION, n, ..] => {
            let n = *n as usize;
            (1..=MAX_PCS_VARIABLES).contains(&n) && claim.len() == lean_claim_len(n)
        }
        _ => false,
    }
}
