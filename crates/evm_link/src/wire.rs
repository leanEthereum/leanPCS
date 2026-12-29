// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The EIP draft's PCS claim on the wire (`eip-draft_leanPCS.md`, `docs/pcs.md`), leanPCS's (leanVM
//! `10a632c8`, its level 0 in the unique-decoding regime): `version || n || root (40) || point || value`, `66 + 24 n`
//! bytes, an element of `E` in 24 bytes;
//! a claim's hash and a statement's (`h40`, [`claim_hash`], [`pcs_statement`]), which a PIOP contract of a leanPCS
//! proof frame returns ([`crate::Item::Statement`], [`crate::frame`]). `crates/pcs_claim` encodes, decodes and opens
//! claims.

/// The PCS version a claim's first byte names: leanPCS's `1` (`lean_pcs_verifier::VERSION`).
pub const VERSION: u8 = 1;

/// The EIP's bound on a claim's variables `n` (`MAX_PCS_VARIABLES`): a claim with more is not well-formed.
pub const MAX_PCS_VARIABLES: usize = 32;

/// The bytes of an element of `E`: the low 24 bytes of the word `FIELD_MUL` takes, big-endian.
pub const ELEMENT_BYTES: usize = 24;

/// A claim's root: 40 bytes (SHAKE256-320, `crates/pcs_claim`'s `lean_pcs`).
pub const LEAN_ROOT_BYTES: usize = 40;

/// The bytes of a leanPCS claim on `n` variables: `66 + 24 n`.
pub const fn lean_claim_len(n: usize) -> usize {
    2 + LEAN_ROOT_BYTES + ELEMENT_BYTES * (n + 1)
}

/// The tag of a claim's hash, [`claim_hash`] (the EIP draft's `h40("leanPCS-claim", c)`).
pub const CLAIM_TAG: &[u8] = b"leanPCS-claim";

/// The tag of a statement, [`pcs_statement`] (the EIP draft's `h40("leanPCS-statement", hashes || k)`).
pub const STATEMENT_TAG: &[u8] = b"leanPCS-statement";

/// The bytes of [`h40`]: a claim's hash, a statement.
pub const H40_BYTES: usize = 40;

/// The bytes of [`h40`]'s tag as hashed: the tag's bytes, then zeros (one word, so that `x` starts on a word in the
/// EVM's memory and in leanVM's Keccak-f).
pub const TAG_BYTES: usize = 32;

/// A tag of at most 32 bytes, then zeros to 32 bytes: `tag32` in [`h40`].
pub const fn tag32(tag: &[u8]) -> [u8; TAG_BYTES] {
    assert!(tag.len() <= TAG_BYTES, "a tag of at most 32 bytes");
    let mut out = [0; TAG_BYTES];
    let mut i = 0;
    while i < tag.len() {
        out[i] = tag[i];
        i += 1;
    }
    out
}

/// The EIP draft's `MAX_PCS_CLAIMS_PER_STATEMENT`: one leanVM proof verifies every opening of a statement, so a
/// statement must fit one proof: leanVM's aggregation verifies at most 64 raw openings a node (`RAW_PCS_WEIGHT`
/// 12,500 of its 800,000 budget, leanVM `80f9566a`).
pub const MAX_PCS_CLAIMS_PER_STATEMENT: usize = 64;

/// The EIP draft's `h40(tag, x) = SHAKE256(tag32 || x)`, its first 40 bytes, `tag32` the tag's bytes then zeros to 32
/// bytes ([`tag32`]): leanPCS's SHAKE256-320 (`lean_pcs_verifier::h40`).
pub fn h40(tag: &[u8], x: &[u8]) -> [u8; H40_BYTES] {
    let mut out = [0; H40_BYTES];
    primitives::hash::shake256(&[&tag32(tag), x], &mut out);
    out
}

/// `h40("leanPCS-claim", claim)`: a claim's hash, of its complete encoding.
pub fn claim_hash(claim: &[u8]) -> [u8; H40_BYTES] {
    h40(CLAIM_TAG, claim)
}

/// The statement of a list of claims' hashes, in order: `h40("leanPCS-statement", hash_1 || … || hash_k || k)`, the
/// count `k` one byte, so that the input (`33 + 40 k` bytes) is odd: never a leanPCS leaf (whole 8-byte words) nor a
/// parent (80 bytes), never a whole number of blocks. Panics unless `1 <= k <= MAX_PCS_CLAIMS_PER_STATEMENT`.
pub fn statement_of_hashes(hashes: &[[u8; H40_BYTES]]) -> [u8; H40_BYTES] {
    assert!(
        (1..=MAX_PCS_CLAIMS_PER_STATEMENT).contains(&hashes.len()),
        "a statement of 1 to {MAX_PCS_CLAIMS_PER_STATEMENT} claims, not {}",
        hashes.len()
    );
    h40(STATEMENT_TAG, &[hashes.as_flattened(), &[hashes.len() as u8]].concat())
}

/// The EIP draft's `pcs_statement(claims)`: [`statement_of_hashes`] of each claim's [`claim_hash`], in order,
/// duplicates kept. Panics unless `1 <= k <= MAX_PCS_CLAIMS_PER_STATEMENT`.
pub fn pcs_statement<C: AsRef<[u8]>>(claims: &[C]) -> [u8; H40_BYTES] {
    let hashes: Vec<[u8; H40_BYTES]> = claims.iter().map(|c| claim_hash(c.as_ref())).collect();
    statement_of_hashes(&hashes)
}

/// Whether `claim` is a well-formed PCS claim of the EIP draft: version [`VERSION`], `1 <= n <=`
/// [`MAX_PCS_VARIABLES`], `66 + 24 n` bytes (leanPCS's verifier also asks `n` in its tables, `16..=32`).
pub fn well_formed(claim: &[u8]) -> bool {
    match claim {
        [VERSION, n, ..] => {
            let n = *n as usize;
            (1..=MAX_PCS_VARIABLES).contains(&n) && claim.len() == lean_claim_len(n)
        }
        _ => false,
    }
}
