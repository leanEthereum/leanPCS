// Part of this repository. The hashes are the EIP draft's (`eip-draft_leanPCS.md`, "leanPCS claims"). MIT OR
// Apache-2.0; see AGENTS.md.
//! The EIP draft's proof-frame statement, as π2 needs it (π2v10, `docs/night/eipfaithful.md`):
//!
//! ```python
//! def h40(tag, x):
//!     tagged = tag + x
//!     return keccak256(tagged + b"\x00") + keccak256(tagged + b"\x01")[:8]
//!
//! def pcs_statement(claims):
//!     hashes = b"".join(h40(b"leanPCS-claim", c) for c in claims)
//!     return h40(b"leanPCS-statement", hashes)
//! ```
//!
//! A claim is its leanPCS encoding (`pcs_claim::lean_pcs::PcsClaim::encode`, `version ‖ n ‖ root ‖ ood ‖ point ‖
//! value`, `90 + 24 n` bytes). π2's circuit computes [`claim_hash`] of π1's claims; π2's verifier returns
//! [`statement_of_hashes`] of those three hashes, then π2's own three claims hashed.

/// The bytes of a claim hash and of a statement.
pub const HASH_BYTES: usize = 40;

/// The tag of a claim's hash.
pub const CLAIM_TAG: &[u8] = b"leanPCS-claim";

/// The tag of a statement.
pub const STATEMENT_TAG: &[u8] = b"leanPCS-statement";

/// `h40(tag, x) = keccak256(tag ‖ x ‖ 0x00) ‖ keccak256(tag ‖ x ‖ 0x01)[0..8]`.
pub fn h40(tag: &[u8], x: &[u8]) -> [u8; HASH_BYTES] {
    let mut buf = [tag, x, &[0]].concat();
    let h0 = primitives::hash::hash(&buf);
    *buf.last_mut().expect("the suffix") = 1;
    let h1 = primitives::hash::hash(&buf);
    let mut out = [0u8; HASH_BYTES];
    out[..32].copy_from_slice(&h0);
    out[32..].copy_from_slice(&h1[..8]);
    out
}

/// A claim's hash, `h40("leanPCS-claim", claim)`.
pub fn claim_hash(claim: &[u8]) -> [u8; HASH_BYTES] {
    h40(CLAIM_TAG, claim)
}

/// The statement of claims given by their hashes, in order: `h40("leanPCS-statement", hash_1 ‖ … ‖ hash_k)`.
pub fn statement_of_hashes(hashes: &[[u8; HASH_BYTES]]) -> [u8; HASH_BYTES] {
    h40(STATEMENT_TAG, &hashes.concat())
}

/// `pcs_statement(claims)`, the claims' encodings in order.
pub fn pcs_statement(claims: &[Vec<u8>]) -> [u8; HASH_BYTES] {
    statement_of_hashes(&claims.iter().map(|c| claim_hash(c)).collect::<Vec<_>>())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    /// The EIP draft's test vectors ("Test Cases"): `c_i = 0x0101 ‖ root ‖ bytes(24) ‖ i (24 bytes, big-endian) ‖
    /// bytes(24)`, and the all-zero claims at `n = 7, 24, 32`.
    #[test]
    fn eip_draft_vectors() {
        let root: Vec<u8> = (0..40)
            .map(|i| u8::from_str_radix(&"cfb91657fdb6811fc595cea5c2faf48aa6afa670677db0e7b54387a138d65625a90be13cba746d91"[2 * i..2 * i + 2], 16).unwrap())
            .collect();
        let c = |i: u8| {
            let mut point = [0u8; 24];
            point[23] = i;
            [&[1u8, 1][..], &root, &[0; 24], &point, &[0; 24]].concat()
        };
        let (c0, c1) = (c(0), c(1));
        assert_eq!(
            hex(&claim_hash(&c0)),
            "8f44d4019a816e7e219c089880061ed01fb186144eeab114952b5891c30cf58e54f9e1fbca097231"
        );
        assert_eq!(
            hex(&claim_hash(&c1)),
            "b2fce7d24393ae7741e70f7e4b08340413e66da9d0e7d795eb963f2f0f31ea990d3eb61b544f35a1"
        );
        assert_eq!(
            hex(&pcs_statement(&[c0.clone(), c1.clone()])),
            "266689b5769c3d2020d067078c8819d71c7d371a49d60f915591b7aed9287b55d4860076a0af8aaf"
        );
        assert_eq!(
            hex(&pcs_statement(&[c1, c0])),
            "adb6509bc38f9dfd44d4f37beb6bef57b0c4ded02b502ccc89caa6bd10b205fe824f8df8180ccf73"
        );
        for (n, zeros, want) in [
            (7u8, 256, "25d0044e497bc183674a5b1944f106e261ce3b169747e5e384031525b0a629f18cd286027519554d"),
            (24, 664, "25043852648d2c6f1caf44f411b50e789681d003ef387cc371441ee68a55840b58e4a0cc4551645b"),
            (32, 856, "f9ae590cacec28cee71aae8025e2ebe159581196c88c93f640725d07a8751c4fc7558fcca29de063"),
        ] {
            let c = [vec![1, n], vec![0; zeros]].concat();
            assert_eq!(hex(&claim_hash(&c)), want, "n = {n}");
        }
    }
}
