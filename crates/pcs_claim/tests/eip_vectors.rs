// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Every test vector of the EIP draft's "Test Cases" (`eip-draft_leanPCS.md`): the Merkle tree's hash of two one-byte
//! leaves, the out-of-domain point, the claims' hashes, `pcs_statement` in both orders and its five `K` words, and the
//! claims at `n = 7, 24, 32`. Our claim encoding is
//! `lean_pcs_verifier`'s, which is the draft's (big-endian `c || b || a` elements).

use evm_link::wire::{claim_hash, pcs_statement};
use lean_pcs_verifier::{Digest, shake256_320};
use pcs_claim::element_bytes;
use pcs_claim::lean_pcs::ood_point;
use primitives::field::F192;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn the_drafts_test_cases() {
    let left = shake256_320(&[0x00]);
    let right = shake256_320(&[0x01]);
    let root = shake256_320(&[left.0, right.0].concat());
    assert_eq!(hex(&left.0), "b8d01df855f7075882c636f6ddeacf41e5de0bbf30042ef0a86e36f4b8600d546c516501a6a3c821");
    assert_eq!(hex(&right.0), "94da6280b240ea6a2ab2cfdf0fb301fd77153d5b748baf796190856803d977ba5cc356e16eea587f");
    assert_eq!(hex(&root.0), "cfb91657fdb6811fc595cea5c2faf48aa6afa670677db0e7b54387a138d65625a90be13cba746d91");

    // z_0 at version 1, n = 1: the last 24 bytes of `keccak256("leanPCS-ood" || 1 || 1 || root || 0)`.
    let z = ood_point(1, &root.0);
    assert_eq!(hex(&element_bytes(z[0])), "a0466945fbc06cdd46464a539ce2cc13899000ba7624787e");
    let direct = primitives::hash::hash(&[&b"leanPCS-ood"[..], &[1, 1], &root.0, &[0]].concat());
    assert_eq!(element_bytes(z[0])[..], direct[8..]);
    assert_eq!(lean_pcs_verifier::ood_point(1, &Digest(root.0))[0], z[0].into());

    // c_i = 0x0101 || root || bytes(24) || i (24 bytes, big-endian) || bytes(24).
    let c = |i: u8| {
        let mut point = [0u8; 24];
        point[23] = i;
        [&[1, 1][..], &root.0, &[0; 24], &point, &[0; 24]].concat()
    };
    let (c0, c1) = (c(0), c(1));
    assert_eq!(c0.len(), 90 + 24);
    assert!(evm_link::wire::well_formed(&c0));
    assert_eq!(hex(&claim_hash(&c0)), "e492ca525574599df56ba2ddab42882716d52b8b2b78f252811a161be3214effebf6f003d733d13a");
    assert_eq!(hex(&claim_hash(&c1)), "17c42bbb9ef3c50d2fe850a2a1c5e0b0139c00362adff0e7e1fe2534706725ff3a2509ca80f2a645");
    let statement = pcs_statement(&[&c0, &c1]);
    assert_eq!(hex(&statement), "49fe0bede534054fd55b8e441715107e6fe215c2cd3a406e14a2d3cb8d32a1e8ca1bce959d40f626");
    assert_eq!(
        hex(&pcs_statement(&[&c1, &c0])),
        "f7ae4cbd9da1b9f93ba9b48e3d6738880b1d5f4addf78b290b1367a4934d89b9b19114b20c92ecfa"
    );
    // The five K words, in circuit input order: 8-byte big-endian words.
    let words: Vec<u64> = statement.chunks(8).map(|w| u64::from_be_bytes(w.try_into().unwrap())).collect();
    assert_eq!(
        words,
        [0x49fe0bede534054f, 0xd55b8e441715107e, 0x6fe215c2cd3a406e, 0x14a2d3cb8d32a1e8, 0xca1bce959d40f626]
    );

    // n = 7, 24 and 32 (no claim fills a 136-byte block exactly: 32 + 90 + 24 n + 1 is odd).
    for (n, zeros, expected) in [
        (7u8, 256, "fe4117485213d8154f80f78e11ed35da59b99ec230cc7c66820eebf084201282d2b63a9ec8974bea"),
        (24, 664, "1ffda4e41aed05b5e22559919af35e7ea396ef013a0ed2138f060ce758f5ba47dd1649a9daf61202"),
        (32, 856, "4992e6b78a21fe6db7a75187a46c2ba26832b767a921af6dab5faa0fa49d87f409316bc7cb52970e"),
    ] {
        let claim = [&[1, n][..], &vec![0; zeros]].concat();
        assert_eq!(claim.len(), 90 + 24 * n as usize);
        assert_eq!(hex(&claim_hash(&claim)), expected, "n = {n}");
    }
}

/// The element encoding is the draft's: `a + bX + cX^2` is the word `a | b << 64 | c << 128`, its low 24 bytes
/// big-endian, `c || b || a`.
#[test]
fn elements_are_big_endian_c_b_a() {
    let x = F192::new(0x0102030405060708, 0x1112131415161718, 0x2122232425262728);
    let bytes = element_bytes(x);
    assert_eq!(&bytes[..8], &0x2122232425262728u64.to_be_bytes());
    assert_eq!(&bytes[8..16], &0x1112131415161718u64.to_be_bytes());
    assert_eq!(&bytes[16..], &0x0102030405060708u64.to_be_bytes());
    assert_eq!(bytes[..], evm_link::op::word([x.c0, x.c1, x.c2])[8..]);
}
