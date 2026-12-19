// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Every test vector of the EIP draft's "Test Cases" (`eip-draft_leanPCS.md`): the Merkle tree's hash of two one-byte
//! leaves, the out-of-domain point, the claims' hashes, `pcs_statement` in both orders and its five `K` words, and the
//! claims at `n = 7, 24, 32`, whose tagged bytes end on or past a Keccak block. Our claim encoding is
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
    assert_eq!(hex(&claim_hash(&c0)), "8f44d4019a816e7e219c089880061ed01fb186144eeab114952b5891c30cf58e54f9e1fbca097231");
    assert_eq!(hex(&claim_hash(&c1)), "b2fce7d24393ae7741e70f7e4b08340413e66da9d0e7d795eb963f2f0f31ea990d3eb61b544f35a1");
    let statement = pcs_statement(&[&c0, &c1]);
    assert_eq!(hex(&statement), "266689b5769c3d2020d067078c8819d71c7d371a49d60f915591b7aed9287b55d4860076a0af8aaf");
    assert_eq!(
        hex(&pcs_statement(&[&c1, &c0])),
        "adb6509bc38f9dfd44d4f37beb6bef57b0c4ded02b502ccc89caa6bd10b205fe824f8df8180ccf73"
    );
    // The five K words, in circuit input order: 8-byte big-endian words.
    let words: Vec<u64> = statement.chunks(8).map(|w| u64::from_be_bytes(w.try_into().unwrap())).collect();
    assert_eq!(
        words,
        [0x266689b5769c3d20, 0x20d067078c8819d7, 0x1c7d371a49d60f91, 0x5591b7aed9287b55, 0xd4860076a0af8aaf]
    );

    // n = 7 and n = 24: the tagged claim fills a 136-byte block exactly (13 + 90 + 24 n + 1 = 0 mod 136).
    for (n, zeros, expected) in [
        (7u8, 256, "25d0044e497bc183674a5b1944f106e261ce3b169747e5e384031525b0a629f18cd286027519554d"),
        (24, 664, "25043852648d2c6f1caf44f411b50e789681d003ef387cc371441ee68a55840b58e4a0cc4551645b"),
        (32, 856, "f9ae590cacec28cee71aae8025e2ebe159581196c88c93f640725d07a8751c4fc7558fcca29de063"),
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
