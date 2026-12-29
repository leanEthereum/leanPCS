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
    assert_eq!(hex(&claim_hash(&c0)), "5eb39581ed6702bfe0351b3a7b7ffa019b8ac2850af80928bdb61ed3857875914fc0b6a7120ecc13");
    assert_eq!(hex(&claim_hash(&c1)), "5fbcf7e1f601d6677db864eb513a1e1fab67fd6565ce603514b6ed97e458b269132473a2c3794962");
    // h40 is SHAKE256-320 of `tag32 || x`.
    let tagged = [&b"leanPCS-claim"[..], &[0; 19], &c0].concat();
    assert_eq!(claim_hash(&c0), shake256_320(&tagged).0);
    let statement = pcs_statement(&[&c0, &c1]);
    // The statement is SHAKE256-320 of `tag32 || hashes || k`, the count `k` one byte.
    let tagged = [&b"leanPCS-statement"[..], &[0; 15], &claim_hash(&c0), &claim_hash(&c1), &[2]].concat();
    assert_eq!(statement, shake256_320(&tagged).0);
    assert_eq!(hex(&statement), "e7c231278fbd573505a1dc6b740905dbe19601d092e561ea6349100f87a3c129a452ac976c344f52");
    assert_eq!(
        hex(&pcs_statement(&[&c1, &c0])),
        "c56c57aefc96f6c4a9c4a135a3ded5a05957402a628d9e0b05c606a7c6fa610d7a75566af3cfe131"
    );
    // The five K words, in circuit input order: 8-byte little-endian words, as the aggregation guest reads them
    // (`aggregation::statement::lean_pcs_cells`, `cells::low_limb`).
    let words: Vec<u64> = statement.chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
    assert_eq!(
        words,
        [0x3557bd8f2731c2e7, 0xdb0509746bdca105, 0xea61e592d00196e1, 0x29c1a3870f104963, 0x524f346c97ac52a4]
    );

    // n = 7, 24 and 32.
    for (n, zeros, expected) in [
        (7u8, 256, "7ca0f26bd7ccf703f167cffd56360deb89c7810bd81691514e2a7154f946e395b0d567ca0af56cbb"),
        (24, 664, "f5dc098d1f63f3ec811c2fec5269c12d62f68a895bab0a66ca1023e33f31a1c03b452f86e515abbf"),
        (32, 856, "66aaeb2da7f6a42a76641de0d552bab7572eb602cb84dbb4d6808bbe1f5675d4c0fa5de1465e8b16"),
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
