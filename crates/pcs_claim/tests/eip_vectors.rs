// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Every test vector of the EIP draft's "Test Cases" (`eip-draft_leanPCS.md`): the Merkle tree's hash of two one-byte
//! leaves, the claims' hashes, `pcs_statement` in both orders and its five `K` words, and the
//! claims at `n = 7, 24, 32`. Our claim encoding is
//! `lean_pcs_verifier`'s, which is the draft's (big-endian `c || b || a` elements).

use evm_link::wire::{claim_hash, pcs_statement};
use lean_pcs_verifier::shake256_320;
use pcs_claim::element_bytes;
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

    // c_i = 0x0101 || root || i (24 bytes, big-endian) || bytes(24).
    let c = |i: u8| {
        let mut point = [0u8; 24];
        point[23] = i;
        [&[1, 1][..], &root.0, &point, &[0; 24]].concat()
    };
    let (c0, c1) = (c(0), c(1));
    assert_eq!(c0.len(), 66 + 24);
    assert!(evm_link::wire::well_formed(&c0));
    assert_eq!(
        hex(&claim_hash(&c0)),
        "216e28a72fb4119c7f78f67d1dbfb9a99876cdd6d23eb0c23ed8823d1ad95aab3179d4f4bc221282"
    );
    assert_eq!(
        hex(&claim_hash(&c1)),
        "cdd49cacd9ac7d4d5c3cc55b7b597f313e79670489eeb71f043c2f60f11d71b01f110f4e5b15866d"
    );
    // h40 is SHAKE256-320 of `tag32 || x`.
    let tagged = [&b"leanPCS-claim"[..], &[0; 19], &c0].concat();
    assert_eq!(claim_hash(&c0), shake256_320(&tagged).0);
    let statement = pcs_statement(&[&c0, &c1]);
    // The statement is SHAKE256-320 of `tag32 || hashes || k`, the count `k` one byte.
    let tagged = [&b"leanPCS-statement"[..], &[0; 15], &claim_hash(&c0), &claim_hash(&c1), &[2]].concat();
    assert_eq!(statement, shake256_320(&tagged).0);
    assert_eq!(
        hex(&statement),
        "fbeb5dd013e4b4b471722c8991a01f47d446eee089206b2bc3217e5ad15cd5321885a84edcd6f45b"
    );
    assert_eq!(
        hex(&pcs_statement(&[&c1, &c0])),
        "784421a5fab121871622ba3a2b477f8bf63fddf923239fe952ec6488f3f27301450ee10f7c67c65c"
    );
    // The five K words, in circuit input order: 8-byte little-endian words, as the aggregation guest reads them
    // (`aggregation::statement::lean_pcs_cells`, `cells::low_limb`).
    let words: Vec<u64> = statement.chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
    assert_eq!(
        words,
        [
            0xb4b4e413d05debfb,
            0x471fa091892c7271,
            0x2b6b2089e0ee46d4,
            0x32d55cd15a7e21c3,
            0x5bf4d6dc4ea88518
        ]
    );

    // n = 7, 24 and 32.
    for (n, zeros, expected) in [
        (
            7u8,
            232,
            "e010b498406741f08848556a0ad92911efa9b045cbcb9c4d1aa53e86607e9e39c87de616f127206a",
        ),
        (
            24,
            640,
            "4e0630e5aae8b71b748eaf8b557917dc953cee838abb9d75007f57a9eefc6a059c043fe2979d6a7e",
        ),
        (
            32,
            832,
            "3aefa646ecc35969276cf80e93659fdfe8000b2a048956f1fc6514d74e1cd7d7efec294be0081e0f",
        ),
    ] {
        let claim = [&[1, n][..], &vec![0; zeros]].concat();
        assert_eq!(claim.len(), 66 + 24 * n as usize);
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
