// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! leanPCS by this crate's prover against leanVM `acec1409`'s: `lean_pcs_verifier` accepts every opening and rejects
//! changed ones, and `lean_pcs_prover` (deterministic given the words and the point: its grinds take the least nonce)
//! makes the same commitments and the same bytes.

use super::*;
use primitives::test_rng::Rng;

fn words(n: usize, lanes: usize, seed: u64) -> Vec<F64> {
    let mut rng = Rng::new(seed);
    let lane = 1usize << (n - LANE_FOLD);
    let mut w: Vec<F64> = (0..lanes * lane).map(|_| F64(rng.next_u64())).collect();
    // A zero lane among the others, which the commitment does not encode.
    if lanes > 3 {
        w[2 * lane..3 * lane].fill(F64::ZERO);
    }
    w
}

fn point(n: usize, seed: u64) -> Vec<F192> {
    let mut rng = Rng::new(seed);
    rng.ext_vec(n)
}

/// The words of a whole stack: `words` then zeros.
fn whole(words: &[F64], n: usize) -> Vec<F64> {
    let mut w = words.to_vec();
    w.resize(1 << n, F64::ZERO);
    w
}

/// leanPCS's own prover on the same words and point: its claim and its proof.
fn reference_proof(words: &[F64], n: usize, point: &[F192]) -> (lean_pcs_verifier::PcsClaim, Vec<u8>) {
    let stable: Vec<stable_primitives::field::F64> = whole(words, n)
        .iter()
        .map(|w| stable_primitives::field::F64(w.0))
        .collect();
    let committed = lean_pcs_prover::commit(stable);
    let point: Vec<E> = point.iter().map(|&x| to_e(x)).collect();
    lean_pcs_prover::open(committed, &point)
}

/// Commitments to whole and partial stacks (a zero lane inside), opened at a point, by `open`, `open_owned`, a batch
/// and with the codeword kept or not: the claims and the bytes are leanPCS's own prover's, and its verifier accepts.
#[test]
fn openings_are_lean_pcs_byte_for_byte() {
    for (n, lanes) in [(16usize, 64usize), (16, 5), (17, 64), (18, 37), (20, 64)] {
        let w = words(n, lanes, 7 + n as u64);
        let p = point(n, 11 + lanes as u64);
        let (reference_claim, reference) = reference_proof(&w, n, &p);
        for keep in [false, true] {
            let commitment = commit_words(&w, n, keep);
            let claim = commitment.claim(p.clone(), crate::evaluate_lanes(&w, &p));
            assert_eq!(claim.reference(), reference_claim, "n {n}, lanes {lanes}: the claim");
            let proof = open(&w, &commitment, &claim, Codeword::Keep);
            assert_eq!(proof, reference, "n {n}, lanes {lanes}, keep {keep}: the bytes");
            assert!(verify(&claim.encode(), &proof));
            assert_eq!(verify_claim(&claim, &proof), Ok(()));
            assert_eq!(open_owned(&w, commitment, &claim), reference, "owned");
        }
        let committed = commit(whole(&w, n), true);
        let claim = committed.claim_at(p.clone());
        assert_eq!(claim.reference(), reference_claim);
        let other = committed.claim_at(point(n, 99));
        let batch = open_batch(
            committed.words(),
            &committed,
            &[claim.clone(), other.clone()],
            Codeword::Free,
        );
        assert_eq!(batch[0], reference, "the batch's first");
        assert!(verify(&other.encode(), &batch[1]), "the batch's second");
        assert_eq!(committed.open_once(&claim), reference);
    }
}

/// A changed byte anywhere, a short or long proof, another value or point or root, are rejected.
#[test]
fn changed_openings_are_rejected() {
    let n = 17;
    let w = words(n, 64, 3);
    let commitment = commit_words(&w, n, true);
    let p = point(n, 5);
    let claim = commitment.claim(p.clone(), crate::evaluate_lanes(&w, &p));
    let proof = open(&w, &commitment, &claim, Codeword::Keep);
    assert!(verify(&claim.encode(), &proof));
    // The first level's rows, read off the proof, are the codeword's.
    let (queries, rows) = first_level_rows(&claim, &proof).expect("rows");
    assert_eq!(rows, pcs::whir::encoded_rows(&w, n, LANE_FOLD, LOG_INV_RATE, &queries));
    let step = (proof.len() / 97).max(1);
    for at in (0..proof.len()).step_by(step).chain([proof.len() - 1]) {
        let mut bad = proof.clone();
        bad[at] ^= 1 << (at % 8);
        assert!(!verify(&claim.encode(), &bad), "byte {at}");
    }
    assert!(!verify(&claim.encode(), &proof[..proof.len() - 1]));
    assert!(!verify(&claim.encode(), &[&proof[..], &[0]].concat()));
    let mut other = claim.clone();
    other.value += F192::ONE;
    assert!(!verify(&other.encode(), &proof), "another value");
    let mut other = claim.clone();
    other.point[3] += F192::ONE;
    assert!(!verify(&other.encode(), &proof), "another point");
    let mut other = claim.clone();
    other.ood += F192::ONE;
    assert!(!verify(&other.encode(), &proof), "another out-of-domain answer");
    let mut other = claim.clone();
    other.root[39] ^= 1;
    assert!(!verify(&other.encode(), &proof), "another root");
    // A false claim, proven by the honest prover's steps, is rejected.
    let false_claim = commitment.claim(p, claim.value + F192::ONE);
    let proof = open(&w, &commitment, &false_claim, Codeword::Keep);
    assert!(!verify(&false_claim.encode(), &proof));
}

/// The claim's bytes round-trip, its length is `90 + 24 n`, its out-of-domain point and its payload are as specified.
#[test]
fn claims_and_payloads() {
    let n = 16;
    let w = words(n, 64, 1);
    let commitment = commit_words(&w, n, false);
    let claim = commitment.claim(point(n, 2), F192::new(1, 2, 3));
    let bytes = claim.encode();
    assert_eq!(bytes.len(), claim_len(n));
    assert_eq!(bytes.len(), 90 + 24 * n);
    assert_eq!(&bytes[..2], &[VERSION, n as u8]);
    assert_eq!(&bytes[2..42], &claim.root);
    assert_eq!(bytes[42..66], crate::element_bytes(claim.ood));
    assert_eq!(PcsClaim::decode(&bytes), Some(claim.clone()));
    assert_eq!(PcsClaim::of_words(&claim.words(3)), claim);
    assert_eq!(PcsClaim::decode(&bytes[1..]), None);
    let mut other = bytes.clone();
    other[0] = 2;
    assert_eq!(PcsClaim::decode(&other), None);
    let k = |m: &[u8], b: u8| primitives::hash::hash(&[m, &[b]].concat());
    assert_eq!(claim.payload()[..32], k(&bytes, 0));
    assert_eq!(claim.payload()[32..], k(&bytes, 1)[..8]);
    // The out-of-domain point of leanPCS's pinned root (`lean_pcs_verifier`'s `hash.rs`).
    let leaf = |b: u8| primitives::hash::shake256_320(&[b]);
    let root = primitives::hash::shake256_320(&[leaf(0), leaf(1)].concat());
    assert_eq!(
        crate::element_bytes(ood_point(1, &root)[0]),
        [
            0xa0, 0x46, 0x69, 0x45, 0xfb, 0xc0, 0x6c, 0xdd, 0x46, 0x46, 0x4a, 0x53, 0x9c, 0xe2, 0xcc, 0x13, 0x89, 0x90,
            0x00, 0xba, 0x76, 0x24, 0x78, 0x7e
        ]
    );
    assert_eq!(first_level_queries(24), 287);
    assert_eq!(first_level_queries(26), 288);
    assert_eq!(first_level_queries(28), 289);
}

/// leanPCS at the membership proof's three sizes, `2^24`, `2^26` and `2^28` random words: accepted, and equal to
/// leanPCS's own prover's bytes. Long: `--ignored`.
#[test]
#[ignore]
fn full_size_openings_are_lean_pcs() {
    for n in [24usize, 26, 28] {
        let w = words(n, 64, n as u64);
        let p = point(n, 3);
        let committed = commit(w.clone(), false);
        let claim = committed.claim_at(p.clone());
        let proof = committed.open_once(&claim);
        assert_eq!(verify_claim(&claim, &proof), Ok(()), "n {n}");
        let (reference_claim, reference) = reference_proof(&w, n, &p);
        assert_eq!(claim.reference(), reference_claim, "n {n}");
        assert_eq!(proof, reference, "n {n}");
    }
}
