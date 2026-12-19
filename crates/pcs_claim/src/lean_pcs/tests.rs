// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! leanPCS by this crate's prover against leanVM `10e6fd15`'s: `lean_pcs_verifier` accepts every opening and rejects
//! changed ones, and `lean_pcs_prover` (deterministic given the words and the point: its grinds take the least nonce)
//! makes the same commitments and the same bytes.

use super::*;
use rand::{Rng as _, RngCore as _, SeedableRng as _, rngs::StdRng};

fn words(n: usize, lanes: usize, seed: u64) -> Vec<F64> {
    let mut rng = StdRng::seed_from_u64(seed);
    let lane = 1usize << (n - LANE_FOLD);
    let mut w: Vec<F64> = (0..lanes * lane).map(|_| F64(rng.next_u64())).collect();
    // A zero lane among the others, which the commitment does not encode.
    if lanes > 3 {
        w[2 * lane..3 * lane].fill(F64::ZERO);
    }
    w
}

fn point(n: usize, seed: u64) -> Vec<F192> {
    let mut rng = StdRng::seed_from_u64(seed);
    (0..n).map(|_| rng.random()).collect::<Vec<F192>>()
}

/// The words of a whole stack: `words` then zeros.
fn whole(words: &[F64], n: usize) -> Vec<F64> {
    let mut w = words.to_vec();
    w.resize(1 << n, F64::ZERO);
    w
}

/// leanPCS's own prover on the same words and point: its claim and its proof.
fn reference_proof(words: &[F64], n: usize, point: &[F192]) -> (lean_pcs_verifier::PcsClaim, Vec<u8>) {
    let committed = lean_pcs_prover::commit(whole(words, n));
    let point: Vec<E> = point.iter().map(|&x| E::from(x)).collect();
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
    assert_eq!(rows, whir::whir::encoded_rows(&w, n, LANE_FOLD, LOG_INV_RATE, &queries));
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
    use whir::transcript::TreeHash;
    let leaf = |b: u8| whir::merkle::Shake320::hash(&[b]);
    let root = whir::merkle::Shake320::hash(&[leaf(0), leaf(1)].concat());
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

/// `f(x)` written out: `Σ_i f_i Π_j (x_j if bit j of i, else 1 - x_j)`.
fn naive(words: &[F64], point: &[F192]) -> F192 {
    words.iter().enumerate().fold(F192::ZERO, |acc, (i, &w)| {
        let weight = point.iter().enumerate().fold(F192::ONE, |e, (j, &x)| {
            e * if (i >> j) & 1 == 1 { x } else { F192::ONE + x } // 1 - x = 1 + x in characteristic 2
        });
        acc + weight * F192::from(w)
    })
}

#[test]
fn the_variable_order_is_bit_j_for_x_j() {
    let f = words(10, 64, 3);
    let p = point(10, 2);
    assert_eq!(evaluate(&f, &p), naive(&f, &p));
    assert_eq!(crate::evaluate(&f, &p), naive(&f, &p));
    // At a vertex of the cube, f is the word there: bit j of the index is coordinate j.
    let i = 0b10_0110_1001usize;
    let vertex: Vec<F192> = (0..10)
        .map(|j| if (i >> j) & 1 == 1 { F192::ONE } else { F192::ZERO })
        .collect();
    assert_eq!(crate::evaluate(&f, &vertex), F192::from(f[i]));
}

#[test]
fn elements_are_the_low_24_bytes_of_the_evm_word() {
    let x = F192::new(0x0102030405060708, 0x1112131415161718, 0x2122232425262728);
    let bytes = crate::element_bytes(x);
    let want: Vec<u8> = [0x21u8, 0x11, 0x01]
        .iter()
        .flat_map(|&b| (0..8).map(move |k| b + k))
        .collect();
    assert_eq!(bytes.to_vec(), want);
    // The EVM word `c0 | c1 << 64 | c2 << 128` (`evm_link::op::word`): its top 8 bytes zero, then these 24.
    let word = evm_link::op::word([x.c0, x.c1, x.c2]);
    assert_eq!(&word[..8], &[0; 8]);
    assert_eq!(&word[8..], &bytes);
    assert_eq!(crate::element_of(&bytes), x);
}

/// Changing one word of f changes the root, and its out-of-domain answer.
#[test]
fn the_ood_answer_changes_with_any_word() {
    let f = words(16, 64, 4);
    let a = commit(f.clone(), false);
    let mut g = f;
    g[12345] = F64(g[12345].0 ^ 1);
    let b = commit(g, false);
    assert_ne!(a.root, b.root);
    assert_ne!(a.ood, b.ood);
    assert_eq!(a.ood, naive(a.words(), &ood_point(16, &a.root)));
}

/// Interior all-zero lanes (as π2's `Q` has four slots of them) are left out of the encodes, of a kept codeword and
/// of the openings' lane passes: the root, the out-of-domain answer and every proof, alone and batched, from the kept
/// codeword or encoded again, owned, through a scratch buffer or fresh words, are leanPCS's own prover's.
#[test]
fn zero_lanes_left_out_change_no_proof() {
    // A stack the two-sweep encode takes (which a kept codeword of skipped lanes needs).
    let n = 20;
    let lane = 1usize << (n - LANE_FOLD);
    let mut full = words(n, 64, 5);
    for slot in [1usize, 5, 9, 12] {
        full[4 * slot * lane..4 * (slot + 1) * lane].fill(F64::ZERO);
    }
    let points: Vec<Vec<F192>> = (0..3).map(|k| point(n, 20 + k)).collect();
    let want: Vec<Vec<u8>> = points.iter().map(|p| reference_proof(&full, n, p).1).collect();
    for keep in [true, false] {
        let committed = commit_words(&full, n, keep);
        assert_eq!(
            committed.zero_lanes.iter().filter(|&&z| z).count(),
            17,
            "the empty slots' lanes flagged, and lane 2 (`words`')"
        );
        if keep {
            let kept = committed
                .codeword
                .lock()
                .expect("the codeword")
                .as_ref()
                .map(|kept| kept.words.len());
            assert_eq!(
                kept,
                Some(47 << (n - LANE_FOLD + LOG_INV_RATE)),
                "the nonzero lanes' codeword alone"
            );
        }
        let claims: Vec<PcsClaim> = points.iter().map(|p| committed.claim(p.clone(), evaluate(&full, p))).collect();
        for (claim, want) in claims.iter().zip(&want) {
            assert_eq!(
                &open(&full, &committed, claim, Codeword::Keep),
                want,
                "alone (kept: {keep})"
            );
        }
        // Batched: from the kept codeword, which the batch frees, then encoded again.
        assert_eq!(
            open_batch(&full, &committed, &claims, Codeword::Free),
            want,
            "batched (kept: {keep})"
        );
        assert_eq!(
            open_batch(&full, &committed, &claims, Codeword::Free),
            want,
            "batched again (kept: {keep})"
        );
        // Opened once, the words, tree and kept codeword given to the opening to free (`open_owned`), and through
        // `Committed::open_once` (its words moved in, kept or fresh); a scratch buffer handed to the commitments.
        assert_eq!(
            &open_owned(full.clone(), commit_words(&full, n, keep), &claims[0]),
            &want[0],
            "owned (kept: {keep})"
        );
        let mut scratch = Vec::new();
        let committed = commit_in(full.clone(), keep, &mut scratch);
        assert_eq!(&committed.open_once(&claims[1]), &want[1], "once (kept: {keep})");
        let mut fresh = FreshWords::new(1 << n);
        fresh.copy_from_slice(&full);
        let committed = commit_fresh(fresh, keep, &mut scratch);
        assert_eq!(&committed.open_once(&claims[2]), &want[2], "once, fresh (kept: {keep})");
    }
}

/// A panic while the kept codeword's lock is held (an opening that panicked) poisons it, and the openings after it
/// still prove their claims, from the codeword kept or without it.
#[test]
fn openings_survive_a_poisoned_codeword_lock() {
    let n = 16;
    for take in [false, true] {
        let committed = commit(words(n, 64, 9), true);
        let poison = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut kept = committed.commitment.codeword.lock().expect("not yet poisoned");
            if take {
                kept.take();
            }
            panic!("an opening that panics");
        }));
        assert!(poison.is_err() && committed.commitment.codeword.is_poisoned());
        let claim = committed.claim_at(point(n, 1));
        let proof = open(committed.words(), &committed, &claim, Codeword::Keep);
        assert!(verify(&claim.encode(), &proof), "kept (codeword taken: {take})");
        let proof = open(committed.words(), &committed, &claim, Codeword::Free);
        assert!(verify(&claim.encode(), &proof), "freed (codeword taken: {take})");
        let other = committed.claim_at(point(n, 2));
        let proof = open(committed.words(), &committed, &other, Codeword::Free);
        assert!(verify(&other.encode(), &proof), "after (codeword taken: {take})");
    }
}

/// A claim whose `n` and point disagree, or whose `n` leanPCS has no table for, is rejected where a result is returned
/// ([`verify_claim`], [`first_level_rows`]) and refused with a message where it would be encoded.
#[test]
fn inconsistent_claims_are_rejected() {
    let n = 16;
    let w = words(n, 64, 13);
    let commitment = commit_words(&w, n, false);
    let p = point(n, 14);
    let claim = commitment.claim(p.clone(), evaluate(&w, &p));
    let proof = open(&w, &commitment, &claim, Codeword::Keep);
    assert!(claim.is_consistent() && first_level_rows(&claim, &proof).is_some());
    let mut short = claim.clone();
    short.point.pop();
    let mut long = claim.clone();
    long.point.push(F192::ONE);
    let mut small = claim.clone();
    small.n = 15;
    small.point.pop();
    let mut large = claim.clone();
    large.n = 33;
    large.point.resize(33, F192::ZERO);
    for (bad, name) in [(&short, "short"), (&long, "long"), (&small, "n = 15"), (&large, "n = 33")] {
        assert!(verify_claim(bad, &proof).is_err(), "{name}");
        assert!(first_level_rows(bad, &proof).is_none(), "{name}");
    }
    assert!(!short.is_consistent() && !long.is_consistent() && small.is_consistent());
    let refused = std::panic::catch_unwind(|| short.encode());
    assert!(refused.is_err(), "an inconsistent claim has no encoding");
    let mut words = claim.words(0);
    words.point.resize(256, words.point[0]);
    assert!(std::panic::catch_unwind(|| PcsClaim::of_words(&words)).is_err(), "n is one byte");
}

/// A commitment encoded in parts of each replica's tiles is the commitment, and its openings the same proofs (this
/// repository's addition), with empty slots as π2's `Q` has; and with sparse lanes too (nonzero in their first
/// words alone, as the membership proof's `T`'s partner lanes), which the encode keeps compact, whole, beside the
/// parts of the others (`encode_two_sweep_compact_in_parts`).
#[test]
fn commitments_in_parts_are_the_commitment() {
    for (n, sparse) in [(20usize, false), (22, false), (20, true), (22, true)] {
        let lane = 1usize << (n - LANE_FOLD);
        let mut full = words(n, 64, 7 + n as u64);
        for slot in [3usize, 7, 11, 15] {
            full[4 * slot * lane..4 * (slot + 1) * lane].fill(F64::ZERO);
        }
        if sparse {
            for l in (0..64).filter(|l| l % 3 == 1) {
                full[l * lane + 16..(l + 1) * lane].fill(F64::ZERO);
            }
        }
        let point = point(n, 40);
        let whole_commitment = commit_words(&full, n, false);
        let claim = whole_commitment.claim(point.clone(), evaluate(&full, &point));
        let want = open(&full, &whole_commitment, &claim, crate::Codeword::Free);
        for parts in [2usize, 4] {
            let parted = commit_words_in_parts(&full, n, parts);
            assert!(
                parted.root == whole_commitment.root && parted.ood == whole_commitment.ood,
                "n = {n}, {parts} parts: the same root and answer"
            );
            assert_eq!(open(&full, &parted, &claim, crate::Codeword::Free), want, "n = {n}, {parts} parts");
        }
    }
}
