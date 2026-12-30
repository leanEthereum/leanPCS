// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adopted from the adversarial review of the switch to
// leanPCS (its scratch tests `review.rs` and `review_layouts.rs`, written against `24c55442`): leanPCS's tables, byte
// equality with leanPCS's own prover on stacks of every kind and at π1's and π2's sizes and paths, and the verifier's
// robustness; π1's sizes and lane counts are those `review_layouts.rs` listed.
//! This crate's leanPCS (`pcs_claim::lean_pcs`) against leanVM `10a632c8`'s: the prover's shape is
//! `lean_pcs_verifier::config`'s at every `n` it commits; on stacks of many patterns (whole, partial, with interior
//! and trailing zero lanes, sparse lanes that the encode keeps compact, one nonzero word) and at points of several
//! kinds (random, boolean, in `K^n`, zero), every way this crate proves a claim (alone, from a kept
//! codeword or encoded again, owned, batched, through a scratch buffer or fresh words) gives `lean_pcs_prover`'s
//! bytes, and its verifier accepts; so does a commitment from a first lane (`Options::first_lane`), against the table
//! with its zeros written out; adversarial bytes are rejected without a panic.
//!
//! By default the small sizes run (`2^16`, `2^17`). Ignored, by hand:
//!
//! ```text
//! cargo test --release -p pcs_claim --test lean_pcs_reference -- --ignored --nocapture
//! LEAN_PCS_NS=16,20,23 LEAN_PCS_PATTERNS=0,4,8 LEAN_PCS_HEAVY=1 cargo test --release -p pcs_claim \
//!   --test lean_pcs_reference -- --ignored --nocapture sweep
//! ```
//!
//! `sweep` (`LEAN_PCS_NS`, default 16 to 23; `LEAN_PCS_PATTERNS`, default all; `LEAN_PCS_HEAVY`: one point kind),
//! `lane_counts` (every lane count at `2^16` and `2^17`), `pi1_sizes` (`2^23` to `2^27`, π1's lane counts),
//! `pi2_path` (`2^24`, `2^25`, `2^28`: π2's commitments and openings, about 20 GB), `large_sizes` (`2^29` to `2^32`,
//! a few lanes, against the verifier alone: leanPCS's prover is not run there).

use leanvm_verifier::E;
use pcs_claim::lean_pcs::*;
use pcs_claim::{FreshWords, LANE_FOLD, evaluate_lanes_from};
use primitives::field::{F64, F192};
use rand::{Rng as _, RngCore as _, SeedableRng as _, rngs::StdRng};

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

fn env_list(name: &str, default: &[usize]) -> Vec<usize> {
    std::env::var(name)
        .ok()
        .map(|s| s.split(',').filter(|x| !x.is_empty()).map(|x| x.parse().expect("a number")).collect())
        .unwrap_or_else(|| default.to_vec())
}

/// Stacks by pattern: the committed leading lanes' words, and the pattern's name.
fn stack(rng: &mut StdRng, n: usize, pattern: usize) -> (Vec<F64>, &'static str) {
    let lane = 1usize << (n - LANE_FOLD);
    let rnd = |rng: &mut StdRng, lanes: usize| -> Vec<F64> { (0..lanes * lane).map(|_| F64(rng.next_u64())).collect() };
    // Lanes whose words are nonzero only in a head of `head(l)` words (`lane`: dense; 0: zero).
    let heads = |rng: &mut StdRng, head: &dyn Fn(usize) -> usize| -> Vec<F64> {
        let mut w = vec![F64::ZERO; 64 * lane];
        for l in 0..64 {
            for x in 0..head(l).min(lane) {
                w[l * lane + x] = F64(rng.next_u64());
            }
        }
        w
    };
    match pattern {
        0 => (rnd(rng, 64), "64 random lanes"),
        1 => (rnd(rng, 1), "1 lane"),
        2 => {
            let lanes = 2 + rng.next_u64() as usize % 62;
            let mut w = rnd(rng, lanes);
            for l in 1..lanes {
                if rng.next_u64() % 3 == 0 {
                    w[l * lane..(l + 1) * lane].fill(F64::ZERO);
                }
            }
            (w, "random lanes, zero lanes inside and trailing")
        }
        3 => (vec![F64::ZERO; lane * 3], "all zero, 3 lanes"),
        4 => (
            heads(rng, &|l| match l % 4 {
                0 | 2 => 1 << 12,
                1 => 1 << 13,
                _ => lane,
            }),
            "sparse heads (2^12, 2^13) and dense lanes",
        ),
        5 => (
            heads(rng, &|l| if l % 5 == 4 { 0 } else { 1 << 12 }),
            "all lanes sparse heads 2^12, every fifth zero",
        ),
        6 => {
            let mut w = vec![F64::ZERO; 64 * lane];
            w[lane * 63 + lane - 1] = F64(1);
            (w, "one nonzero word, the last")
        }
        7 => {
            let mut w = rnd(rng, 32);
            w[5 * lane..6 * lane].fill(F64::ZERO);
            (w, "32 lanes (half a stack), one zero lane")
        }
        8 => (
            heads(rng, &|l| if l % 4 == 3 { lane } else { 1 << 13 }),
            "sparse heads 2^13 (compact at four times the default tile) and dense lanes",
        ),
        _ => unreachable!("pattern {pattern}"),
    }
}

const PATTERNS: [usize; 9] = [0, 1, 2, 3, 4, 5, 6, 7, 8];

/// A point: random, boolean, in `K^n`, or zero.
fn point(rng: &mut StdRng, n: usize, kind: usize) -> Vec<F192> {
    match kind {
        0 => (0..n).map(|_| rng.random()).collect::<Vec<F192>>(),
        1 => (0..n).map(|_| if rng.next_u64() & 1 == 1 { F192::ONE } else { F192::ZERO }).collect(),
        2 => (0..n).map(|_| F192::new(rng.next_u64(), 0, 0)).collect(),
        _ => vec![F192::ZERO; n],
    }
}

/// Every way of proving a claim on the stack of `pattern` at `n`, against leanPCS's prover.
fn check_one(n: usize, pattern: usize, seed: u64, heavy: bool) {
    let mut rng = StdRng::seed_from_u64(seed);
    let (w, name) = stack(&mut rng, n, pattern);
    let lane = 1usize << (n - LANE_FOLD);
    let clock = std::time::Instant::now();
    let kinds: &[usize] = if heavy { &[0] } else { &[0, 1, 2, 3] };
    for &kind in kinds {
        let p = point(&mut rng, n, kind);
        let (reference_claim, reference) = reference_proof(&w, n, &p);
        let value = evaluate(&w, &p);
        for keep in [false, true] {
            let commitment = commit_leading(w.to_vec(), n, keep);
            let claim = commitment.claim(p.clone(), value);
            assert_eq!(claim.reference(), reference_claim, "n {n} {name} kind {kind}: claim");
            let proof = open(&commitment, &claim);
            assert!(proof == reference, "n {n} {name} kind {kind} keep {keep}: open");
            assert_eq!(verify_claim(&claim, &proof), Ok(()));
            assert!(verify(&claim.encode(), &proof));
            // Again (a kept codeword still there), then freeing it, then without it.
            for at in ["open(Free)", "open after the free"] {
                let proof = open(&commitment, &claim);
                assert!(proof == reference, "n {n} {name} kind {kind} keep {keep}: {at}");
            }
            assert!(open_owned(commitment, &claim) == reference, "n {n} {name} kind {kind} keep {keep}: owned");
        }
        // `commit` (trailing zero lanes trimmed), a batch of three, `open_once`; fresh words; a scratch buffer.
        for keep in [false, true] {
            let committed = commit(whole(&w, n), keep);
            assert!(committed.words().len() <= w.len().max(lane));
            let claim = committed.claim_at(p.clone());
            assert_eq!(claim.reference(), reference_claim, "n {n} {name}: trimmed claim");
            let p2 = point(&mut rng, n, 0);
            let other = committed.claim_at(p2.clone());
            let batch: Vec<Vec<u8>> =
                [&claim, &other, &claim].iter().map(|c| open(&committed, c)).collect();
            assert!(batch[0] == reference && batch[2] == reference, "n {n} {name} keep {keep}: batch");
            assert_eq!(verify_claim(&other, &batch[1]), Ok(()), "n {n} {name} keep {keep}: batch second");
            if !heavy {
                assert!(batch[1] == reference_proof(&w, n, &p2).1, "n {n} {name} keep {keep}: batch second bytes");
            }
            assert!(committed.open_once(&claim) == reference, "n {n} {name} keep {keep}: once");
            let mut fresh = FreshWords::new(1 << n);
            fresh[..w.len()].copy_from_slice(&w);
            let options = Options {
                shapes: &[],
                keep_codeword: keep,
                parts: if keep { 1 } else { 2 },
                first_lane: 0,
            };
            let committed = commit_fresh(fresh, &options);
            let claim = committed.claim_at(p.clone());
            assert_eq!(claim.reference(), reference_claim, "n {n} {name}: fresh claim");
            assert!(committed.open_once(&claim) == reference, "n {n} {name} keep {keep}: fresh once");
        }
    }
    eprintln!("ok n={n} pattern={pattern} ({name}) in {:?}", clock.elapsed());
}

/// leanPCS has a table at every `n` it commits, and none outside them.
#[test]
fn the_config_is_lean_pcs_table() {
    assert_eq!((MIN_VARIABLES, MAX_VARIABLES), (16, 32));
    for n in MIN_VARIABLES..=MAX_VARIABLES {
        assert_eq!(config(n).folds, lean_pcs_verifier::config(n, LOG_INV_RATE).expect("a table").folds);
    }
    assert!(lean_pcs_verifier::config(MIN_VARIABLES - 1, LOG_INV_RATE).is_none());
    assert!(lean_pcs_verifier::config(MAX_VARIABLES + 1, LOG_INV_RATE).is_none());
}

/// Every pattern at `2^16` and `2^17` words.
#[test]
fn small_stacks_are_lean_pcs_byte_for_byte() {
    for n in [16usize, 17] {
        for pattern in PATTERNS {
            check_one(n, pattern, 1000 * n as u64 + pattern as u64, false);
        }
    }
}

/// Commitments from a first lane (`Options::first_lane`), against leanPCS's prover on the table with its zeros written
/// out: the root, the claim and the opening's bytes on every path (words moved in, taken apart and given back, lent; a
/// codeword kept or not; parts), with zero lanes found by reading the words or told, and what an opening shows of a
/// leaf.
#[test]
fn a_first_lane_is_lean_pcs_byte_for_byte() {
    for n in [16usize, 17, 18] {
        let lane = 1usize << (n - LANE_FOLD);
        for (first, lanes) in [(1usize, 1usize), (5, 11), (10, 22), (17, 30), (20, 44), (33, 3), (51, 13), (63, 1)] {
            for zeros in 0..3 {
                let mut rng = StdRng::seed_from_u64((1 << 20) + (4096 * n + 64 * first + lanes) as u64 * 4 + zeros);
                // No zero lane; zero lanes inside (the held words start with a lane not zero); zero lanes at both ends
                // of the held words.
                let zero_lane = |l: usize| match zeros {
                    0 => false,
                    1 => l % 4 == 3,
                    _ => l == 0 || l + 1 == lanes || l % 5 == 2,
                };
                let held: Vec<F64> = (0..lanes * lane)
                    .map(|i| if zero_lane(i / lane) { F64::ZERO } else { F64(rng.next_u64() | 1) })
                    .collect();
                let mut table = vec![F64::ZERO; first * lane];
                table.extend_from_slice(&held);
                table.resize(1 << n, F64::ZERO);
                let point: Vec<F192> = (0..n).map(|_| rng.random()).collect();
                let (reference_claim, reference) = reference_proof(&table, n, &point);
                let context = format!("n {n}, lanes {first}.., {lanes} of them, zeros {zeros}");
                assert_eq!(evaluate_lanes_from(&held, first, &point), evaluate(&table, &point), "{context}");
                let shapes: Vec<LaneShape> =
                    (0..lanes).map(|l| if zero_lane(l) { LaneShape::Zero } else { LaneShape::Dense }).collect();
                for (told, keep_codeword, parts) in
                    [(false, true, 1), (true, true, 1), (false, false, 1), (true, false, 2), (false, false, 4)]
                {
                    let options = Options {
                        shapes: if told { &shapes } else { &[] },
                        keep_codeword,
                        parts,
                        first_lane: first,
                    };
                    let context = format!("{context}, told {told}, keep {keep_codeword}, {parts} parts");
                    let committed = commit_leading_with(held.clone(), n, &options);
                    assert_eq!(committed.first_lane(), first, "{context}");
                    let claim = committed.claim_at(point.clone());
                    assert_eq!(claim.reference(), reference_claim, "{context}: the claim");
                    assert!(open(&committed, &claim) == reference, "{context}: open");
                    // Taken apart and given back.
                    let (oracle, words) = committed.into_parts();
                    assert_eq!(oracle.first_lane(), first, "{context}");
                    assert!(oracle.open(&words, &claim) == reference, "{context}: Oracle::open");
                    assert!(open_parts(oracle, words, &claim) == reference, "{context}: open_parts");
                    // Owned.
                    let committed = commit_leading_with(held.clone(), n, &options);
                    assert!(committed.open_once(&claim) == reference, "{context}: open_once");
                    // Lent.
                    if !keep_codeword {
                        let oracle = commit_leading_lent(&held, n, &options);
                        assert_eq!(oracle.root, claim.root, "{context}: lent, the root");
                        assert!(oracle.open(&held, &claim) == reference, "{context}: lent, Oracle::open");
                    }
                }
                // What the opening shows of each leaf: lane 0 first, so the lanes before the first held one lead it.
                let claim = PcsClaim::of_reference(&reference_claim);
                assert_eq!(verify_claim(&claim, &reference), Ok(()), "{context}");
                let (queries, rows) = first_level_rows(&claim, &reference).expect("a proof's rows");
                assert_eq!(queries.len(), first_level_queries(n), "{context}");
                for row in &rows {
                    assert_eq!(row.len(), 64, "{context}");
                    assert!(row[..first].iter().all(|&w| w == F64::ZERO), "{context}: lanes before the first");
                    assert!(row[first + lanes..].iter().all(|&w| w == F64::ZERO), "{context}: lanes past the last");
                }
                if zeros == 0 {
                    // 345 rows of random codeword lanes: a held lane's column is not all zero.
                    assert!(rows.iter().any(|row| row[first] != F64::ZERO), "{context}: the first held lane");
                    assert!(rows.iter().any(|row| row[first + lanes - 1] != F64::ZERO), "{context}: the last");
                }
            }
        }
    }
}

/// [`small_stacks_are_lean_pcs_byte_for_byte`] at more sizes.
#[test]
#[ignore = "long: LEAN_PCS_NS, LEAN_PCS_PATTERNS, LEAN_PCS_HEAVY; see the file's header"]
fn sweep() {
    let heavy = std::env::var_os("LEAN_PCS_HEAVY").is_some();
    for n in env_list("LEAN_PCS_NS", &[16, 17, 18, 19, 20, 21, 22, 23]) {
        for pattern in env_list("LEAN_PCS_PATTERNS", &PATTERNS) {
            check_one(n, pattern, 1000 * n as u64 + pattern as u64, heavy);
        }
    }
}

/// Every count of committed lanes, 1 to 64, at `2^16` and `2^17` words.
#[test]
#[ignore = "long: cargo test --release -p pcs_claim --test lean_pcs_reference -- --ignored lane_counts"]
fn lane_counts() {
    for n in [16usize, 17] {
        let lane = 1usize << (n - LANE_FOLD);
        let mut rng = StdRng::seed_from_u64(77 + n as u64);
        for lanes in 1..=64usize {
            let w: Vec<F64> = (0..lanes * lane).map(|_| F64(rng.next_u64())).collect();
            let p = (0..n).map(|_| rng.random()).collect::<Vec<F192>>();
            let (reference_claim, reference) = reference_proof(&w, n, &p);
            for keep in [false, true] {
                let commitment = commit_leading(w.to_vec(), n, keep);
                let claim = commitment.claim(p.clone(), evaluate(&w, &p));
                assert_eq!(claim.reference(), reference_claim, "n {n} lanes {lanes}");
                assert!(open(&commitment, &claim) == reference, "n {n} lanes {lanes} keep {keep}");
                assert!(open_owned(commitment, &claim) == reference, "n {n} lanes {lanes} keep {keep}: owned");
            }
        }
    }
}

/// π1's stacks (`leanvm_univariate::verifier::layouts`; `opening::commit`, `commit_keeping_codeword`, each claim
/// opened once, its codeword freed): `(n, words)` of the setup `F` (128 signatures), `C1` and `C2` (32 signatures),
/// `C2` and `C1` (128), the stack's words random up to `words` and zero to the end of their last lane.
#[test]
#[ignore = "2^23 to 2^27 words: cargo test --release -p pcs_claim --test lean_pcs_reference -- --ignored pi1_sizes"]
fn pi1_sizes() {
    for (n, words) in [
        (23usize, 5_242_880usize),
        (25, 19_591_168),
        (25, 17_577_987),
        (26, 42_786_819),
        (27, 77_578_240),
    ] {
        let lane = 1usize << (n - LANE_FOLD);
        let mut rng = StdRng::seed_from_u64(0x1_0000 + n as u64 + words as u64);
        let mut w: Vec<F64> = (0..words).map(|_| F64(rng.next_u64())).collect();
        w.resize(words.next_multiple_of(lane), F64::ZERO);
        let p = (0..n).map(|_| rng.random()).collect::<Vec<F192>>();
        let clock = std::time::Instant::now();
        let (reference_claim, reference) = reference_proof(&w, n, &p);
        for keep in [false, true] {
            let commitment = commit_leading(w.to_vec(), n, keep);
            let claim = commitment.claim(p.clone(), evaluate(&w, &p));
            assert_eq!(claim.reference(), reference_claim, "n {n} words {words}");
            let proof = open(&commitment, &claim);
            assert!(proof == reference, "n {n} words {words} keep {keep}");
            assert_eq!(verify_claim(&claim, &proof), Ok(()));
        }
        eprintln!("ok π1 n={n}, {} lanes, in {:?}", w.len() / lane, clock.elapsed());
    }
}

/// π2's commitments and openings at the reference (`m = 24`): `W` at `2^24` (its codeword kept, its claim opened once
/// and the codeword freed), the setup at `2^25` (its codeword kept, opened by every proof: twice here, the codeword
/// kept), `Q` at `2^28` (from lane 20, its first five slots zero and not held; its codeword kept, `G`'s two zero slots
/// of four lanes each flagged and left out, two claims opened as one batch that frees the codeword; then again,
/// encoded).
#[test]
#[ignore = "about 20 GB: cargo test --release -p pcs_claim --test lean_pcs_reference -- --ignored pi2_path"]
fn pi2_path() {
    let mut rng = StdRng::seed_from_u64(0x2_0000);
    let random = |rng: &mut StdRng, len: usize| -> Vec<F64> { (0..len).map(|_| F64(rng.next_u64())).collect() };
    // W.
    let n = 24;
    let w = random(&mut rng, 1 << n);
    let p = (0..n).map(|_| rng.random()).collect::<Vec<F192>>();
    let (_, reference) = reference_proof(&w, n, &p);
    let commitment = commit_leading(w.to_vec(), n, true);
    let claim = commitment.claim(p.clone(), evaluate(&w, &p));
    assert!(open(&commitment, &claim) == reference, "W");
    drop((w, commitment));
    // The setup.
    let n = 25;
    let s = random(&mut rng, 1 << n);
    let p = (0..n).map(|_| rng.random()).collect::<Vec<F192>>();
    let (_, reference) = reference_proof(&s, n, &p);
    let commitment = commit_leading(s.to_vec(), n, true);
    let claim = commitment.claim(p.clone(), evaluate(&s, &p));
    for at in ["the setup, first", "the setup, second"] {
        assert!(open(&commitment, &claim) == reference, "{at}");
    }
    drop((s, commitment));
    // Q: sixteen slots of 2^24 words, slots 0 to 4 (the code 0, G) and 8, 12 (G) zero; the slots from 5 on held.
    let n = 28;
    let slot = 1usize << 24;
    let lane = 1usize << (n - LANE_FOLD);
    let mut q = random(&mut rng, 1 << n);
    q[..5 * slot].fill(F64::ZERO);
    for zero in [8usize, 12] {
        q[zero * slot..(zero + 1) * slot].fill(F64::ZERO);
    }
    let points = [
        (0..n).map(|_| rng.random()).collect::<Vec<F192>>(),
        (0..n).map(|_| rng.random()).collect::<Vec<F192>>(),
    ];
    let want: Vec<Vec<u8>> = points.iter().map(|p| reference_proof(&q, n, p).1).collect();
    let held = q[5 * slot..].to_vec();
    let flagged = pcs_claim::zero_lanes(&held, lane);
    assert_eq!(flagged.iter().filter(|&&z| z).count(), 8, "G's slots' lanes, which the commitment leaves out");
    let options = Options {
        first_lane: 5 * slot / lane,
        ..Options::keeping(true)
    };
    let commitment = commit_leading_with(held, n, &options);
    let claims: Vec<PcsClaim> = points.iter().map(|p| commitment.claim(p.clone(), evaluate(&q, p))).collect();
    assert!(claims.iter().map(|c| open(&commitment, c)).collect::<Vec<_>>() == want, "Q's batch");
    assert!(claims.iter().map(|c| open(&commitment, c)).collect::<Vec<_>>() == want, "Q's batch, encoded again");
    for (claim, proof) in claims.iter().zip(&want) {
        assert_eq!(verify_claim(claim, proof), Ok(()));
    }
}

/// The largest sizes: this crate's prover on three lanes (one zero) accepted by leanPCS's verifier, alone and owned.
#[test]
#[ignore = "2^29 to 2^32 words: cargo test --release -p pcs_claim --test lean_pcs_reference -- --ignored large_sizes"]
fn large_sizes() {
    for n in env_list("LEAN_PCS_NS", &[29, 30, 31, 32]) {
        let lane = 1usize << (n - LANE_FOLD);
        let mut rng = StdRng::seed_from_u64(5 + n as u64);
        let mut w: Vec<F64> = (0..3 * lane).map(|_| F64(rng.next_u64())).collect();
        w[lane..2 * lane].fill(F64::ZERO);
        let p = (0..n).map(|_| rng.random()).collect::<Vec<F192>>();
        for keep in [false, true] {
            let commitment = commit_leading(w.to_vec(), n, keep);
            let claim = commitment.claim(p.clone(), evaluate(&w, &p));
            let proof = open(&commitment, &claim);
            assert_eq!(verify_claim(&claim, &proof), Ok(()), "n {n} keep {keep}");
            assert!(verify(&claim.encode(), &proof));
            assert!(open_owned(commitment, &claim) == proof, "n {n} keep {keep}: owned");
        }
    }
}

/// Adversarial bytes at the verifier's entry points: no panic, no acceptance. Truncations, junk proofs and claims,
/// every `n` byte, claims inconsistent in `n`, a proof of another size, and a flipped bit at every byte of the first
/// 3,000 and at a stride after.
#[test]
fn the_verifier_rejects_adversarial_bytes() {
    let n = 16;
    let lane = 1usize << (n - LANE_FOLD);
    let mut rng = StdRng::seed_from_u64(9);
    let w: Vec<F64> = (0..64 * lane).map(|_| F64(rng.next_u64())).collect();
    let commitment = commit_leading(w.to_vec(), n, false);
    let p = (0..n).map(|_| rng.random()).collect::<Vec<F192>>();
    let claim = commitment.claim(p.clone(), evaluate(&w, &p));
    let proof = open(&commitment, &claim);
    let bytes = claim.encode();
    assert!(verify(&bytes, &proof));
    let mut len = 0usize;
    while len < proof.len() {
        assert!(!verify(&bytes, &proof[..len]), "truncated to {len}");
        let _ = first_level_rows(&claim, &proof[..len]);
        len += 1 + len / 50;
    }
    assert!(!verify(&bytes, &[]));
    for k in 0..2000usize {
        let l = rng.next_u64() as usize % 4000;
        let junk: Vec<u8> = (0..l).map(|_| rng.next_u64() as u8).collect();
        assert!(!verify(&bytes, &junk));
        let _ = first_level_rows(&claim, &junk);
        assert!(!verify(&junk, &proof));
        let _ = PcsClaim::decode(&junk);
        // The claim's bytes with another `n`.
        let mut b = bytes.clone();
        b[1] = (k % 256) as u8;
        if b[1] != n as u8 {
            assert!(PcsClaim::decode(&b).is_none(), "n byte {}", b[1]);
            assert!(!verify(&b, &proof));
        }
    }
    // Every `n` byte with the length of a claim of that `n`.
    for nb in 0..=255usize {
        let mut b = vec![0u8; claim_len(nb)];
        b[0] = VERSION;
        b[1] = nb as u8;
        assert_eq!(PcsClaim::decode(&b).is_some(), (16..=32).contains(&nb), "n byte {nb}");
        assert!(!verify(&b, &proof));
        assert!(!verify(&b, &[]));
    }
    for nn in [0u8, 1, 6, 15, 33, 64, 255] {
        let mut c = claim.clone();
        c.n = nn;
        assert!(verify_claim(&c, &proof).is_err());
        assert!(first_level_rows(&c, &proof).is_none());
        c.point = vec![F192::ZERO; nn as usize];
        assert!(verify_claim(&c, &proof).is_err());
        assert!(first_level_rows(&c, &proof).is_none());
    }
    let mut c = claim.clone();
    c.n = 17;
    c.point.push(F192::ZERO);
    assert!(verify_claim(&c, &proof).is_err(), "a proof of another size's claim");
    let mut at = 0usize;
    while at < proof.len() {
        let mut bad = proof.clone();
        bad[at] ^= 1 << (at % 8);
        assert!(!verify(&bytes, &bad), "byte {at}");
        let _ = first_level_rows(&claim, &bad);
        at += if at < 3000 { 1 } else { 61 };
    }
}
