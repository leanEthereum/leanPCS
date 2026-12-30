// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Written by the adversarial review of the leaf's order
// and of `Options::first_lane` (2026-12-30).
//! `pcs_claim::lean_pcs`'s commitments from a first lane (`Options::first_lane`), against leanPCS's own prover on the
//! zero-extended table: the root, the claim's value and the opening's bytes, on every path `pcs_claim` offers (words
//! moved in, lent, taken apart and given back; a codeword kept or not; parts), with zero lanes found by reading the
//! words or told, and what an opening shows of a leaf.

use leanvm_verifier::E;
use pcs_claim::lean_pcs::*;
use pcs_claim::{LANE_FOLD, evaluate, evaluate_lanes_from};
use primitives::field::{F64, F192};
use rand::{Rng as _, RngCore as _, SeedableRng as _, rngs::StdRng};

/// leanPCS's own prover on the whole table: its claim and its proof.
fn reference(words: &[F64], point: &[F192]) -> (PcsClaim, Vec<u8>) {
    let committed = lean_pcs_prover::commit(words.to_vec());
    let point: Vec<E> = point.iter().map(|&x| E::from(x)).collect();
    let (claim, proof) = lean_pcs_prover::open(committed, &point);
    (PcsClaim::of_reference(&claim), proof)
}

#[test]
fn review_a_first_lane_gives_lean_pcs_bytes_on_every_path() {
    for n in [16usize, 17, 18] {
        let lane = 1usize << (n - LANE_FOLD);
        for (first, lanes) in [(1usize, 1usize), (5, 11), (10, 22), (17, 30), (20, 44), (33, 3), (51, 13), (63, 1)] {
            for zeros in 0..3 {
                let mut rng = StdRng::seed_from_u64((1 << 20) + (4096 * n + 64 * first + lanes) as u64 * 4 + zeros);
                // No zero lane; `G`-like zero lanes inside (the held words start with a lane not zero); zero lanes at
                // both ends of the held words.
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
                let (want_claim, want_proof) = reference(&table, &point);
                let context = format!("n {n}, lanes {first}.., {lanes} of them, zeros {zeros}");
                assert_eq!(evaluate_lanes_from(&held, first, &point), evaluate(&table, &point), "{context}");
                assert_eq!(want_claim.value, evaluate(&table, &point), "{context}");
                assert_eq!(verify_claim(&want_claim, &want_proof), Ok(()), "{context}");
                let shapes: Vec<LaneShape> = (0..lanes)
                    .map(|l| if zero_lane(l) { LaneShape::Zero } else { LaneShape::Dense })
                    .collect();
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
                    assert_eq!(committed.root, want_claim.root, "{context}: the root");
                    let claim = committed.claim_at(point.clone());
                    assert_eq!(claim, want_claim, "{context}: the claim");
                    assert_eq!(open(&committed, &claim), want_proof, "{context}: open");
                    // Taken apart and given back.
                    let (oracle, words) = committed.into_parts();
                    assert_eq!(oracle.first_lane(), first, "{context}");
                    assert_eq!(oracle.open(&words, &claim), want_proof, "{context}: Oracle::open");
                    assert_eq!(open_parts(oracle, words, &claim), want_proof, "{context}: open_parts");
                    // Owned.
                    let committed = commit_leading_with(held.clone(), n, &options);
                    assert_eq!(committed.open_once(&claim), want_proof, "{context}: open_once");
                    // Lent.
                    if !keep_codeword {
                        let oracle = commit_leading_lent(&held, n, &options);
                        assert_eq!(oracle.root, want_claim.root, "{context}: lent, the root");
                        assert_eq!(oracle.open(&held, &claim), want_proof, "{context}: lent, Oracle::open");
                    }
                }
                // What the opening shows of each leaf: lane 0 first, so the lanes before the first held one lead it.
                let (queries, rows) = first_level_rows(&want_claim, &want_proof).expect("a proof's rows");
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
