// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! What the verifiers read of a level-0 leaf agrees: `::lean_pcs`'s checking tree accepts the opening, its
//! recording tree's leaves ([`::lean_pcs::replay`]) are the rows this crate's replay reads off the proof
//! ([`first_level_rows`]), and both are the codeword's rows by the plain encode, word `l` of a row lane `l`
//! (`test_whir::encoded_rows`); the recording tree of `test_whir` reads the same words.

use super::*;
use crate::test_whir::{encoded_rows, run_opening};
use rand::{Rng as _, RngCore as _, SeedableRng as _, rngs::StdRng};

#[test]
fn the_trees_read_one_leaf() {
    for (n, first, lanes) in [
        (16usize, 0usize, 64usize),
        (17, 20, 44),
        (16, 5, 11),
        (17, 0, 37),
        (16, 63, 1),
    ] {
        let lane = 1usize << (n - LANE_FOLD);
        let mut rng = StdRng::seed_from_u64((n * 4096 + first * 64 + lanes) as u64);
        let held: Vec<F64> = (0..lanes * lane).map(|_| F64(rng.next_u64() | 1)).collect();
        let mut table = vec![F64::ZERO; first * lane];
        table.extend_from_slice(&held);
        table.resize(1 << n, F64::ZERO);
        let point: Vec<F192> = (0..n).map(|_| rng.random()).collect();
        let options = Options {
            first_lane: first,
            ..Options::keeping(false)
        };
        let committed = commit_leading_with(held, n, &options);
        let claim = committed.claim_at(point.clone());
        assert_eq!(claim.value, crate::evaluate(&table, &point));
        let proof = open(&committed, &claim);
        assert_eq!(verify_claim(&claim, &proof), Ok(()));
        let (queries, rows) = first_level_rows(&claim, &proof).expect("a proof's rows");
        let replay = ::lean_pcs::replay(&claim.reference(), &proof).expect("an accepted opening");
        let paths = &replay.paths[0];
        assert_eq!(paths.len(), queries.len());
        for ((path, &q), row) in paths.iter().zip(&queries).zip(&rows) {
            assert_eq!(path.leaf_index as usize, q);
            assert_eq!(path.leaf.len(), 64);
            assert!(
                path.leaf.iter().map(|w| F64(w.0)).eq(row.iter().copied()),
                "lanes {first}.., {lanes}"
            );
        }
        assert!(
            encoded_rows(&table, n, &queries) == rows,
            "lanes {first}.., {lanes}: the codeword's rows"
        );
        // Every word of a leaf is bound, in its place: the first leaf read is the proof's last 64 words, lane 0 first.
        let at = proof.len() - 512;
        for w in 0..64 {
            let mut changed = proof.clone();
            changed[at + 8 * w] ^= 1;
            let rejected = verify_claim(&claim, &changed);
            assert_eq!(
                rejected,
                Err(leanvm_verifier::VerifierError::MerkleRootMismatch),
                "word {w}"
            );
        }
        let words: Vec<&[u8]> = proof[at..].chunks(8).collect();
        // A reversed leaf, a leaf moved by one lane or to start at lane `first`, a leaf with one lane less or more.
        for moved in [
            words.iter().rev().copied().collect::<Vec<_>>(),
            [&words[1..], &words[..1]].concat(),
            [&words[first..], &words[..first]].concat(),
            words[1..].to_vec(),
            [&words[..1], &words[..]].concat(),
        ] {
            let changed = [&proof[..at], &moved.concat()[..]].concat();
            assert_eq!(
                verify_claim(&claim, &changed).is_ok(),
                moved == words,
                "lanes {first}.., {lanes}: a moved leaf"
            );
        }
        // The recording tree of the masked layouts' tests, on leanVM's verifier: the rows of its level 0 (distinct
        // positions, ascending) are the codeword's.
        let opening = run_opening(&table, n, &point, 7);
        let (positions, opened, _) = &opening.opens[0];
        let mut distinct = positions.clone();
        distinct.sort_unstable();
        distinct.dedup();
        assert!(
            &encoded_rows(&table, n, &distinct) == opened,
            "lanes {first}.., {lanes}: the recorder's rows"
        );
    }
}
