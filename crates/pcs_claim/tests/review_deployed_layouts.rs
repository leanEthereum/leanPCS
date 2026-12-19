// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Written by the adversarial review of the deployed
// membership benchmark (v5c with the pruned masks and the prover's memory paths, 2026-12-19).
//! The membership prover's two commitments, **on the paths it takes as deployed**, against leanVM's own prover
//! (`lean_pcs_prover`, dense): tables with the pruned layouts' supports (`docs/night/mmask.md` §2) at `2^22` words,
//! where the short runs are shorter than a lane's slots, as at the real size (`lean_pcs_reference`'s default sizes
//! are too small for a short run, and its sparse patterns have one run a lane, not `T`'s four).
//!
//! - `T`: fresh words, 35 lanes not zero (24 data lanes, 4 dense partner lanes, 7 lanes with four short runs each,
//!   one a limb slot), its lanes' shapes told as the prover tells them (`layout::t_lane_shapes`: zero, dense, or a
//!   run at each slot's start), committed in two parts without a kept codeword, opened once, owned.
//! - `W`: 42 lanes not zero, short `h = 0` runs, the trailing zero lane left out by the commitment, its shapes told
//!   (`layout::w_lane_shapes`), its words taken apart from the commitment (`Committed::into_parts`) and given back
//!   made again for the opening (`open_parts`).
//!
//! A lane or run the shaped or skipping encodes dropped would change the root or the proof's bytes here.
//! (Adapted to `lean_pcs_prover`'s commitments, night `lvmsync3`: crates/whir's scratch buffers and trimmed trees
//! are no prover's path any more.)

use leanvm_verifier::E;
use pcs_claim::lean_pcs::*;
use pcs_claim::mask::{H_RUN, PARTNER_DENSE, PARTNER_SHORT, short_run};
use pcs_claim::{FreshWords, LANE_FOLD};
use primitives::field::{F64, F192};
use rand::{Rng as _, RngCore as _, SeedableRng as _, rngs::StdRng};

/// leanPCS's own prover on the whole table: its claim and its proof.
fn reference(words: &[F64], point: &[F192]) -> (PcsClaim, Vec<u8>) {
    let committed = lean_pcs_prover::commit(words.to_vec());
    let point: Vec<E> = point.iter().map(|&x| E::from(x)).collect();
    let (claim, proof) = lean_pcs_prover::open(committed, &point);
    (PcsClaim::of_reference(&claim), proof)
}

fn fill(rng: &mut StdRng, words: &mut [F64]) {
    words.iter_mut().for_each(|w| *w = F64(rng.next_u64() | 1));
}

/// `T`'s pruned kernel layout (`quotient::v5z::layout`): word `x'' + 2^xb f + 2^(xb+2) (a + 2 g)`; nonzero where
/// the prover writes data or masks. Returns the table and its lanes not zero.
fn t_like(rng: &mut StdRng, n: usize) -> (Vec<F64>, usize) {
    let d = n - LANE_FOLD;
    let xb = d - 2;
    let slot = 1usize << xb;
    let run = short_run(n);
    assert!(run < slot, "short runs shorter than a slot");
    let mut t = vec![F64::ZERO; 1 << n];
    let mut lanes = 0;
    for g in 0..32 {
        for a in 0..2 {
            let filled = |f: usize| match (a, g) {
                // The dense groups: data and `μ κ`, the partner lane uniform.
                (_, 0..4) => slot,
                // The data's groups: limbs in the slots 0, 1, 2, `μ` short in slot 3.
                (0, 4..24) => [slot, slot, slot, run][f],
                // `B_1`'s group: one word a limb slot, `μ κ` short on the slots 0, 2, 3.
                (0, 24) => [run, 1, run, run][f],
                (0, _) => 0,
                (_, g) if PARTNER_SHORT.contains(&g) => run,
                _ => 0,
            };
            lanes += usize::from(filled(0) > 0);
            for f in 0..4 {
                let at = ((a + 2 * g) << d) + (f << xb);
                fill(rng, &mut t[at..at + filled(f)]);
            }
        }
    }
    (t, lanes)
}

/// `W`'s pruned masked layout (`quotient::v5z::layout::masked_witness`): the data at `h = 1` of the `a = 0` lanes.
fn w_like(rng: &mut StdRng, n: usize) -> (Vec<F64>, usize) {
    let d = n - LANE_FOLD;
    let half = 1usize << (d - 1);
    let run = short_run(n);
    assert!(run < half, "short runs shorter than a half lane");
    let mut w = vec![F64::ZERO; 1 << n];
    let mut lanes = 0;
    for lane in 0..64 {
        let g = lane >> 1;
        let h1 = if lane & 1 == 0 || PARTNER_DENSE.contains(&g) {
            half
        } else if PARTNER_SHORT.contains(&g) {
            H_RUN
        } else {
            continue;
        };
        lanes += 1;
        let at = lane << d;
        fill(rng, &mut w[at..at + run]);
        fill(rng, &mut w[at + half..at + half + h1]);
    }
    (w, lanes)
}

/// `T`'s lanes' shapes as the prover tells them (`quotient::v5z::layout::t_lane_shapes`, [`t_like`]'s supports).
fn t_shapes(n: usize) -> Vec<LaneShape> {
    let xb = n - LANE_FOLD - 2;
    let run = LaneShape::Sparse {
        log_period: xb as u32,
        offset: 0,
        len: short_run(n),
    };
    (0..64)
        .map(|lane| match (lane & 1, lane >> 1) {
            (_, 0..4) | (0, 4..24) => LaneShape::Dense,
            (0, 24) => run,
            (1, g) if PARTNER_SHORT.contains(&g) => run,
            _ => LaneShape::Zero,
        })
        .collect()
}

/// `W`'s committed lanes' shapes as the prover tells them (`quotient::v5z::layout::w_lane_shapes`, [`w_like`]'s
/// supports), its trailing zero lane left out.
fn w_shapes(n: usize) -> Vec<LaneShape> {
    let d = n - LANE_FOLD;
    let half = 1usize << (d - 1);
    (0..63)
        .map(|lane| {
            let g = lane >> 1;
            if lane & 1 == 0 || PARTNER_DENSE.contains(&g) {
                LaneShape::Dense
            } else if PARTNER_SHORT.contains(&g) {
                LaneShape::Sparse {
                    log_period: (d - 1) as u32,
                    offset: 0,
                    len: short_run(n).max(H_RUN).min(half),
                }
            } else {
                LaneShape::Zero
            }
        })
        .collect()
}

#[test]
fn the_deployed_commitment_paths_are_lean_pcs_byte_for_byte() {
    let n = 22;
    let lane = 1usize << (n - LANE_FOLD);
    let mut rng = StdRng::seed_from_u64(0xFAB1E);
    let (t, t_lanes) = t_like(&mut rng, n);
    let (w, w_lanes) = w_like(&mut rng, n);
    assert_eq!((t_lanes, w_lanes), (35, 42));
    // A random point, and one of the tables' own kind: the partner coordinate `a` (lane bit 0) zero.
    let random: Vec<F192> = (0..n).map(|_| rng.random()).collect();
    let mut data_only = random.clone();
    data_only[n - LANE_FOLD] = F192::ZERO;
    let (t_shapes, w_shapes) = (t_shapes(n), w_shapes(n));
    for point in [&random, &data_only] {
        // T: fresh words, its shapes told, two parts, no codeword kept, opened owned.
        let (claim, proof) = reference(&t, point);
        let mut fresh = FreshWords::new(1 << n);
        fresh.copy_from_slice(&t);
        let options = Options {
            shapes: &t_shapes,
            keep_codeword: false,
            parts: 2,
        };
        let committed = commit_fresh(fresh, &options);
        assert_eq!((committed.root, committed.ood), (claim.root, claim.ood), "T: commitment");
        assert_eq!(committed.claim_at(point.clone()), claim, "T: claim");
        let ours = committed.open_once(&claim);
        assert!(ours == proof, "T: the opening's bytes");
        assert_eq!(verify_claim(&claim, &ours), Ok(()));

        // W: its words but the trailing zero lane, its shapes told, one part, no codeword kept; the words taken
        // apart from the commitment and given back (made again, as `layout::committed_witness` does) to open it.
        let (claim, proof) = reference(&w, point);
        let options = Options {
            shapes: &w_shapes,
            keep_codeword: false,
            parts: 1,
        };
        let committed = commit_leading_with(w[..63 * lane].to_vec(), n, &options);
        assert_eq!(committed.words().len(), 63 * lane, "W's words but its last lane");
        assert_eq!((committed.root, committed.ood), (claim.root, claim.ood), "W: commitment");
        let (oracle, words) = committed.into_parts();
        drop(words);
        let ours = open_parts(oracle, w[..63 * lane].to_vec(), &claim);
        assert!(ours == proof, "W: the opening's bytes");
        assert_eq!(verify_claim(&claim, &ours), Ok(()));
    }
}
