// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Written by the adversarial review of the deployed
// membership benchmark (v5c with the pruned masks and the prover's memory paths, 2026-12-19).
//! The membership prover's two commitments, **on the paths it takes as deployed**, against leanVM's own prover
//! (`lean_pcs_prover`, dense): tables with the pruned layouts' supports (`docs/night/mmask.md` §2) at `2^22` words,
//! where the short runs are shorter than a lane's slots, as at the real size (`lean_pcs_reference`'s default sizes
//! are too small for a short run, and its sparse patterns have one run a lane, not `T`'s four).
//!
//! - `T`: fresh words, 35 lanes not zero (24 data lanes, 4 dense partner lanes, 7 lanes with four short runs each,
//!   one a limb slot), committed in two parts with a **dirty** scratch buffer of the prover's size (its arena holds
//!   `q`'s coefficients then), opened once, owned.
//! - `W`: 42 lanes not zero, short `h = 0` runs, the trailing zero lane left out by the commitment, the words made
//!   again without it for the opening (`layout::committed_witness`), opened owned.
//!
//! Both with whole trees and with the trees' levels below 4 left out (`set_memory_defaults`). A lane or run the
//! compact or skipping encodes dropped, or a scratch word read before it is written, would change the root or the
//! proof's bytes here. This file is one test: the trim is a process-wide knob.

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

fn garbage(rng: &mut StdRng, len: usize, capacity: usize) -> Vec<F64> {
    let mut v = Vec::with_capacity(capacity);
    v.extend((0..len).map(|_| F64(rng.next_u64())));
    v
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
    for trim in [0, 4] {
        whir::merkle::set_trim_levels(trim);
        for point in [&random, &data_only] {
            // T: fresh words, two parts, the prover's arena (15/32 of `T`'s words, dirty) as scratch.
            let (claim, proof) = reference(&t, point);
            let mut fresh = FreshWords::new(1 << n);
            fresh.copy_from_slice(&t);
            let mut scratch = garbage(&mut rng, 15 << (n - 5), 15 << (n - 5));
            let committed = commit_fresh_in_parts(fresh, false, &mut scratch, 2);
            assert_eq!((committed.root, committed.ood), (claim.root, claim.ood), "T, trim {trim}: commitment");
            assert_eq!(committed.claim_at(point.clone()), claim, "T, trim {trim}: claim");
            let ours = committed.open_once(&claim);
            assert!(ours == proof, "T, trim {trim}: the opening's bytes");
            assert_eq!(verify_claim(&claim, &ours), Ok(()));

            // W: its words whole, one part, a scratch of `W`'s size in a larger allocation; the commitment alone
            // kept, the words made again without the trailing zero lane, opened owned.
            let (claim, proof) = reference(&w, point);
            let mut scratch = garbage(&mut rng, 1 << n, 15 << (n - 3));
            let committed = commit_in_parts(w.clone(), false, &mut scratch, 1);
            assert_eq!(committed.words().len(), 63 * lane, "W's words but its last lane");
            assert_eq!((committed.root, committed.ood), (claim.root, claim.ood), "W, trim {trim}: commitment");
            let commitment = committed.into_commitment();
            let ours = open_owned(w[..63 * lane].to_vec(), commitment, &claim);
            assert!(ours == proof, "W, trim {trim}: the opening's bytes");
            assert_eq!(verify_claim(&claim, &ours), Ok(()));
        }
    }
    whir::merkle::set_trim_levels(0);
}
