// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Written by the adversarial review of the night's prover
// changes (`docs/night/rmem2.md` §1.1: trimmed Merkle trees).
//! Trimmed trees (`whir::merkle::set_trim_levels`) end to end: commitments and openings at every trim level `k`
//! (level 0's tree and the openings' deeper trees, of at least `2^14` leaves), with the deeper codewords kept or
//! encoded again (`whir::whir::set_lean_ligero_bytes`), give the untrimmed prover's roots and bytes, and
//! `lean_pcs_verifier` accepts. Both knobs are process-wide: this file's tests take turns ([`KNOBS`]).

use pcs_claim::lean_pcs::*;
use pcs_claim::{Codeword, LANE_FOLD};
use primitives::field::{F64, F192};
use rand::{Rng as _, RngCore as _, SeedableRng as _, rngs::StdRng};

fn words(n: usize, lanes: usize, seed: u64) -> Vec<F64> {
    let mut rng = StdRng::seed_from_u64(seed);
    let lane = 1usize << (n - LANE_FOLD);
    let mut w: Vec<F64> = (0..lanes * lane).map(|_| F64(rng.next_u64())).collect();
    if lanes > 3 {
        w[2 * lane..3 * lane].fill(F64::ZERO);
    }
    w
}

fn point(n: usize, seed: u64) -> Vec<F192> {
    let mut rng = StdRng::seed_from_u64(seed);
    (0..n).map(|_| rng.random()).collect()
}

/// Every way of proving one claim: alone keeping the codeword, alone freeing it, owned, and a batch of two.
fn proofs(w: &[F64], n: usize, keep: bool, p: &[F192], q: &[F192]) -> (Root, Vec<Vec<u8>>) {
    let commitment = commit_words(w, n, keep);
    let claim = commitment.claim(p.to_vec(), evaluate(w, p));
    let other = commitment.claim(q.to_vec(), evaluate(w, q));
    let root = commitment.root;
    let mut out = vec![open(w, &commitment, &claim, Codeword::Keep)];
    out.extend(open_batch(w, &commitment, &[claim.clone(), other.clone()], Codeword::Keep));
    out.push(open(w, &commitment, &claim, Codeword::Free));
    out.push(open_owned(w, commitment, &claim));
    let parted = commit_words_in_parts(w, n, 2);
    assert_eq!(parted.root, root, "in parts");
    out.push(open(w, &parted, &claim, Codeword::Free));
    for (i, proof) in out.iter().enumerate() {
        let c = if i == 2 { &other } else { &claim };
        assert!(verify(&c.encode(), proof), "proof {i} verifies");
    }
    (root, out)
}

/// One case on a fresh thread (the commitments' `without_leaves` flag is thread-local); `None` if it panicked.
fn case(w: &[F64], n: usize, keep: bool, p: &[F192], q: &[F192], k: usize, lean: usize) -> Option<(Root, Vec<Vec<u8>>)> {
    std::thread::scope(|s| {
        s.spawn(|| {
            whir::merkle::set_trim_levels(k);
            whir::whir::set_lean_ligero_bytes(lean);
            let got = std::panic::catch_unwind(|| proofs(w, n, keep, p, q)).ok();
            whir::merkle::set_trim_levels(0);
            whir::whir::set_lean_ligero_bytes(1 << 30);
            got
        })
        .join()
        .expect("caught")
    })
}

/// Held by a test while it sets the process-wide knobs.
static KNOBS: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Every case of `ks` and `leans` gives the untrimmed proofs; the cases that panicked, listed.
fn sweep(ks: &[usize], leans: &[usize]) -> Vec<String> {
    let _knobs = KNOBS.lock().unwrap_or_else(|e| e.into_inner());
    let mut failures = Vec::new();
    for (n, lanes) in [(20usize, 64usize), (21, 37), (23, 64)] {
        let w = words(n, lanes, 3 + n as u64);
        let (p, q) = (point(n, 5 + n as u64), point(n, 77));
        for keep in [false, true] {
            let want = case(&w, n, keep, &p, &q, 0, 1 << 30).expect("untrimmed");
            for &k in ks {
                for &lean in leans {
                    let what = format!("n {n}, lanes {lanes}, keep {keep}, k {k}, lean {lean}");
                    match case(&w, n, keep, &p, &q, k, lean) {
                        Some(got) => assert!(got == want, "{what}: other proofs"),
                        None => failures.push(what),
                    }
                }
            }
        }
    }
    failures
}

/// The trim levels the pipeline uses (4) and below, the deeper codewords kept (leanVM's 1 GiB threshold): the
/// same roots and bytes, every proof accepted.
#[test]
fn trimmed_trees_give_the_same_proofs() {
    let failures = sweep(&[1, 2, 3, 4], &[1 << 30]);
    assert!(failures.is_empty(), "panicked: {failures:#?}");
}

/// The review's finding, fixed: a trimmed tree once panicked in `MerkleBuilder::absorb` when an encode handed it
/// blocks of fewer than `2^k` rows: every `k >= 1` once the deeper codewords are encoded again
/// (`set_lean_ligero_bytes`) in a shape the two-sweep encode does not take (the per-replica `encode_interleaved_ext`,
/// one row a block), and `k = 8` even with them kept. Such a block's root now waits in scratch for the other blocks
/// below its stored node.
#[test]
fn trimmed_trees_with_small_encode_blocks() {
    let failures = sweep(&[1, 4, 8], &[1 << 30, 1]);
    assert!(failures.is_empty(), "panicked: {failures:#?}");
}
