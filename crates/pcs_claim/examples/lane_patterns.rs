// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The commitment's and one opening's time for tables of given lane patterns (which lanes are dense, sparse or
//! zero), for the masked layouts' costs (`docs/night/mmask.md`). `PATTERN` is one letter a lane, lane 0 first:
//! `D` dense, `Z` zero, `S` sparse (its first `SPARSE` words of each quarter random, the rest zero), `H` half (its
//! upper half random, its lower half zero but its first `SPARSE` words). `N` the variables.
//!
//! `LEANVM_NUM_THREADS=8 taskset -c 0-7 cargo run --release -p pcs_claim --example lane_patterns`

use primitives::field::{F64, F192};
use rand::{Rng as _, SeedableRng as _, rngs::StdRng};
use std::time::Instant;

fn main() {
    pcs_claim::threads_from_env();
    if std::env::var_os("CONFIG").is_some() {
        for n in 20..=30 {
            let c = pcs_claim::lean_pcs::config(n);
            println!("{n}: folds {:?} queries {:?} rates {:?}", c.folds, c.queries, c.log_inv_rates);
        }
        return;
    }
    let n: usize = std::env::var("N").ok().and_then(|v| v.parse().ok()).unwrap_or(28);
    let sparse: usize = std::env::var("SPARSE")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(4096);
    let reps: usize = std::env::var("REPS").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
    let patterns = std::env::var("PATTERN").unwrap_or_else(|_| "D".repeat(64));
    let d = n - pcs_claim::LANE_FOLD;
    let lane = 1usize << d;
    for pattern in patterns.split(',') {
        assert_eq!(pattern.len(), 64, "one letter a lane");
        let mut times = Vec::new();
        for rep in 0..reps {
            let mut words = vec![F64::ZERO; 1 << n];
            let mut state = 0x9e37_79b9_7f4a_7c15u64 ^ rep as u64;
            let mut next = || {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                F64(state)
            };
            for (l, c) in pattern.chars().enumerate() {
                let block = &mut words[l * lane..(l + 1) * lane];
                match c {
                    'D' => block.iter_mut().for_each(|w| *w = next()),
                    'Z' => {}
                    'S' => {
                        for q in 0..4 {
                            block[q * lane / 4..q * lane / 4 + sparse.min(lane / 4)]
                                .iter_mut()
                                .for_each(|w| *w = next())
                        }
                    }
                    'H' => {
                        block[lane / 2..].iter_mut().for_each(|w| *w = next());
                        block[..sparse].iter_mut().for_each(|w| *w = next());
                    }
                    _ => panic!("D, Z, S or H"),
                }
            }
            let mut rng = StdRng::seed_from_u64(rep as u64);
            let point: Vec<F192> = (0..n).map(|_| rng.random::<F192>()).collect();
            let t0 = Instant::now();
            let committed = pcs_claim::lean_pcs::commit(words, false);
            let t1 = Instant::now();
            let claim = committed.claim_at(point);
            let proof = committed.open_once(&claim);
            let t2 = Instant::now();
            assert!(pcs_claim::lean_pcs::verify_claim(&claim, &proof).is_ok());
            times.push(((t1 - t0).as_secs_f64(), (t2 - t1).as_secs_f64()));
        }
        times.sort_by(|a, b| (a.0 + a.1).partial_cmp(&(b.0 + b.1)).unwrap());
        let (c, o) = times[times.len() / 2];
        println!("n {n} {pattern}: commit {c:.3} s, open {o:.3} s, total {:.3} s", c + o);
    }
}
