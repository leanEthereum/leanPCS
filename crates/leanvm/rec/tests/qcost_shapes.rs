// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! A measurement for `notes/x6h-qcost.md` (not a test of anything): leanPCS's commitment and openings on stacks of π2's
//! shapes filled with random words, for the layouts of `Q` and `W` the note compares (today's, `PI2_QTOP=k`'s, and `A` in
//! `W`'s stack, which is not built).
//!
//! `LEANVM_NUM_THREADS=8 cargo test --release -p leanvm_rec --test qcost_shapes -- --ignored --nocapture`.
#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

use primitives::field::{F64, F192};
use std::time::Instant;

fn words(slots: &[bool], n: usize, seed: u64) -> Vec<F64> {
    let mut out = vec![F64::ZERO; slots.len() * n];
    parallel::chunks_mut(&mut out, 1 << 14, |i, c| {
        let slot = (i << 14) / n;
        if slots[slot] {
            let mut s = seed ^ (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
            for x in c.iter_mut() {
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                *x = F64(s);
            }
        }
    });
    out
}

fn point(vars: usize, seed: u64) -> Vec<F192> {
    let mut s = seed | 1;
    let mut next = || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        s
    };
    (0..vars).map(|_| F192::new(next(), next(), next())).collect()
}

/// A stack of `slots` (true: random words, false: zero) of `2^log_n` words at `vars` variables: its commitment (in
/// `parts`, no codeword kept) and `openings` openings, timed; the median of `repeat`.
fn run(name: &str, slots: &[bool], log_n: usize, vars: usize, parts: usize, openings: usize) -> f64 {
    let n = 1usize << log_n;
    let repeat = 3;
    let (mut commits, mut opens) = (vec![], vec![]);
    for r in 0..repeat {
        let w = words(slots, n, 0x1234 + r as u64);
        let clock = Instant::now();
        let committed = pcs_claim::lean_pcs::commit_leading_in_parts(w, vars, parts);
        commits.push(clock.elapsed().as_secs_f64());
        let claims: Vec<_> = (0..openings).map(|k| committed.claim_at(point(vars, 77 + k as u64))).collect();
        let clock = Instant::now();
        for claim in &claims[1..] {
            std::hint::black_box(pcs_claim::lean_pcs::open(&committed, claim));
        }
        std::hint::black_box(pcs_claim::lean_pcs::open_owned(committed, &claims[0]));
        opens.push(clock.elapsed().as_secs_f64());
    }
    commits.sort_by(f64::total_cmp);
    opens.sort_by(f64::total_cmp);
    let (c, o) = (commits[repeat / 2], opens[repeat / 2]);
    println!("{name:44} commit {c:.3} s, {openings} opening(s) {o:.3} s, sum {:.3} s", c + o);
    c + o
}

#[test]
#[ignore]
fn model() {
    let _threads = pcs_claim::threads_from_env();
    parallel::init();
    const T: bool = true;
    const F: bool = false;
    for (variant, m) in [("2.a", 24usize), ("2.b", 23)] {
        let w_claims = if m == 23 { 2 } else { 1 };
        println!("== {variant}, N = 2^{m}");
        // Today: W (N words, m variables), Q (H, q's two digits, G zero: 11 leading slots of 16).
        let base = run("W today", &[T], m, m, 1, w_claims)
            + run("Q today (9N in 16 slots)", &[T, T, T, F, T, T, T, F, T, T, T], m, m + 4, 2, 1);
        // PI2_QTOP=k: Q in eight slots, seven held, two openings.
        let k = run("W today", &[T], m, m, 1, w_claims)
            + run("Q, PI2_QTOP=k (7N in 8 slots, 2 claims)", &[T; 7], m, m + 3, 2, 2);
        // A in W's stack: W' (2N words, m + 1 variables), Q (H, q_0: 6 slots of 8), one opening.
        let w2 = run(
            "W with A (2N, one variable more)",
            &[T, T],
            m,
            m + 1,
            1,
            2,
        ) + run("Q without A (6N in 8 slots, 1 claim)", &[T; 6], m, m + 3, 2, 1);
        println!("{variant}: today {base:.3} s; PI2_QTOP=k {k:.3} s ({:+.3}); A in W {w2:.3} s ({:+.3})", k - base, w2 - base);
    }
}
