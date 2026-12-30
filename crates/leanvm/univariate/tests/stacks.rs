// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! π1's stacks against leanPCS's sizes and the lanes they fill, at every workload (docs/pi1.md).
//!
//! `cargo test --release -p leanvm_univariate --test stacks -- --nocapture`

mod vectors;

use leanvm_statement::shapes::WORKLOADS;
use leanvm_univariate::Shape;
use leanvm_univariate::claims::Commitment;
use leanvm_univariate::verifier::layouts;

/// π1's stacks against leanPCS's: `q_flock` is `2^11` words a permutation (one Keccak-f block a `SHA3` row), so the
/// largest, `C1`, is `2^25` words at 32 signatures, `2^27` at 128, `2^28` at 400 and `2^30` at 1,000 (138,266
/// permutations, `2^29` words of `q_flock` alone): every stack of every workload is within leanPCS's `2^16` to `2^32`
/// words, and at least `2^23` (the setup's), above π1's floor (leanPCS's least, `2^16`), which then makes no real
/// stack larger.
#[test]
fn stacks_against_lean_pcs() {
    use pcs_claim::lean_pcs::{MAX_VARIABLES, MIN_VARIABLES};
    for workload in &WORKLOADS {
        let shape = Shape::of(&workload.shape);
        let all = layouts(&shape);
        let vars: Vec<usize> = all.iter().map(|(_, l)| l.vars).collect();
        let largest = all
            .iter()
            .filter(|(c, _)| *c != Commitment::Setup)
            .map(|(_, l)| l.vars)
            .max()
            .expect("stacks");
        println!(
            "xmss {}: stacks 2^{vars:?}, the largest proof stack 2^{largest}",
            workload.xmss
        );
        assert!(
            vars.iter()
                .all(|&v| (MIN_VARIABLES..=MAX_VARIABLES).contains(&v) && v >= 23),
            "xmss {}: {vars:?}",
            workload.xmss
        );
        let want = match workload.xmss {
            32 => 25,
            128 => 27,
            400 => 28,
            1000 => 30,
            other => panic!("a workload of {other} signatures"),
        };
        assert_eq!(largest, want, "xmss {}", workload.xmss);
    }
}

/// The lanes of leanPCS's 64 each stack fills (`C1`, `C2`, the setup: its words are its leading lanes), at every
/// workload and at the benchmark's 8 signatures (`keccak8_rec4.txt`'s shape). A leaf lists its lanes from lane 0, so
/// the zeros of the lanes after them end it and are hashed with every leaf (4 Keccak-f a leaf); 17 lanes of zeros
/// heading it are a whole SHAKE256 block, absorbed once for all leaves (`pcs_claim::lean_pcs::Options::first_lane`,
/// π2's `Q`; AGENTS.md, "Remaining").
#[test]
fn lanes_the_stacks_fill() {
    let shapes = WORKLOADS
        .iter()
        .map(|w| (w.xmss, Shape::of(&w.shape)))
        .chain([(8, vectors::committed("keccak8_rec4").shape)]);
    for (xmss, shape) in shapes {
        let lanes: Vec<u64> = layouts(&shape)
            .iter()
            .map(|(_, l)| l.words().div_ceil(1 << (l.vars - pcs_claim::LANE_FOLD)))
            .collect();
        println!("xmss {xmss}: lanes {lanes:?} of 64");
        let want = match xmss {
            8 => [40, 63, 33],
            32 => [38, 34, 34],
            128 => [37, 41, 40],
            400 => [40, 37, 64],
            1000 => [37, 41, 48],
            other => panic!("a workload of {other} signatures"),
        };
        assert_eq!(lanes, want, "xmss {xmss}");
    }
}
