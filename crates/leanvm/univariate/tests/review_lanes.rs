// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Written by the adversarial review of the leaf's order
// (2026-12-30): a measurement, not a check of correctness.
//! The lanes π1's stacks commit, and what the leaf's order costs their trees: a leaf lists its lanes from lane 0, so
//! the zero lanes a stack leaves out are at its END and are hashed with every leaf, where they led it and their whole
//! SHAKE256 blocks (17 lanes) were absorbed once for all leaves.
//!
//! `cargo test --release -p leanvm_univariate --test review_lanes -- --nocapture`

use leanvm_statement::shapes::WORKLOADS;
use leanvm_univariate::Shape;
use leanvm_univariate::verifier::layouts;

#[test]
fn review_the_lanes_pi1s_stacks_commit() {
    let mut shapes: Vec<(String, leanvm_statement::Shape)> = WORKLOADS
        .iter()
        .map(|w| (format!("xmss {}", w.xmss), w.shape))
        .collect();
    // The benchmark's shape (`keccak8_rec4.txt`: `shape 16 18 2630 3289 2066 3112 1095 1122`).
    shapes.push((
        "xmss 8".into(),
        leanvm_statement::Shape {
            log_memory: 16,
            table_rows: [2630, 3289, 2066, 3112, 1095, 1122],
            bytecode_len: WORKLOADS[0].shape.bytecode_len,
        },
    ));
    for (name, shape) in shapes {
        for (commitment, layout) in layouts(&Shape::of(&shape)) {
            let lane = 1u64 << (layout.vars - 6);
            let lanes = layout.words().div_ceil(lane).max(1);
            // Keccak-f permutations a leaf: 512 bytes and the padding, less the whole blocks of zeros shared.
            let now = 4;
            let before = 4 - (64 - lanes) / 17;
            println!(
                "{name}: {commitment:?} 2^{} words, {lanes} lanes committed, {} zero lanes left out: a leaf's \
                 permutations {before} before (zeros first, whole blocks shared), {now} now (zeros last)",
                layout.vars,
                64 - lanes
            );
        }
    }
}
