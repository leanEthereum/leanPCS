//! A commitment from a first lane, on leanPCS's own trees (SHAKE256-320), at every rate: with its zero and sparse lanes
//! told or found, its codeword kept or rebuilt, in parts, its words owned or lent, the commitment and the openings are
//! the dense ones of the zero-extended table, which `lean_pcs_verifier` accepts. [Added here: crates/upstream/README.md.]

use lean_pcs_verifier::{PcsClaim, verify_at_rate};
use primitives::field::{F64, F192};
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::E;

use crate::{
    CommitOptions, LaneShape, commit_at_rate, commit_leading_at_rate, commit_leading_lent, open, open_claim_parts,
    open_many,
};

/// A sparse lane: `len` words from `offset` in every `2^log_period`.
fn run(log_period: u32, offset: usize, len: usize) -> LaneShape {
    LaneShape::Sparse {
        log_period,
        offset,
        len,
    }
}

/// The shapes of `lanes` held lanes in layout `layout`.
fn shapes_of(layout: usize, lanes: usize, log_rows: usize) -> Vec<LaneShape> {
    let p = (log_rows as u32).min(9);
    (0..lanes)
        .map(|l| match layout {
            0 => LaneShape::Dense,
            1 => [
                LaneShape::Dense,
                LaneShape::Zero,
                run(3, l % 8, 1),
                run(p, (37 * l) % (1 << p), 2 + l % 7),
            ][l % 4],
            // Zero lanes first (half of them), then dense and sparse, the last zero.
            2 if l < lanes / 2 || l + 1 == lanes => LaneShape::Zero,
            2 => [run(1, 0, 1), LaneShape::Dense, run(p, l, 3)][l % 3],
            // π2's `Q`: slots of four lanes, the fourth and the eighth zero.
            3 if l / 4 == 3 || l / 4 == 7 => LaneShape::Zero,
            3 => LaneShape::Dense,
            // Every lane zero.
            _ => LaneShape::Zero,
        })
        .collect()
}

/// The lanes `first..first + lanes` of a table of `2^n` words in layout `layout`, committed every way.
fn case(n: usize, rate: usize, first: usize, lanes: usize, layout: usize) {
    let log_rows = n - 6;
    let lane = 1usize << log_rows;
    let shapes = shapes_of(layout, lanes, log_rows);
    let mut rng = StdRng::seed_from_u64(((n * 5 + rate) * 64 + first) as u64 * 4096 + (lanes * 8 + layout) as u64);
    let held: Vec<F64> = (0..lanes * lane)
        .map(|i| {
            if shapes[i / lane].allows(i % lane) {
                F64(rng.random::<u64>() | 1)
            } else {
                F64::ZERO
            }
        })
        .collect();
    let mut table = vec![F64::ZERO; first * lane];
    table.extend_from_slice(&held);
    table.resize(1 << n, F64::ZERO);
    let points: Vec<Vec<E>> = (0..2)
        .map(|_| (0..n).map(|_| E::from(rng.random::<F192>())).collect())
        .collect();
    let full = commit_at_rate(table, rate);
    let want: Vec<(PcsClaim, Vec<u8>)> = open_many(&full, &points);
    let context = format!("n {n}, rate {rate}, lanes {first}.., {lanes}, layout {layout}");
    for (claim, proof) in &want {
        assert_eq!(verify_at_rate(claim, rate, proof), Ok(()), "{context}");
    }
    for (told, keep_codeword, parts) in [
        (false, true, 1),
        (true, true, 1),
        (true, false, 1),
        (false, false, 2),
        (true, false, 1 << 10),
    ] {
        let context = format!("{context}, told {told}, keep {keep_codeword}, {parts} parts");
        let options = CommitOptions {
            shapes: if told { &shapes } else { &[] },
            keep_codeword,
            parts,
            first_lane: first,
            ..CommitOptions::default()
        };
        let committed = commit_leading_at_rate(held.clone(), n, rate, &options);
        assert_eq!(committed.commitment(), full.commitment(), "{context}");
        assert_eq!(open_many(&committed, &points), want, "{context}");
        assert_eq!(open(&committed, &points[1]), want[1], "{context}");
        assert_eq!(open(committed, &points[0]), want[0], "{context}");
        // The same lanes from lane 0, the zeros before them written out and told.
        let mut from_zero = vec![F64::ZERO; first * lane];
        from_zero.extend_from_slice(&held);
        let mut all = vec![LaneShape::Zero; first];
        all.extend_from_slice(&shapes);
        let options = CommitOptions {
            shapes: if told { &all } else { &[] },
            first_lane: 0,
            ..options
        };
        let committed = commit_leading_at_rate(from_zero.clone(), n, rate, &options);
        assert_eq!(committed.commitment(), full.commitment(), "{context}: from lane 0");
        assert_eq!(open_many(&committed, &points), want, "{context}: from lane 0");
        if rate == 1 && !keep_codeword {
            let options = CommitOptions {
                shapes: if told { &shapes } else { &[] },
                first_lane: first,
                ..options
            };
            let oracle = commit_leading_lent(&held, n, &options);
            assert_eq!(oracle.commitment(), full.commitment(), "{context}: lent");
            assert_eq!(
                open_claim_parts(&oracle, &held, &want[1].0),
                want[1].1,
                "{context}: lent"
            );
        }
    }
}

#[rustfmt::skip]
const LANES: [(usize, usize); 24] = [
    (0, 1), (0, 5), (0, 17), (0, 34), (0, 47), (0, 51), (0, 63), (0, 64),
    (1, 1), (3, 5), (7, 9), (8, 8), (16, 1), (17, 17), (17, 47), (20, 44),
    (33, 1), (34, 30), (34, 17), (50, 14), (51, 13), (52, 5), (63, 1), (5, 30),
];

/// The sweep at `2^n` words: every rate, the first lanes and lane counts of `lanes`.
fn sweep(n: usize, lanes: &[(usize, usize)]) {
    for rate in 1..=4 {
        for &(first, lanes) in lanes {
            for layout in 0..5 {
                // The larger rates on fewer layouts.
                if rate > 1 && layout % 2 == 1 && (first + lanes) % 3 != 0 {
                    continue;
                }
                case(n, rate, first, lanes, layout);
            }
        }
    }
}

/// Every rate, a few first lanes and lane counts around the SHAKE256 block (17 lanes): π2's layout at each rate, the
/// dense and the mixed one at leanPCS's.
#[test]
fn a_first_lane_at_every_rate() {
    for (first, lanes) in [(3, 5), (17, 17), (20, 44), (63, 1)] {
        for rate in 1..=4 {
            for layout in [0, 1, 3] {
                if rate == 1 || layout == 3 {
                    case(16, rate, first, lanes, layout);
                }
            }
        }
    }
}

/// Every first lane and lane count of [`LANES`], an uncut and a cut tree; then larger tables: the plans that read the
/// lanes through a stage, rebuild rows and encode in parts.
#[test]
#[ignore = "minutes: cargo test --release -p lean_pcs_prover -- --ignored a_first_lane_at_larger_sizes"]
fn a_first_lane_at_larger_sizes() {
    sweep(16, &LANES);
    sweep(17, &LANES);
    for n in [19usize, 21, 23] {
        for rate in [1usize, 2] {
            for (first, lanes) in [
                (0usize, 37usize),
                (3, 5),
                (17, 47),
                (20, 44),
                (34, 17),
                (51, 13),
                (63, 1),
            ] {
                for layout in [0usize, 2, 3] {
                    if rate > 1 && (layout != 3 || n > 21) {
                        continue;
                    }
                    case(n, rate, first, lanes, layout);
                }
            }
        }
    }
}
