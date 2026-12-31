//! The level-0 leaf's order. [Added here: crates/upstream/README.md.] An integration test: `pcs` is built without
//! `cfg(test)`, whose checks of every opened row against the folded polynomial make large sizes slow.
//!
//! Both kinds of leaves (leanPCS's, every lane; leanVM's, the lanes up to the last committed one) in Keccak-256 trees,
//! at every rate, from a first lane, with zero and sparse lanes told, a codeword kept or rebuilt, in parts: the root
//! and the opening are those of the dense commitment of the zero-extended table, and `verifier::verify_whir` accepts
//! them with the leaf's lane count and no other.

use std::borrow::Cow;

use fiat_shamir_prover::ProverState;
use primitives::field::{F64, F192};
use primitives::multilinear::{eq_table, mle_eval_par};
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::{Digest, E, K, Transcript, Tree, VerifierError, derive_config, eq_eval, verify_whir};

use pcs::{
    CommitOptions, LaneShape, Oracle, PointOpening, ProverData, StackClaim, commit_oracle, open_points, project_claims,
};

const IV: [u64; 4] = [11, 22, 33, 44];
const PI: [u64; 4] = [5, 6, 7, 8];

/// leanVM's tree, as `verifier`'s private `KeccakTree` is.
struct Keccak;

impl Tree for Keccak {
    type Root = Digest;

    fn next_root(transcript: &mut Transcript) -> Result<Digest, VerifierError> {
        transcript.next_digest()
    }

    fn open(
        transcript: &mut Transcript,
        root: Digest,
        height: usize,
        queries: &[u64],
        leaf_words: usize,
    ) -> Result<Vec<Vec<K>>, VerifierError> {
        transcript.merkle(root, height, queries, leaf_words)
    }
}

/// The root and the opening at `point` (a point of the whole stack) of `msg`, committed with `options`.
fn prove(
    msg: &[F64],
    log_n: usize,
    rate: usize,
    options: &CommitOptions<'_>,
    point: &[F192],
    value: F192,
) -> ([u8; 32], Vec<u8>) {
    let config = derive_config(log_n, rate).unwrap();
    let data: ProverData = commit_oracle(msg, log_n, rate, options);
    let root = data.root();
    let claim = |value| StackClaim::Point {
        offset: 0,
        low_point: point.to_vec(),
        value,
    };
    let projections = project_claims(msg, data.shapes(), &config, &[claim(F192::ZERO)]);
    let mut openings = [PointOpening {
        ps: ProverState::new(IV, PI),
        claims: vec![claim(value)],
        scalars: vec![F192::ONE],
        projections: projections.iter().map(|p| &p[..]).collect(),
    }];
    open_points(&config, Oracle::Owned(data), Cow::Borrowed(msg), None, &mut openings).unwrap();
    let [opening] = openings;
    (root, opening.ps.into_proof())
}

fn check(
    log_n: usize,
    rate: usize,
    lanes: usize,
    root: [u8; 32],
    point: &[F192],
    value: F192,
    proof: &[u8],
) -> Result<(), VerifierError> {
    let config = derive_config(log_n, rate)?;
    let digest = |words: [u64; 4]| {
        let mut bytes = [0u8; 32];
        for (k, w) in words.iter().enumerate() {
            bytes[8 * k..8 * k + 8].copy_from_slice(&w.to_le_bytes());
        }
        Digest(bytes)
    };
    let mut transcript = Transcript::new(proof, digest(IV), digest(PI), true);
    let point: Vec<E> = point.iter().map(|&x| x.into()).collect();
    let weight = |x: &[E]| eq_eval(&point, x);
    verify_whir::<Keccak>(&mut transcript, &config, lanes, E::from(value), Digest(root), &weight)?;
    transcript.finish().map(drop)
}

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
            // Every lane zero.
            _ => LaneShape::Zero,
        })
        .collect()
}

/// One case: every way of committing the lanes `first..first + lanes` gives the dense reference's root and proof, for
/// both kinds of leaves, and the verifier accepts each with its leaf's lane count alone.
fn case(log_n: usize, rate: usize, first: usize, lanes: usize, layout: usize) {
    let log_rows = log_n - 6;
    let lane = 1usize << log_rows;
    let shapes = shapes_of(layout, lanes, log_rows);
    let mut rng = StdRng::seed_from_u64(((log_n * 5 + rate) * 64 + first) as u64 * 4096 + (lanes * 8 + layout) as u64);
    let held: Vec<F64> = (0..lanes * lane)
        .map(|i| {
            if shapes[i / lane].allows(i % lane) {
                F64(rng.random::<u64>() | 1)
            } else {
                F64::ZERO
            }
        })
        .collect();
    let (start, used) = (first * lane, (first + lanes) * lane);
    let mut table = vec![F64::ZERO; start];
    table.extend_from_slice(&held);
    table.resize(1 << log_n, F64::ZERO);
    let point: Vec<F192> = (0..log_n).map(|_| rng.random()).collect();
    let value = mle_eval_par(&table, &point);
    assert_eq!(
        value,
        table
            .iter()
            .zip(eq_table(&point))
            .map(|(&w, e)| e.mul_base(w))
            .sum::<F192>()
    );
    let context = format!("log_n {log_n}, rate {rate}, lanes {first}.., {lanes}, layout {layout}");
    let dense = |whole_leaves| CommitOptions {
        whole_leaves,
        ..CommitOptions::default()
    };
    // The references: the dense commitment of the whole table (a leaf of 64 words), and of the table up to its last
    // committed lane with leanVM's leaves (a leaf of `first + lanes` words).
    let whole = prove(&table, log_n, rate, &dense(true), &point, value);
    let short = prove(&table[..used], log_n, rate, &dense(false), &point, value);
    assert_eq!(
        check(log_n, rate, 64, whole.0, &point, value, &whole.1),
        Ok(()),
        "{context}"
    );
    assert_eq!(
        check(log_n, rate, first + lanes, short.0, &point, value, &short.1),
        Ok(()),
        "{context}"
    );
    if first + lanes < 64 {
        assert_ne!(whole.0, short.0, "{context}: the two kinds of leaves");
        // A verifier told another lane count rejects.
        assert!(
            check(log_n, rate, 64, short.0, &point, value, &short.1).is_err(),
            "{context}"
        );
        assert!(
            check(log_n, rate, first + lanes, whole.0, &point, value, &whole.1).is_err(),
            "{context}"
        );
        assert!(
            check(log_n, rate, first + lanes + 1, short.0, &point, value, &short.1).is_err(),
            "{context}"
        );
    } else {
        assert_eq!(whole, short, "{context}: every lane committed");
    }
    if first + lanes > 1 {
        assert!(
            check(log_n, rate, first + lanes - 1, short.0, &point, value, &short.1).is_err(),
            "{context}"
        );
    }
    // The whole table with leanVM's leaves is the whole leaf.
    assert_eq!(
        prove(&table, log_n, rate, &dense(false), &point, value),
        whole,
        "{context}"
    );
    for (told, keep_codeword, parts) in [
        (false, true, 1),
        (true, true, 1),
        (true, false, 1),
        (false, false, 2),
        (true, false, 1 << 10),
    ] {
        for whole_leaves in [true, false] {
            let want = if whole_leaves { &whole } else { &short };
            let context = format!("{context}, told {told}, keep {keep_codeword}, {parts} parts, whole {whole_leaves}");
            let options = CommitOptions {
                shapes: if told { &shapes } else { &[] },
                keep_codeword,
                parts,
                first_lane: first,
                whole_leaves,
            };
            assert_eq!(&prove(&held, log_n, rate, &options, &point, value), want, "{context}");
            // From lane 0, the zeros before the first lane written out and told (or not).
            let mut from_zero = vec![F64::ZERO; start];
            from_zero.extend_from_slice(&held);
            let mut all_shapes = vec![LaneShape::Zero; first];
            all_shapes.extend_from_slice(&shapes);
            let options = CommitOptions {
                shapes: if told { &all_shapes } else { &[] },
                first_lane: 0,
                ..options
            };
            assert_eq!(
                &prove(&from_zero, log_n, rate, &options, &point, value),
                want,
                "{context}: from lane 0"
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

/// The sweep at `2^log_n` words: every rate, the first lanes and lane counts of `lanes`.
fn sweep(log_n: usize, lanes: &[(usize, usize)]) {
    for rate in 1..=4 {
        for &(first, lanes) in lanes {
            for layout in 0..4 {
                // The larger rates on fewer layouts.
                if rate > 1 && layout % 2 == 1 && (first + lanes) % 3 != 0 {
                    continue;
                }
                case(log_n, rate, first, lanes, layout);
            }
        }
    }
}

/// Every rate, a few first lanes and lane counts around a Keccak-256 block (17 lanes) and the row's vector (8 lanes).
#[test]
fn both_leaves_in_every_shape() {
    sweep(
        16,
        &[(0, 5), (0, 64), (3, 5), (17, 17), (20, 44), (34, 30), (51, 13), (63, 1)],
    );
}

/// Every first lane and lane count of [`LANES`] at `2^16` and `2^17` (an uncut and a cut tree at rate 1/2); then larger
/// tables: the plans that read the lanes through a stage, rebuild rows and encode in parts.
#[test]
#[ignore = "minutes: cargo test --release -p pcs --test leaf_order -- --ignored"]
fn both_leaves_at_larger_sizes() {
    sweep(16, &LANES);
    sweep(17, &LANES);
    for log_n in [19usize, 21, 23] {
        for rate in [1usize, 2, 4] {
            for &(first, lanes) in &[
                (0usize, 37usize),
                (3, 5),
                (17, 47),
                (20, 44),
                (34, 17),
                (51, 13),
                (63, 1),
            ] {
                for layout in [0usize, 1, 2] {
                    if (rate > 1 || log_n > 21) && layout == 1 {
                        continue;
                    }
                    case(log_n, rate, first, lanes, layout);
                }
            }
        }
    }
}

/// Every word of an opened level-0 leaf is bound: a flipped bit in any of the first leaf's words is rejected, for both
/// kinds of leaves, and so is a leaf whose words are moved by one lane or reversed.
#[test]
fn a_changed_leaf_is_rejected() {
    let (log_n, rate, first, lanes) = (17usize, 1usize, 20usize, 23usize);
    let lane = 1usize << (log_n - 6);
    let mut rng = StdRng::seed_from_u64(77);
    let held: Vec<F64> = (0..lanes * lane).map(|_| rng.random()).collect();
    let mut table = vec![F64::ZERO; first * lane];
    table.extend_from_slice(&held);
    table.resize(1 << log_n, F64::ZERO);
    let point: Vec<F192> = (0..log_n).map(|_| rng.random()).collect();
    let value = mle_eval_par(&table, &point);
    for whole_leaves in [true, false] {
        let leaf = if whole_leaves { 64 } else { first + lanes };
        let options = CommitOptions {
            first_lane: first,
            whole_leaves,
            ..CommitOptions::default()
        };
        let (root, proof) = prove(&held, log_n, rate, &options, &point, value);
        assert_eq!(check(log_n, rate, leaf, root, &point, value, &proof), Ok(()));
        // The first leaf read is the proof's last `8 * leaf` bytes: lane 0 first.
        let at = proof.len() - 8 * leaf;
        let words: Vec<u64> = proof[at..]
            .chunks(8)
            .map(|w| u64::from_le_bytes(w.try_into().unwrap()))
            .collect();
        assert!(words[..first].iter().all(|&w| w == 0), "the lanes before the first");
        assert!(words[first..first + lanes].iter().all(|&w| w != 0), "the held lanes");
        assert!(
            words[first + lanes..].iter().all(|&w| w == 0),
            "the lanes past the last"
        );
        for w in 0..leaf {
            let mut changed = proof.clone();
            changed[at + 8 * w] ^= 1;
            assert_eq!(
                check(log_n, rate, leaf, root, &point, value, &changed),
                Err(VerifierError::MerkleRootMismatch),
                "word {w}, whole {whole_leaves}"
            );
        }
        let with = |words: Vec<u64>| {
            let mut changed = proof[..at].to_vec();
            changed.extend(words.iter().flat_map(|w| w.to_le_bytes()));
            check(log_n, rate, leaf, root, &point, value, &changed)
        };
        let mut reversed = words.clone();
        reversed.reverse();
        assert!(with(reversed).is_err(), "a reversed leaf");
        let mut rotated = words.clone();
        rotated.rotate_left(1);
        assert!(with(rotated).is_err(), "a rotated leaf");
        assert_eq!(with(words), Ok(()));
    }
}
