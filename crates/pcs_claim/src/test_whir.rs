// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Test-only: leanPCS's WHIR as the tests of the masked
// layouts read it, on leanVM's own prover crates (`pcs`, its encode and `open_oracle`) and verifier
// (`verifier::verify_whir`). The tree hash is leanPCS's, `pcs::merkle::Shake256_320`.
//! What the tests of [`crate::mask`] and [`crate::lean_pcs`] need of a WHIR opening besides its bytes: the codeword's
//! rows at chosen positions ([`encoded_rows`]), and an opening at coins that depend on no root ([`run_opening`]), with
//! everything it shows ([`Opening`]: every scalar, every Merkle opening's rows and sibling digests, the fold
//! challenges and the query positions), read back by leanVM's verifier on a recording tree.

use std::borrow::Cow;
use std::cell::RefCell;

use fiat_shamir_prover::ProverState;
use leanvm_verifier::{E, K, Transcript, Tree, VerifierError, eq_eval, verify_whir};
use pcs::merkle::Shake256_320;
use pcs::stack_open::{StackClaim, open_oracle, project_claims};
use pcs::whir::{CommitOptions, ProverData, commit_oracle_with};
use primitives::field::{F64, F192};

use crate::lean_pcs::{DIGEST_BYTES, config};
use crate::{LANE_FOLD, LOG_INV_RATE, evaluate};

/// `eq(point, x)` for every `x` of `point.len()` bits, bit 0 first.
pub(crate) fn eq_table(point: &[F192]) -> Vec<F192> {
    let mut out = vec![F192::ONE];
    for &r in point {
        let len = out.len();
        out.resize(2 * len, F192::ZERO);
        for i in 0..len {
            let high = out[i] * r;
            out[i + len] = high;
            out[i] += high;
        }
    }
    out
}

/// `eq(point, bits of x)`, bit 0 first.
pub(crate) fn eq_bits(point: &[F192], x: usize) -> F192 {
    point.iter().enumerate().fold(F192::ONE, |w, (j, &p)| {
        w * if (x >> j) & 1 == 1 { p } else { F192::ONE + p }
    })
}

/// The rows at `positions` (in that order, repeats allowed) of the leanPCS codeword of the `2^n` words `table` (lanes
/// of `2^(n-6)` words, lane-major), each as an opening shows it: its `64` words, lane 0 first. By leanVM's encode
/// (`pcs::ntt::AdditiveNttF64::encode_interleaved_in_place` of the row-major message), whole: for small tables.
pub(crate) fn encoded_rows(table: &[F64], n: usize, positions: &[usize]) -> Vec<Vec<F64>> {
    assert_eq!(table.len(), 1 << n);
    let lanes = 1usize << LANE_FOLD;
    let log_rows = n - LANE_FOLD;
    let mut data = vec![F64::ZERO; table.len() << LOG_INV_RATE];
    for l in 0..lanes {
        for r in 0..1usize << log_rows {
            data[r * lanes + l] = table[(l << log_rows) | r];
        }
    }
    pcs::ntt::AdditiveNttF64::standard(log_rows + LOG_INV_RATE).encode_interleaved_in_place(&mut data, lanes, LOG_INV_RATE);
    positions
        .iter()
        .map(|&q| data[q * lanes..(q + 1) * lanes].to_vec())
        .collect()
}

/// One Merkle opening as an opening shows it: its positions as drawn, its rows (distinct positions, ascending), the
/// sibling digests it sends.
pub(crate) type MerkleOpening = (Vec<usize>, Vec<Vec<F64>>, Vec<[u8; DIGEST_BYTES]>);

thread_local! {
    static OPENED: RefCell<Vec<MerkleOpening>> = const { RefCell::new(Vec::new()) };
}

/// A tree that checks nothing and records what each opening reads (a replay of the proof's layout, as
/// `Transcript::open_merkle` reads it: the rows at the distinct positions, ascending, then each sibling no path gives,
/// bottom level first, left to right, all from the back). Its hashes are zero, so a checked transcript accepts it.
struct Recorder;

impl Tree for Recorder {
    type Root = ();

    fn next_root(&mut self, transcript: &mut Transcript) -> Result<(), VerifierError> {
        transcript.next_scalars(2).map(drop)
    }

    fn open(
        &mut self,
        transcript: &mut Transcript,
        _root: (),
        height: usize,
        queries: &[u64],
        leaf_words: usize,
    ) -> Result<Vec<Vec<K>>, VerifierError> {
        let zero = [0u8; DIGEST_BYTES];
        let opening =
            transcript.open_merkle::<_, DIGEST_BYTES>(zero, height, queries, leaf_words, |_| zero, |_, _| zero)?;
        let mut known: Vec<u64> = queries.to_vec();
        known.sort_unstable();
        known.dedup();
        let paths = opening.paths(&known);
        let by_position: Vec<(u64, Vec<K>)> = paths.iter().map(|path| (path.leaf_index, path.leaf.clone())).collect();
        let mut siblings = Vec::new();
        for level in 0..height {
            for &i in &known {
                if known.binary_search(&(i ^ 1)).is_err() {
                    let path = paths.iter().find(|path| path.leaf_index >> level == i).unwrap();
                    siblings.push(path.siblings[level]);
                }
            }
            known = known.iter().map(|i| i >> 1).collect();
            known.dedup();
        }
        OPENED.with(|o| {
            o.borrow_mut().push((
                queries.iter().map(|&q| q as usize).collect(),
                by_position.iter().map(|(_, row)| row.iter().map(|w| F64(w.0)).collect()).collect(),
                siblings,
            ))
        });
        Ok(queries
            .iter()
            .map(|q| by_position[by_position.binary_search_by_key(q, |(p, _)| *p).unwrap()].1.clone())
            .collect())
    }
}

/// Everything an opening shows, read back from its bytes.
pub(crate) struct Opening {
    /// The fold challenges, level 0's first.
    pub folds: Vec<F192>,
    /// Every scalar the proof carries, in order: the messages, the deeper roots' halves, the grinds' nonces.
    pub scalars: Vec<F192>,
    /// Each level's Merkle opening, level 0's first.
    pub opens: Vec<MerkleOpening>,
}

/// leanPCS's opening of `eq(point, ·)` on the `2^n` words `table`, by leanVM's prover (`pcs::stack_open::open_oracle`),
/// its transcript seeded by `seed` alone (not by a claim, which would hold the root): two tables whose openings send
/// the same messages are opened at the same coins. Read back by leanVM's verifier on a recording tree, which checks no
/// Merkle path.
pub(crate) fn run_opening(table: &[F64], n: usize, point: &[F192], seed: u64) -> Opening {
    let config = config(n);
    let data: ProverData<DIGEST_BYTES, Shake256_320> =
        commit_oracle_with(table, n, LOG_INV_RATE, &CommitOptions::default());
    let at = |p: &[F192], value| StackClaim::Point {
        offset: 0,
        low_point: p.to_vec(),
        value,
    };
    let projections = project_claims(table, data.shapes(), &config, &[at(point, F192::ZERO)]);
    let (iv, public_input) = ([seed, 1, 2, 3], [0u64; 4]);
    let v = evaluate(table, point);
    let mut ps = ProverState::new(iv, public_input);
    open_oracle(
        &mut ps,
        &config,
        data,
        Cow::Borrowed(table),
        at(point, v),
        Some(&projections[0]),
        Some(1 << 26),
    )
    .expect("a grind finds a nonce");
    let proof = ps.into_proof();

    let digest = |words: [u64; 4]| {
        let mut bytes = [0u8; 32];
        for (k, w) in words.iter().enumerate() {
            bytes[8 * k..8 * k + 8].copy_from_slice(&w.to_le_bytes());
        }
        leanvm_verifier::Digest(bytes)
    };
    let mut tr = Transcript::new(&proof, digest(iv), digest(public_input), true);
    let point_e: Vec<E> = point.iter().map(|&x| x.into()).collect();
    // A checked transcript gives the weight the terminal point: the folds, then the last sumcheck's challenges, with the
    // folds of level 0 (the lane variables) moved last.
    let terminal = RefCell::new(Vec::new());
    let weight = |x: &[E]| {
        terminal.replace(x.to_vec());
        eq_eval(&point_e, x)
    };
    OPENED.with(|o| o.borrow_mut().clear());
    verify_whir(&mut tr, &mut Recorder, &config, 1 << LANE_FOLD, E::from(v), (), &weight)
        .expect("the replay reads the whole opening");
    let read = tr.finish().expect("the replay reads the whole opening");
    let terminal = terminal.into_inner();
    let (in_lane, fold_count) = (terminal.len() - config.folds[0], config.folds.iter().sum());
    let folds = [&terminal[in_lane..], &terminal[..in_lane]].concat();
    Opening {
        folds: folds.into_iter().take(fold_count).map(F192::from).collect(),
        scalars: read.scalars.into_iter().map(F192::from).collect(),
        opens: OPENED.with(|o| std::mem::take(&mut *o.borrow_mut())),
    }
}
