// Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Test-only: leanPCS's WHIR as the tests of the masked
// layouts read it, on leanVM's own prover crates (`pcs`, its encode and `open_points`) and verifier
// (`verifier::verify_whir`), in place of this repository's former WHIR prover (`crates/whir`, removed). The tree hash
// is `lean_pcs_prover`'s (`ShakeTree` there, private), copied.
//! What the tests of [`crate::mask`] and [`crate::lean_pcs`] need of a WHIR opening besides its bytes: the codeword's
//! rows at chosen positions ([`encoded_rows`]), and an opening at coins that depend on no root ([`run_opening`]), with
//! everything it shows ([`Opening`]: every scalar, every Merkle opening's rows and sibling digests, the fold
//! challenges and the query positions), read back by leanVM's verifier on a recording tree.

use std::borrow::Cow;
use std::cell::RefCell;
use std::mem::MaybeUninit;

use fiat_shamir_prover::ProverState;
use leanvm_verifier::{E, K, Transcript, Tree, VerifierError, eq_eval, verify_whir};
use pcs::{CommitOptions, PointOpening, ProverData, StackClaim, TreeHash, commit_oracle, open_points, project_claims};
use primitives::field::{F64, F192};
use primitives::hash::{STATE_LANES, shake256_hash_many_from_state_uninit};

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

/// The rows at `positions` (in that order, repeats allowed) of the leanPCS codeword of the `2^n` words `table` (lanes of
/// `2^(n-6)` words, lane-major), each as an opening shows it: its `64` words, the last lane first. By leanVM's encode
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
        .map(|&q| data[q * lanes..(q + 1) * lanes].iter().rev().copied().collect())
        .collect()
}

/// leanPCS's trees, of SHAKE256-320 (`lean_pcs_prover`'s `ShakeTree`).
struct ShakeTree;

// SAFETY: `shake256_hash_many_from_state_uninit` writes every byte of `out`, or panics on inputs of the wrong length.
unsafe impl TreeHash<DIGEST_BYTES> for ShakeTree {
    fn hash_many(data: &[u8], len: usize, state: &[u64; STATE_LANES], out: &mut [MaybeUninit<u8>]) {
        shake256_hash_many_from_state_uninit(data, len, state, out, DIGEST_BYTES);
    }

    fn add_root(ps: &mut ProverState, root: &[u8; DIGEST_BYTES]) {
        let [w0, w1, w2, w3, w4] = lean_pcs_verifier::Digest(*root).words();
        ps.add_scalars(&[F192::new(w0, w1, w2), F192::new(w3, w4, 0)]);
    }
}

/// One Merkle opening as an opening shows it: its positions as drawn, its rows (distinct positions, ascending), the
/// sibling digests it sends.
pub(crate) type MerkleOpening = (Vec<usize>, Vec<Vec<F64>>, Vec<[u8; DIGEST_BYTES]>);

thread_local! {
    static OPENED: RefCell<Vec<MerkleOpening>> = const { RefCell::new(Vec::new()) };
}

/// A tree that checks nothing and records what each opening reads (a replay of the proof's layout, as
/// `lean_pcs_verifier`'s tree reads it: the rows at the distinct positions, ascending, then each sibling no path gives,
/// bottom level first, left to right, all from the back).
struct Recorder;

impl Tree for Recorder {
    type Root = ();

    fn next_root(transcript: &mut Transcript) -> Result<(), VerifierError> {
        transcript.next_scalars(2).map(drop)
    }

    fn open(
        transcript: &mut Transcript,
        _root: (),
        height: usize,
        queries: &[u64],
        row_words: usize,
        leaf_words: usize,
    ) -> Result<Vec<Vec<K>>, VerifierError> {
        let mut known: Vec<u64> = queries.to_vec();
        known.sort_unstable();
        known.dedup();
        let mut rows = Vec::with_capacity(known.len());
        for _ in &known {
            let bytes = transcript.back(8 * row_words)?;
            rows.push(bytes.chunks(8).map(|w| K(u64::from_le_bytes(w.try_into().unwrap()))).collect::<Vec<K>>());
        }
        let by_position: Vec<(u64, Vec<K>)> = known.iter().copied().zip(rows).collect();
        let mut siblings = Vec::new();
        for _ in 0..height {
            for &i in &known {
                if known.binary_search(&(i ^ 1)).is_err() {
                    siblings.push(transcript.back(DIGEST_BYTES)?.try_into().unwrap());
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
        let leaf = |row: &[K]| [vec![K(0); leaf_words - row_words], row.to_vec()].concat();
        Ok(queries
            .iter()
            .map(|q| leaf(&by_position[by_position.binary_search_by_key(q, |(p, _)| *p).unwrap()].1))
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

/// leanPCS's opening of `eq(point, ·) + ε eq(z, ·)` on the `2^n` words `table`, `ε` its transcript's first challenge,
/// by leanVM's prover (`pcs::open_points`), its transcript seeded by `seed` alone (not by a claim, which would hold the
/// root): two tables whose openings send the same messages are opened at the same coins. Read back by leanVM's
/// verifier on a recording tree, nothing checked.
pub(crate) fn run_opening(table: &[F64], n: usize, point: &[F192], z: &[F192], seed: u64) -> Opening {
    let config = config(n);
    let data: ProverData<DIGEST_BYTES, ShakeTree> = commit_oracle(table, n, LOG_INV_RATE, &CommitOptions::default());
    let at = |p: &[F192], value| StackClaim::Point {
        offset: 0,
        low_point: p.to_vec(),
        value,
    };
    let projections = project_claims(table, &config, &[at(point, F192::ZERO), at(z, F192::ZERO)]);
    let (iv, public_input) = ([seed, 1, 2, 3], [0u64; 4]);
    let mut ps = ProverState::new(iv, public_input);
    let eps = ps.sample();
    let (v, vz) = (evaluate(table, point), evaluate(table, z));
    let mut openings = [PointOpening {
        ps,
        claims: vec![at(point, v), at(z, vz)],
        scalars: vec![F192::ONE, eps],
        projections: projections.iter().map(|p| &p[..]).collect(),
    }];
    open_points(&config, pcs::Oracle::Owned(data), Cow::Borrowed(table), 1 << LANE_FOLD, Some(1 << 26), &mut openings)
        .expect("a grind finds a nonce");
    let [opening] = openings;
    let proof = opening.ps.into_proof();

    let digest = |words: [u64; 4]| {
        let mut bytes = [0u8; 32];
        for (k, w) in words.iter().enumerate() {
            bytes[8 * k..8 * k + 8].copy_from_slice(&w.to_le_bytes());
        }
        leanvm_verifier::Digest(bytes)
    };
    let mut tr = Transcript::new(&proof, digest(iv), digest(public_input), false);
    let eps = tr.sample();
    let (point_e, z_e): (Vec<E>, Vec<E>) = (point.iter().map(|&x| x.into()).collect(), z.iter().map(|&x| x.into()).collect());
    let weight = |x: &[E]| eq_eval(&point_e, x) + eps * eq_eval(&z_e, x);
    OPENED.with(|o| o.borrow_mut().clear());
    let folds = verify_whir::<Recorder>(&mut tr, &config, 1 << LANE_FOLD, E::from(v) + eps * E::from(vz), (), &weight)
        .expect("the replay reads the whole opening");
    let read = tr.finish().expect("the replay reads the whole opening");
    Opening {
        folds: folds.into_iter().map(F192::from).collect(),
        scalars: read.scalars.into_iter().map(F192::from).collect(),
        opens: OPENED.with(|o| std::mem::take(&mut *o.borrow_mut())),
    }
}
