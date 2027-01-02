// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! Stock PCS openings against the native verifier and the fixed circuit.

use fiat_shamir_prover::ProverState;
use leanvm_rec_1::circuit::{Circuit, Violation};
use leanvm_verifier::{
    Digest, E, K, QUERY_GRINDING_BITS, Read, Transcript, Tree, VerifierError, WhirConfig, derive_config, eq_eval,
};
use leanvm_verifier_circuit::Opening;
use leanvm_verifier_circuit::builder::{Val, Word, record};
use leanvm_verifier_circuit::class::OneHot;
use leanvm_verifier_circuit::whir::Ladder;
use leanvm_verifier_circuit::{multilinear, transcript, whir};
use pcs::stack_open::{StackClaim, open_oracle, project_claims};
use primitives::field::{F64, F192};
use rand::{RngCore, SeedableRng, rngs::StdRng};
use std::collections::BTreeSet;
use std::slice::from_ref;

struct KeccakTree;

impl Tree for KeccakTree {
    type Root = Digest;

    fn next_root(&mut self, t: &mut Transcript) -> Result<Digest, VerifierError> {
        t.next_digest()
    }

    fn open(
        &mut self,
        t: &mut Transcript,
        root: Digest,
        height: usize,
        q: &[u64],
        leaf: usize,
    ) -> Result<Vec<Vec<K>>, VerifierError> {
        t.merkle(root, height, q, leaf)
    }
}

/// The fold challenges of the WHIR opening on `config` in `t`, by a replay of the front cursor. The openings sit at the
/// back.
fn folds(mut t: Transcript, config: &WhirConfig) -> Result<Vec<E>, VerifierError> {
    t.next_digest()?;
    let mut folds = Vec::new();
    for (level, (&fold, &rate)) in config.folds.iter().zip(&config.log_inv_rates).enumerate() {
        for _ in 0..fold {
            t.next_scalars(2)?;
            t.grind_check(config.fold_grinding_bits[level])?;
            folds.push(t.sample());
        }
        if level + 1 < config.folds.len() {
            // The next root, the OOD point and value, the grind, the queries and lambda.
            let mu = config.log_n - folds.len();
            t.next_digest()?;
            t.samples(mu);
            t.next_scalar()?;
            t.grind_check(QUERY_GRINDING_BITS)?;
            t.samples(config.queries[level].div_ceil(192 / (mu + rate)) + 1);
        }
    }
    Ok(folds)
}

struct Fixture {
    n: usize,
    lanes: usize,
    point: Vec<E>,
    target: E,
    seed: u64,
    bytes: Vec<u8>,
}

fn fixture(n: usize, seed: u64) -> Fixture {
    let cfg = derive_config(n, 1).unwrap();
    let lanes = if n == 16 { 43 } else { 64 };
    let mut rng = StdRng::seed_from_u64(seed);
    let table: Vec<F64> = (0..lanes << (n - 6)).map(|_| F64(rng.next_u64())).collect();
    let (commitment, data) = pcs::whir::commit(&table, n, 1);
    let point: Vec<_> = (0..n).map(|i| E::new(1 + seed, i as u64, 7)).collect();
    let mut values: Vec<_> = table.iter().map(|w| E::from(K(w.0))).collect();
    values.resize(1 << n, E::ZERO);
    for &p in &point {
        for j in 0..values.len() / 2 {
            values[j] = values[2 * j] + p * (values[2 * j] + values[2 * j + 1]);
        }
        values.truncate(values.len() / 2);
    }
    let target = values[0];
    let claim = StackClaim::Point {
        offset: 0,
        low_point: point.iter().copied().map(F192::from).collect(),
        value: target.into(),
    };
    let projections = project_claims(&table, data.shapes(), &cfg, from_ref(&claim));
    let mut ps = ProverState::new([0; 4], [seed, 0, 0, 0]);
    ps.add_root(&commitment.root);
    open_oracle(&mut ps, &cfg, data, table, claim, Some(&projections[0][..]), None).unwrap();
    Fixture {
        n,
        lanes,
        point,
        target,
        seed,
        bytes: ps.into_proof(),
    }
}

impl Fixture {
    fn native(&self, bytes: &[u8], target: E) -> Result<(Vec<E>, Read), VerifierError> {
        let mut input = [0; 32];
        input[..8].copy_from_slice(&self.seed.to_le_bytes());
        let transcript = || Transcript::new(bytes, Digest([0; 32]), Digest(input), true);
        let config = derive_config(self.n, 1)?;
        let mut t = transcript();
        let root = t.next_digest()?;
        leanvm_verifier::verify_whir(&mut t, &mut KeccakTree, &config, self.lanes, target, root, &|x| {
            eq_eval(&self.point, x)
        })?;
        let read = t.finish()?;
        Ok((folds(transcript(), &config)?, read))
    }

    fn witness(&self, bytes: &[u8], target: E) -> (Circuit, Vec<u64>, Vec<E>, Result<(), VerifierError>) {
        let ((folds, read), c, w) = record(|| {
            let input = [self.seed, 0, 0, 0].map(Word::free);
            let mut t = transcript::Transcript::new(bytes, [0; 32], input);
            let point: Vec<_> = self.point.iter().copied().map(Val::free).collect();
            let size = |value: usize| OneHot::new(value, value, value);
            let opening = Opening {
                root: t.next_digest(),
                ladder: Ladder::new(
                    size(self.n),
                    size(1),
                    size(self.lanes),
                    vec![vec![derive_config(self.n, 1).unwrap()]],
                ),
                target: Val::free(target),
                basis: Box::new(move |x| multilinear::eq_eval(&point, x)),
            };
            let folds = whir::verify_whir(&mut t, &opening)
                .into_iter()
                .map(Val::value)
                .collect();
            (folds, t.finish())
        });
        (c, w, folds, read)
    }

    fn circuit(&self, bytes: &[u8], target: E) -> (Circuit, Vec<E>, Result<(), VerifierError>, Result<(), Violation>) {
        let (c, w, folds, read) = self.witness(bytes, target);
        let checked = c.check(&w, &[]);
        (c, folds, read, checked)
    }
}

#[test]
fn stock_openings_have_one_circuit_per_shape() {
    for n in [16, 17] {
        let mut reference = None;
        let (mut duplicates, mut shared_siblings) = (0, 0);
        for seed in 0..4 {
            let proof = fixture(n, seed);
            let (expected, native) = proof.native(&proof.bytes, proof.target).unwrap();
            let (c, folds, read, checked) = proof.circuit(&proof.bytes, proof.target);
            assert_eq!((read, checked, folds), (Ok(()), Ok(()), expected));
            for level in native.openings {
                let positions: BTreeSet<_> = level.iter().map(|p| p.leaf_index).collect();
                duplicates += level.len() - positions.len();
                shared_siblings += positions.iter().filter(|p| positions.contains(&(*p ^ 1))).count();
            }
            assert_eq!(&c, reference.get_or_insert_with(|| c.clone()));
        }
        assert!(
            duplicates > 0 && shared_siblings > 0,
            "{n}: {duplicates}, {shared_siblings}"
        );
    }
}

#[test]
fn tampered_openings_are_rejected() {
    let proof = fixture(16, 7);
    let (_, read) = proof.native(&proof.bytes, proof.target).unwrap();
    let (circuit, mut witness, _, consumed) = proof.witness(&proof.bytes, proof.target);
    assert_eq!((consumed, circuit.check(&witness, &[])), (Ok(()), Ok(())));
    let taken_level = circuit.shuffles[0].to[0][1][2] as usize;
    witness[taken_level] ^= 1;
    assert!(circuit.check(&witness, &[]).is_err());
    let cfg = derive_config(proof.n, 1).unwrap();
    let unique: BTreeSet<_> = read.openings[0].iter().map(|p| p.leaf_index).collect();
    let first_sibling = proof.bytes.len() - unique.len() * proof.lanes * 8 - 32;
    let first_root = 32 + cfg.folds[0] * 48;
    let first_nonce = first_root + 32 + 24;
    let mut residual = 32;
    for (i, &fold) in cfg.folds.iter().enumerate() {
        residual += 48 * fold;
        if i + 1 < cfg.folds.len() {
            residual += 32 + 24 + 24;
        }
    }
    let mu = proof.n - cfg.folds.iter().sum::<usize>();
    let terminal = residual + (24 << mu) + 24 + (mu - 1) * 48;
    for (label, offset) in [
        ("leaf", proof.bytes.len() - 8),
        ("sibling", first_sibling),
        ("root", 0),
        ("next root", first_root),
        ("nonce", first_nonce),
        ("fold coefficient", 32),
        ("residual", residual),
        ("terminal coefficient", terminal),
    ] {
        let mut bytes = proof.bytes.clone();
        bytes[offset] ^= 1;
        assert!(proof.native(&bytes, proof.target).is_err(), "{label}");
        let (_, _, consumed, checked) = proof.circuit(&bytes, proof.target);
        assert!(checked.is_err(), "{label}: {consumed:?}");
    }
    let wrong = proof.target + E::ONE;
    assert_eq!(
        proof.native(&proof.bytes, wrong).unwrap_err(),
        VerifierError::WhirTerminal
    );
    let (_, _, consumed, checked) = proof.circuit(&proof.bytes, wrong);
    assert!(consumed.is_ok() && checked.is_err());
    let front = terminal + 48;
    let mut extra = proof.bytes.clone();
    extra.insert(front, 0);
    let mut short = proof.bytes.clone();
    short.remove(front - 1);
    for (bytes, error) in [
        (extra, VerifierError::ProofNotConsumed),
        (short, VerifierError::ProofExhausted),
    ] {
        assert_eq!(proof.circuit(&bytes, proof.target).2, Err(error));
        assert!(proof.native(&bytes, proof.target).is_err());
    }
}

/// The terminal weight is zero. Both residuals have valid grinds and paths, so only the row check distinguishes them.
#[test]
fn final_rows_bind_the_residual() {
    use fiat_shamir_prover::merkle::{hash_pair, hash_words, open};
    use leanvm_verifier::{RS_DOMAIN_INITIAL_REDUCTION_FACTOR, SUBSEQUENT_FOLDING_FACTOR};

    let config = || {
        WhirConfig::new(
            8,
            1,
            RS_DOMAIN_INITIAL_REDUCTION_FACTOR,
            SUBSEQUENT_FOLDING_FACTOR,
            &[9],
            vec![3],
        )
        .unwrap()
    };
    let zero = F192::ZERO;
    let mut levels = vec![hash_words([0])];
    for h in 0..3 {
        levels.push(hash_pair(&levels[h], &levels[h]));
    }
    for residual in [zero, F192::ONE] {
        let mut ps = ProverState::new([0; 4], [0; 4]);
        ps.add_root(&levels[3]);
        for _ in 0..6 {
            ps.add_scalars(&[zero; 2]);
            ps.grind(3).unwrap();
            ps.sample();
        }
        ps.add_scalars(&[residual, zero, zero, zero]);
        ps.grind(QUERY_GRINDING_BITS).unwrap();
        let word = ps.sample().to_limbs()[0];
        let positions: Vec<_> = (0..9).map(|i| ((word >> (3 * i)) & 7) as usize).collect();
        ps.add_merkle_opening(open(8, &positions, |h, _| levels[h], |_| [0]));
        for _ in 0..2 {
            ps.add_scalars(&[zero; 2]);
            ps.sample();
        }
        let bytes = ps.into_proof();
        let mut native = Transcript::new(&bytes, Digest([0; 32]), Digest([0; 32]), true);
        let root = native.next_digest().unwrap();
        let result =
            leanvm_verifier::verify_whir(&mut native, &mut KeccakTree, &config(), 1, E::ZERO, root, &|_| E::ZERO);
        assert_eq!(
            result,
            if residual == zero {
                Ok(())
            } else {
                Err(VerifierError::WhirFinalQuery)
            }
        );
        let (read, c, w) = record(|| {
            let mut t = transcript::Transcript::new(&bytes, [0; 32], [Word::constant(0); 4]);
            let size = |value: usize| OneHot::new(value, value, value);
            let opening = Opening {
                root: t.next_digest(),
                ladder: Ladder::new(size(8), size(1), size(1), vec![vec![config()]]),
                target: Val::ZERO,
                basis: Box::new(|_| Val::ZERO),
            };
            whir::verify_whir(&mut t, &opening);
            t.finish()
        });
        assert!(read.is_ok());
        assert_eq!(c.check(&w, &[]).is_ok(), residual == zero);
    }
}
