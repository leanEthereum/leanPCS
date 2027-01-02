// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! One WHIR circuit for a box of stack logs and rates. The stock opening of each class satisfies it with the stock
//! folds. A changed byte in each unit that the class switches, a wrong target and the hints of another class are
//! rejected.

use fiat_shamir_prover::ProverState;
use leanvm_rec_1::circuit::Circuit;
use leanvm_verifier::{
    Digest, E, K, QUERY_GRINDING_BITS, Transcript, Tree, VerifierError, WhirConfig, derive_config, eq_eval,
};
use leanvm_verifier_circuit::Opening;
use leanvm_verifier_circuit::builder::{Val, Word, record};
use leanvm_verifier_circuit::class::OneHot;
use leanvm_verifier_circuit::whir::Ladder;
use leanvm_verifier_circuit::{multilinear, transcript, whir};
use pcs::stack_open::{StackClaim, open_oracle, project_claims};
use primitives::field::{F64, F192};
use rand::{RngCore, SeedableRng, rngs::StdRng};
use std::ops::RangeInclusive;
use std::slice::from_ref;

/// Three levels below 20 and four at 20 and 21, final residuals of 8, 16, 32, 4 and 8 scalars, 223 to 56 queries at
/// level 0.
const STACK: RangeInclusive<usize> = 17..=21;
const RATES: RangeInclusive<usize> = 1..=4;

/// Each stack log at rate 1/2, and others of the box at the other rates.
const CLASSES: [(usize, usize); 9] = [
    (17, 1),
    (18, 1),
    (19, 1),
    (20, 1),
    (21, 1),
    (18, 2),
    (19, 3),
    (17, 4),
    (20, 4),
];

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

fn lanes(n: usize) -> usize {
    30 + n
}

struct Proof {
    n: usize,
    rate: usize,
    point: Vec<E>,
    target: E,
    bytes: Vec<u8>,
}

/// The stock opening of a random table of `lanes(n)` lanes at a random point.
fn prove((n, rate): (usize, usize)) -> Proof {
    let config = derive_config(n, rate).unwrap();
    let mut rng = StdRng::seed_from_u64((n * 8 + rate) as u64);
    let table: Vec<F64> = (0..lanes(n) << (n - 6)).map(|_| F64(rng.next_u64())).collect();
    let (commitment, data) = pcs::whir::commit(&table, n, rate);
    let point: Vec<E> = (0..n).map(|i| E::new(rng.next_u64(), i as u64, 7)).collect();
    let mut values: Vec<E> = table.iter().map(|w| E::from(K(w.0))).collect();
    values.resize(1 << n, E::ZERO);
    for &p in &point {
        values = (values.as_chunks::<2>().0.iter())
            .map(|&[a, b]| a + p * (a + b))
            .collect();
    }
    let claim = StackClaim::Point {
        offset: 0,
        low_point: point.iter().copied().map(F192::from).collect(),
        value: values[0].into(),
    };
    let projections = project_claims(&table, data.shapes(), &config, from_ref(&claim));
    let mut ps = ProverState::new([0; 4], [n as u64, 0, 0, 0]);
    ps.add_root(&commitment.root);
    open_oracle(&mut ps, &config, data, table, claim, Some(&projections[0][..]), None).unwrap();
    Proof {
        n,
        rate,
        point,
        target: values[0],
        bytes: ps.into_proof(),
    }
}

fn native(proof: &Proof, bytes: &[u8], target: E) -> Result<Vec<E>, VerifierError> {
    let mut input = [0; 32];
    input[..8].copy_from_slice(&(proof.n as u64).to_le_bytes());
    let transcript = || Transcript::new(bytes, Digest([0; 32]), Digest(input), true);
    let mut t = transcript();
    let root = t.next_digest()?;
    let config = derive_config(proof.n, proof.rate)?;
    let basis = |x: &[E]| eq_eval(&proof.point, x);
    leanvm_verifier::verify_whir(&mut t, &mut KeccakTree, &config, lanes(proof.n), target, root, &basis)?;
    t.finish()?;
    folds(transcript(), &config)
}

/// Runs the circuit of the box on `bytes` with the hints of the class `(n, rate)`. Returns the circuit, the folds,
/// whether the cursors meet and whether the witness satisfies the circuit.
fn circuit(proof: &Proof, (n, rate): (usize, usize), bytes: &[u8], target: E) -> (Circuit, Vec<E>, bool, bool) {
    let one_hot = |range: &RangeInclusive<usize>, value: usize| OneHot::new(*range.start(), *range.end(), value);
    let ((folds, read), circuit, witness) = record(|| {
        let mut t = transcript::Transcript::new(bytes, [0; 32], [proof.n as u64, 0, 0, 0].map(Word::free));
        let point: Vec<Val> = (0..*STACK.end())
            .map(|i| Val::free(proof.point.get(i).copied().unwrap_or(E::ZERO)))
            .collect();
        let configs = (STACK.map(|n| RATES.map(|rate| derive_config(n, rate).unwrap()).collect())).collect();
        let lanes = OneHot::new(lanes(*STACK.start()), lanes(*STACK.end()), lanes(n));
        let opening = Opening {
            root: t.next_digest(),
            ladder: Ladder::new(one_hot(&STACK, n), one_hot(&RATES, rate), lanes, configs),
            target: Val::free(target),
            basis: Box::new(move |x| multilinear::eq_eval(&point, x)),
        };
        let folds = whir::verify_whir(&mut t, &opening)
            .into_iter()
            .map(Val::value)
            .collect();
        (folds, t.finish())
    });
    let satisfied = circuit.check(&witness, &[]).is_ok();
    (circuit, folds, read.is_ok(), satisfied)
}

/// The proof with one byte changed in each unit of each level, in the residual, the last grind, the final sumcheck and
/// a leaf, and with a wrong target.
fn tampered(proof: &Proof) -> Vec<(String, Vec<u8>, E)> {
    let config = derive_config(proof.n, proof.rate).unwrap();
    let mu = proof.n - config.folds.iter().sum::<usize>();
    // A fold round reads 48 bytes, the next root, the OOD value and the grind nonce 80, a residual scalar 24.
    let mut at = 32;
    let mut offsets = vec![("root".to_string(), 0)];
    for (level, &fold) in config.folds.iter().enumerate() {
        at += 48 * fold;
        offsets.push((format!("fold {level}"), at - 48));
        if level + 1 < config.folds.len() {
            offsets.extend(
                [("next root", at), ("OOD value", at + 32), ("nonce", at + 56)]
                    .map(|(name, at)| (format!("{name} {level}"), at)),
            );
            at += 80;
        }
    }
    let nonce = at + (24 << mu);
    offsets.extend(
        [
            ("residual", at),
            ("last nonce", nonce),
            ("sumcheck", nonce + 24 + 48 * (mu - 1)),
            ("leaf", proof.bytes.len() - 8),
        ]
        .map(|(name, at)| (name.to_string(), at)),
    );
    let mut cases: Vec<_> = (offsets.into_iter())
        .map(|(name, at)| {
            let mut bytes = proof.bytes.clone();
            bytes[at] ^= 1;
            (name, bytes, proof.target)
        })
        .collect();
    cases.push(("target".to_string(), proof.bytes.clone(), proof.target + E::ONE));
    cases
}

#[test]
fn a_box_of_stack_logs_and_rates_has_one_whir_circuit() {
    let proofs: Vec<Proof> = CLASSES.into_iter().map(prove).collect();
    let class = |proof: &Proof| (proof.n, proof.rate);
    let mut reference = None;
    for proof in &proofs {
        let stock = native(proof, &proof.bytes, proof.target).unwrap();
        let (recorded, folds, read, satisfied) = circuit(proof, class(proof), &proof.bytes, proof.target);
        assert!(read && satisfied, "{:?}", class(proof));
        let (folds, inactive) = folds.split_at(stock.len());
        assert!(
            folds == stock && inactive.iter().all(|&fold| fold == E::ZERO),
            "{:?}",
            class(proof)
        );
        assert!(
            &recorded == reference.get_or_insert_with(|| recorded.clone()),
            "{:?}",
            class(proof)
        );
    }
    let find = |at: (usize, usize)| {
        proofs
            .iter()
            .find(|proof| class(proof) == at)
            .expect("a proof of the class")
    };
    for proof in [find((17, 1)), find((17, 4)), find((21, 1))] {
        for (name, bytes, target) in tampered(proof) {
            assert!(native(proof, &bytes, target).is_err(), "{:?} {name}", class(proof));
            let (_, _, read, satisfied) = circuit(proof, class(proof), &bytes, target);
            assert!(!(read && satisfied), "{:?} {name}", class(proof));
        }
    }
    // A proof read with the hints of another stack log or another rate of the box.
    for (proof, hints) in [
        ((19, 1), (20, 1)),
        ((21, 1), (20, 1)),
        ((20, 4), (20, 3)),
        ((17, 4), (17, 1)),
    ] {
        let (_, _, read, satisfied) = circuit(find(proof), hints, &find(proof).bytes, find(proof).target);
        assert!(!(read && satisfied), "{proof:?} at {hints:?}");
    }
}
