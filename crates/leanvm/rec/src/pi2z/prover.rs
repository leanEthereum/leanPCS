// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The sumcheck π2's prover (`docs/pi2z.md`; the verifier: [`super::verifier`]):
//!
//! 1. `W` (the witness, `2^m` words) committed; `α, γ`;
//! 2. every position's push `P` and the helper `H = W / (α + id) + P / (α + σ)` (one batched inversion), committed as
//!    three limbs; `τ, λ`;
//! 3. the sumcheck of `g = eq(ϱ, ·)(H A S + W S + A P) + λ H` (`ϱ_j = τ^{2^j}`): the role variables on the tables
//!    (`P` a table), then the row variables, the pushes as the rows' formulas of their cells, mixed by the
//!    multilinear indicators of the rows' kinds where a fold mixes rows of two kinds ([`Kinds`]);
//! 4. the row's cells at the point and `σ(ρ)`; `ρ'`; the three claims, one opening each.

use std::time::Instant;

use leanvm_statement::field::E;
use leanvm_statement::transcript::{ChainWriter, Checks, Iv, squares};
use pcs_claim::lean_pcs::{Committed, PcsClaim, Root as Hash};
use primitives::field::{F64, F192};
use quotient::domain::point;

use super::verifier::{ROLE_DEGREE, ROW_DEGREE, ZSpec};
use crate::pi2::circuit::{Circuit, Formula, NONE, Read, gamma_powers};
use crate::pi2::prover::{Openings, PublicValue, public_scalars};
use crate::pi2::verifier::{Pi2Stack, Reduced, Spec, claim, public_input_of, seed, verify};

/// The setup: `σ`'s table, the push tags `ω_{σ(i)}` (`2^m` words), committed.
pub struct Setup {
    oracle: pcs_claim::Oracle,
    words: Vec<F64>,
}

impl Setup {
    pub fn new(circuit: &Circuit) -> Self {
        let z = ZSpec::of(circuit);
        let words: Vec<F64> = parallel::map_collect(circuit.n(), |i| point(circuit.sigma[i] as usize));
        let (oracle, words) = pcs_claim::lean_pcs::commit_leading(words, z.stack_vars()[2], false).into_parts();
        Self { oracle, words }
    }

    pub fn root(&self) -> Hash {
        self.oracle.root
    }

    pub fn ood(&self) -> F192 {
        self.oracle.ood
    }

    /// `σ`'s table.
    pub fn words(&self) -> &[F64] {
        &self.words
    }

    pub fn open(&self, claim: &PcsClaim) -> pcs_claim::lean_pcs::Proof {
        self.oracle.open(&self.words, claim)
    }
}

/// Every element inverted (nonzero), in runs of 4096 by one inversion each.
fn invert(values: &mut [F192]) {
    parallel::chunks_mut(values, 1 << 12, |_, chunk| {
        let mut prefix = Vec::with_capacity(chunk.len());
        let mut acc = F192::ONE;
        for &x in chunk.iter() {
            prefix.push(acc);
            acc *= x;
        }
        let mut inv = acc.inv();
        for (x, before) in chunk.iter_mut().zip(prefix).rev() {
            let next = inv * *x;
            *x = inv * before;
            inv = next;
        }
    });
}

/// A proof: the stream, the roots (`W`'s, `H`'s), the commitments the openings need, the verifier's reduction.
pub struct Proved {
    pub stream: Vec<u8>,
    pub roots: [Hash; 2],
    pub witness: Committed,
    pub helper: Committed,
    pub reduced: Reduced<E>,
    pub timings: Vec<(&'static str, f64)>,
}

fn x_of(t: usize) -> F192 {
    F192::new(t as u64, 0, 0)
}

/// The monomial coefficients of the polynomial of degree `< xs.len()` through `(xs[i], ys[i])`.
fn coefficients(xs: &[F192], ys: &[F192]) -> Vec<F192> {
    let n = xs.len();
    let mut out = vec![F192::ZERO; n];
    for i in 0..n {
        // `Π_{j ≠ i} (X + x_j)`, then scaled.
        let mut basis = vec![F192::ONE];
        let mut denominator = F192::ONE;
        for j in (0..n).filter(|&j| j != i) {
            let mut next = vec![F192::ZERO; basis.len() + 1];
            for (k, &b) in basis.iter().enumerate() {
                next[k] += b * xs[j];
                next[k + 1] += b;
            }
            basis = next;
            denominator *= xs[i] + xs[j];
        }
        let scale = ys[i] * denominator.inv();
        for (o, b) in out.iter_mut().zip(basis) {
            *o += scale * b;
        }
    }
    out
}

/// A round's values at `x = 0, …, degree` (`x_of`), summed over the pairs of the tables' entries, `g` of the
/// columns' values at `x`.
fn round_values<const C: usize>(cols: [&[F192]; C], degree: usize, g: impl Fn(&[F192; C]) -> F192 + Sync) -> Vec<F192> {
    let half = cols[0].len() / 2;
    parallel::fold_reduce(
        half,
        || vec![F192::ZERO; degree + 1],
        |acc, j| {
            for (t, slot) in acc.iter_mut().enumerate() {
                let x = x_of(t);
                let vals: [F192; C] = std::array::from_fn(|c| {
                    let (lo, hi) = (cols[c][2 * j], cols[c][2 * j + 1]);
                    lo + x * (lo + hi)
                });
                *slot += g(&vals);
            }
        },
        |mut a, b| {
            a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
            a
        },
    )
}

/// The table's lowest variable bound to `x`.
fn fold(table: &mut Vec<F192>, x: F192) {
    let half = table.len() / 2;
    let next: Vec<F192> = parallel::map_collect(half, |j| {
        let (lo, hi) = (table[2 * j], table[2 * j + 1]);
        lo + x * (lo + hi)
    });
    *table = next;
}

/// Sends a round's coefficients (`c_0, c_2, …`: the verifier makes `c_1` from the claim), draws its challenge.
fn send_round(writer: &mut ChainWriter, values: &[F192], claim: &mut F192) -> F192 {
    let xs: Vec<F192> = (0..values.len()).map(x_of).collect();
    debug_assert_eq!(values[0] + values[1], *claim, "the round's sum is the claim");
    let c = coefficients(&xs, values);
    writer.send(E::from(c[0]));
    c[2..].iter().for_each(|&x| writer.send(E::from(x)));
    let x = F192::from(writer.sample());
    *claim = c.iter().rev().fold(F192::ZERO, |acc, &k| acc * x + k);
    x
}

/// The rows' kinds: a kind is a row's formula of each role (or none), and `Q_T(c) = Σ_k eq(ρ_k, k)(F_{T_k}(c) + c_k)`
/// its weighed pushes; each entry of the folded row tables holds its kinds' multilinear indicators (one kind of
/// weight one, unless a fold mixed rows of two kinds).
struct Kinds {
    /// Per kind, its roles' formulas `(role, formula)`.
    roles: Vec<Vec<(usize, usize)>>,
    /// Per entry, its kinds and their weights.
    mix: Vec<Vec<(u32, F192)>>,
}

impl Kinds {
    fn new(circuit: &Circuit) -> Self {
        let (width, rows) = (circuit.width(), circuit.rows());
        let pair_of = circuit.pair_of();
        let mut index: std::collections::HashMap<Vec<u32>, u32> = Default::default();
        let mut roles = Vec::new();
        let mut mix = Vec::with_capacity(rows);
        for y in 0..rows {
            let key: Vec<u32> = (0..width)
                .map(|k| match pair_of[(y << circuit.log_row) + k] {
                    NONE => NONE,
                    p => circuit.pairs[p as usize].formula as u32,
                })
                .collect();
            if key.iter().all(|&f| f == NONE) {
                mix.push(Vec::new());
                continue;
            }
            let kind = *index.entry(key.clone()).or_insert_with(|| {
                roles.push(
                    key.iter()
                        .enumerate()
                        .filter(|&(_, &f)| f != NONE)
                        .map(|(k, &f)| (k, f as usize))
                        .collect(),
                );
                (roles.len() - 1) as u32
            });
            mix.push(vec![(kind, F192::ONE)]);
        }
        Self { roles, mix }
    }

    /// Entries `2u`, `2u + 1` at `x`: their kinds' weights.
    fn at(&self, u: usize, x: F192) -> Vec<(u32, F192)> {
        let mut out: Vec<(u32, F192)> = self.mix[2 * u].iter().map(|&(t, w)| (t, w + x * w)).collect();
        for &(t, w) in &self.mix[2 * u + 1] {
            match out.iter_mut().find(|(s, _)| *s == t) {
                Some((_, v)) => *v += x * w,
                None => out.push((t, x * w)),
            }
        }
        out
    }

    fn fold(&mut self, x: F192) {
        let next: Vec<Vec<(u32, F192)>> = parallel::map_collect(self.mix.len() / 2, |u| self.at(u, x));
        self.mix = next;
    }
}

/// `Q_T(c)` for every kind: its roles' pushes weighed by `eq(ρ_k, ·)`.
fn kind_value(kinds: &Kinds, kind: u32, formulas: &[Formula], eqk: &[F192], cells: &[F192], gammas: &[F192]) -> F192 {
    kinds.roles[kind as usize].iter().fold(F192::ZERO, |acc, &(k, f)| {
        acc + eqk[k] * (formulas[f].eval(&|c| cells[c], gammas) + cells[k])
    })
}

/// Prove that `w` satisfies `circuit` with the public data `values` under the resolved claim `claim`. With `check`,
/// panics unless it does; else the proof is made as for a witness (the tests' false statements).
#[allow(clippy::too_many_arguments)]
pub fn prove(
    circuit: &Circuit,
    spec: &Spec,
    setup: &Setup,
    iv: &Iv,
    claim: &[u8],
    values: &[PublicValue],
    w: &[F64],
    check: bool,
) -> Proved {
    let z = spec.sumcheck.as_deref().expect("the sumcheck π2's spec");
    let (m, r, n) = (circuit.log_n, circuit.log_row, circuit.n());
    let width = 1usize << r;
    assert_eq!(w.len(), n);
    let mut timings = vec![];
    let mut clock = Instant::now();
    let mut lap = |name: &'static str, timings: &mut Vec<(&'static str, f64)>| {
        timings.push((name, clock.elapsed().as_secs_f64()));
        clock = Instant::now();
    };
    let [wv, hv, _] = z.stack_vars();
    let public_input = public_input_of(claim).expect("π2's resolved claim");
    let mut writer = ChainWriter::new(seed(spec, iv, claim));
    for (read, value) in circuit.reads.iter().zip(values) {
        match (*read, *value) {
            (Read::Integer(bytes), PublicValue::Integer(x)) => writer.send_integer(x, bytes as usize),
            (Read::Root, PublicValue::Root(bytes)) => writer.send_root(&bytes),
            (Read::Scalar, PublicValue::Scalar(x)) => writer.send(E::from(x)),
            (Read::Hash, PublicValue::Hash(bytes)) => {
                for word in bytes.chunks(8) {
                    writer.send_integer(u64::from_be_bytes(word.try_into().expect("8 bytes")), 8);
                }
            }
            other => panic!("a public value of another kind than its read: {other:?}"),
        }
    }
    let public = public_scalars(&public_input, values);

    let witness = pcs_claim::lean_pcs::commit_leading(w.to_vec(), wv, false);
    writer.send_root(&witness.root);
    writer.send(E::from(witness.ood));
    let &[alpha, gamma] = &writer.sample_wide(2)[..] else {
        unreachable!("a wide draw of two")
    };
    let [alpha, gamma] = [alpha, gamma].map(F192::from);
    lap("W: commit", &mut timings);

    let gammas = gamma_powers(gamma, circuit.max_gamma());
    let pushes = circuit.pushes(w, gamma);
    let sigma = setup.words();
    let a_col: Vec<F192> = parallel::map_collect(n, |i| alpha + F192::from(point(i)));
    let s_col: Vec<F192> = parallel::map_collect(n, |i| alpha + F192::from(sigma[i]));
    let mut helper: Vec<F192> = parallel::map_collect(n, |i| a_col[i] * s_col[i]);
    invert(&mut helper);
    parallel::for_each_mut(&mut helper, |i, h| {
        *h *= s_col[i].mul_base(w[i]) + pushes[i] * a_col[i];
    });
    let sum = helper.iter().fold(F192::ZERO, |acc, &x| acc + x);
    let public_side = spec.port_terms.iter().fold(F192::ZERO, |acc, j| {
        acc + j.value.eval(&|c| public[c], &gammas) * (alpha + F192::from(point(j.tag as usize))).inv()
    });
    assert!(
        !check || sum == public_side,
        "the copy argument's sum is not the public side's: the witness does not satisfy the circuit"
    );
    let mut limbs = vec![F64::ZERO; 3 * n];
    for (i, h) in helper.iter().enumerate() {
        limbs[i] = F64(h.c0);
        limbs[n + i] = F64(h.c1);
        limbs[2 * n + i] = F64(h.c2);
    }
    let helper_committed = pcs_claim::lean_pcs::commit_leading(limbs, hv, false);
    writer.send_root(&helper_committed.root);
    writer.send(E::from(helper_committed.ood));
    let &[tau, lambda] = &writer.sample_wide(2)[..] else {
        unreachable!("a wide draw of two")
    };
    let [tau, lambda] = [tau, lambda].map(F192::from);
    lap("H: pushes, helper, commit", &mut timings);

    // The role variables, on the tables.
    let zero_point: Vec<F192> = squares(E::from(tau), m).into_iter().map(F192::from).collect();
    let mut eq = primitives::multilinear::eq_table(&zero_point);
    let mut h = helper;
    let mut wc: Vec<F192> = parallel::map_collect(n, |i| F192::from(w[i]));
    let (mut a, mut s, mut p) = (a_col, s_col, pushes);
    // `κ` (zero in D8t's and S32's circuits), added to the pushes in the row variables.
    let mut kappa: Vec<F192> = if z.kappa.is_empty() {
        Vec::new()
    } else {
        circuit.kappa.iter().map(|&k| F192::from(k)).collect()
    };
    let mut claim_value = lambda * public_side;
    let mut rho = Vec::with_capacity(m);
    for _ in 0..r {
        let values = round_values([&eq, &h, &wc, &a, &s, &p], ROLE_DEGREE, |[e, h, w, a, s, p]| {
            *e * (*h * *a * *s + *w * *s + *a * *p) + lambda * *h
        });
        let x = send_round(&mut writer, &values, &mut claim_value);
        rho.push(x);
        for t in [&mut eq, &mut h, &mut wc, &mut a, &mut s, &mut p] {
            fold(t, x);
        }
        if !kappa.is_empty() {
            fold(&mut kappa, x);
        }
    }
    drop(p);
    lap("sumcheck: the role variables", &mut timings);

    // The row variables: the pushes as their rows' formulas of the cells.
    let eqk = primitives::multilinear::eq_table(&rho);
    let mut kinds = Kinds::new(circuit);
    let mut cells: Vec<Vec<F192>> = (0..width)
        .map(|j| parallel::map_collect(n >> r, |y| F192::from(w[(y << r) + j])))
        .collect();
    let formulas = &circuit.formulas;
    for _ in r..m {
        let half = h.len() / 2;
        let values = parallel::fold_reduce(
            half,
            || vec![F192::ZERO; ROW_DEGREE + 1],
            |acc, u| {
                for (t, slot) in acc.iter_mut().enumerate() {
                    let x = x_of(t);
                    let at = |col: &[F192]| col[2 * u] + x * (col[2 * u] + col[2 * u + 1]);
                    let c: Vec<F192> = cells.iter().map(|col| at(col)).collect();
                    let phi = kinds.at(u, x).iter().fold(F192::ZERO, |acc, &(kind, weight)| {
                        acc + weight * kind_value(&kinds, kind, formulas, &eqk, &c, &gammas)
                    });
                    let phi = if kappa.is_empty() { phi } else { phi + at(&kappa) };
                    let (e, hh, ww, aa, ss) = (at(&eq), at(&h), at(&wc), at(&a), at(&s));
                    *slot += e * (hh * aa * ss + ww * ss + aa * (ww + phi)) + lambda * hh;
                }
            },
            |mut a, b| {
                a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
                a
            },
        );
        let x = send_round(&mut writer, &values, &mut claim_value);
        rho.push(x);
        for t in [&mut eq, &mut h, &mut wc, &mut a, &mut s] {
            fold(t, x);
        }
        for col in &mut cells {
            fold(col, x);
        }
        if !kappa.is_empty() {
            fold(&mut kappa, x);
        }
        kinds.fold(x);
    }
    lap("sumcheck: the row variables", &mut timings);

    for col in &cells {
        writer.send(E::from(col[0]));
    }
    writer.send(E::from(s[0] + alpha));
    let _fold = writer.sample();
    let stream = writer.stream;
    let (reduced, _) = verify(spec, iv, claim, &stream, Checks::Enforce).expect("the verifier accepts its own stream");
    lap("the cells, σ(ρ)", &mut timings);
    Proved {
        stream,
        roots: [witness.root, helper_committed.root],
        witness,
        helper: helper_committed,
        reduced,
        timings,
    }
}

/// π2's claims in the contract's order (`W`, the setup, `H`), each a leanPCS claim on its commitment.
pub fn claims(z: &ZSpec, reduced: &Reduced<E>, roots: &[Hash; 2], setup_root: &Hash, setup_ood: F192) -> Vec<PcsClaim> {
    let [wv, hv, sv] = z.stack_vars();
    let pcs = |vars: usize, root: &Hash, ood: F192, c: &(Vec<E>, E)| {
        let (point, value) = claim(c);
        assert_eq!(point.len(), vars, "a point of the whole stack");
        PcsClaim {
            n: vars as u8,
            root: *root,
            ood,
            point,
            value,
        }
    };
    let [w_ood, h_ood] = reduced.oods.map(F192::from);
    reduced
        .claims()
        .into_iter()
        .map(|(stack, c)| match stack {
            Pi2Stack::Witness => pcs(wv, &roots[0], w_ood, c),
            Pi2Stack::Setup => pcs(sv, setup_root, setup_ood, c),
            Pi2Stack::Quotient => pcs(hv, &roots[1], h_ood, c),
        })
        .collect()
}

/// The three openings, one a claim (`W`, the setup, `H`).
pub fn open(proved: Proved, z: &ZSpec, setup: &Setup) -> (Reduced<E>, [Hash; 2], Openings) {
    let Proved {
        roots,
        witness,
        helper,
        reduced,
        ..
    } = proved;
    let all = claims(z, &reduced, &roots, &setup.root(), setup.ood());
    let pw = pcs_claim::lean_pcs::open_owned(witness, &all[0]);
    let ps = setup.open(&all[1]);
    let ph = pcs_claim::lean_pcs::open_owned(helper, &all[2]);
    (reduced, roots, Openings { proofs: vec![pw, ps, ph] })
}

/// What the openings prove of π2's three claims (`pcs_claim::lean_pcs::verify_claim`).
pub fn verify_openings(
    z: &ZSpec,
    reduced: &Reduced<E>,
    roots: &[Hash; 2],
    setup_root: &Hash,
    setup_ood: F192,
    openings: &Openings,
) -> Result<(), ::leanvm_verifier::VerifierError> {
    let claims = claims(z, reduced, roots, setup_root, setup_ood);
    if openings.proofs.len() != claims.len() {
        return Err(::leanvm_verifier::VerifierError::ProofNotConsumed);
    }
    for (claim, proof) in claims.iter().zip(&openings.proofs) {
        pcs_claim::lean_pcs::verify_claim(claim, proof)?;
    }
    Ok(())
}

/// Whether each claim holds on its table (by evaluation): `W`, the setup, `H`.
pub fn claims_hold(proved: &Proved, setup: &Setup) -> Vec<bool> {
    let holds = |words: &[F64], c: &(Vec<E>, E)| {
        let (point, value) = claim(c);
        pcs_claim::evaluate_lanes(words, &point) == value
    };
    proved
        .reduced
        .claims()
        .into_iter()
        .map(|(stack, c)| match stack {
            Pi2Stack::Witness => holds(proved.witness.words(), c),
            Pi2Stack::Setup => holds(setup.words(), c),
            Pi2Stack::Quotient => holds(proved.helper.words(), c),
        })
        .collect()
}
