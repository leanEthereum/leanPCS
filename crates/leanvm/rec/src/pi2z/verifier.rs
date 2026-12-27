// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The sumcheck π2's verifier (`docs/pi2z.md`), generic over the scalar like `pi2::verifier`'s, which reads the
//! stream up to `α, γ` and hands the rest to [`reduce_rest`] when its spec carries a [`ZSpec`]
//! (`pi2::verifier::Spec::with_sumcheck`): the same contract (`pi2::contract`) compiles it.
//!
//! **Positions** `i = y · 2^r + k` (`k` the role, `y` the row), a multilinear table in `m` variables, bit 0 first. The
//! summand, `x = (k, y)`:
//!
//! `g(x) = eq(ϱ, x) · (H A S + W S + A P) + λ H`, `A = α + id(x)`, `S = α + σ(x)`,
//!
//! `id(x) = Σ_j x_j β_j` (the tag `ω_i` of position `i`, linear in its bits), `σ` the setup's table of push tags
//! `ω_{σ(i)}`, `H` the helper, `P(k, y) = W(k, y) + Σ_p sel_p(y) eq(k, role_p) (F_p(c(y)) + c_{role_p}(y)) + κ(k, y)`,
//! `c_j(y) = W(j, y)` the row's cells, `sel_p` the multilinear indicator of pair `p`'s aligned block of rows. On the
//! cube `P` is every position's push and `H = W / A + P / S`; `Σ_x g(x) = λ c(α)` (the public side) proves both by a
//! zerocheck (`eq(ϱ, ·)`, `ϱ_j = τ^{2^j}`) and the linear copy argument's sum. One sumcheck, role variables first
//! (degree [`ROLE_DEGREE`]), then row variables (degree [`ROW_DEGREE`]: `eq · A · sel · F`); at its point `(ρ_k, ρ_y)`
//! the verifier reads the row's `2^r` cells `v_j = W(j, ρ_y)` and `σ(ρ)`, solves the last round's value for `H(ρ)`, and
//! leaves three claims: `W` at `(ρ', ρ'^2, …, ρ'^{2^{r-1}}, ρ_y)` (the cells folded, `ρ'` drawn after them), the setup
//! at `ρ`, `H` at `(ρ, y_0, y_1)` (its three limbs weighed `1, Y, Y²`: `pi2::verifier::extension`).

use std::collections::HashMap;

use leanvm_statement::VerifierError;
use leanvm_statement::scalar::{Scalar, enter};
use leanvm_statement::transcript::{Channel, squares, sumcheck};
use primitives::field::{F64, F192};
use quotient::domain::beta;

use crate::pi2::circuit::{Circuit, Formula};
use crate::pi2::verifier::{Fold, Limbs, Reduced, Spec, extension, formula, formula_weighted, inverse, public_side};

/// The transcript's name: one for every row width (the IV binds the circuit's digest, its width first), and with the
/// block fold of the row's cells ([`Fold::Block`], S32's) its own.
pub const NAME: &[u8] = b"leanvm-rec-pi2z";
pub const NAME_BLOCK: &[u8] = b"leanvm-rec-pi2z-block";

/// The summand's degree in a role variable (`eq · H · A · S`) and in a row variable (`eq · A · sel · F`, `F` of degree
/// two in the cells).
pub const ROLE_DEGREE: usize = 4;
pub const ROW_DEGREE: usize = 5;

/// The pairs of one formula: each use its role and aligned block of rows `(role, first_row, log_rows)`.
#[derive(Clone, Debug)]
pub struct Group {
    pub formula: Formula,
    pub uses: Vec<(usize, usize, usize)>,
}

/// What the sumcheck verifier needs of the circuit beyond `pi2::verifier::Spec`'s public side.
#[derive(Clone, Debug)]
pub struct ZSpec {
    pub log_n: usize,
    pub log_row: usize,
    /// The pairs by formula (absolute cells).
    pub groups: Vec<Group>,
    /// Per role, the blocks `(first_row, log_rows)` where it is an expression slot.
    pub covered: Vec<Vec<(usize, usize)>>,
    /// The setup's constants `κ_i ≠ 0` (public: none in D8t's and S32's circuits, whose constants are formulas), added
    /// to the pushes: `κ(ρ) = Σ_i κ_i eq(ρ, i)`.
    pub kappa: Vec<(usize, F64)>,
}

impl ZSpec {
    /// The verifier's view of `circuit` (valid: `Spec::of` checked it).
    pub fn of(circuit: &Circuit) -> Self {
        let mut index: HashMap<&Formula, usize> = HashMap::new();
        let mut groups: Vec<Group> = Vec::new();
        let mut covered = vec![Vec::new(); circuit.width()];
        for pair in &circuit.pairs {
            let f = &circuit.formulas[pair.formula];
            let g = *index.entry(f).or_insert_with(|| {
                groups.push(Group {
                    formula: f.clone(),
                    uses: Vec::new(),
                });
                groups.len() - 1
            });
            groups[g].uses.push((pair.role, pair.first_row, pair.log_rows));
            covered[pair.role].push((pair.first_row, pair.log_rows));
        }
        Self {
            log_n: circuit.log_n,
            log_row: circuit.log_row,
            groups,
            covered,
            kappa: (circuit.kappa.iter().enumerate())
                .filter(|&(_, &k)| k != F64::ZERO)
                .map(|(i, &k)| (i, k))
                .collect(),
        }
    }

    /// The variables of the three stacks: `W` (`2^m` words), `H` (three limbs of `2^m`, limb code 3 zero), the setup
    /// (`2^m` words), each at least leanPCS's smallest.
    pub fn stack_vars(&self) -> [usize; 3] {
        let min = pcs_claim::lean_pcs::MIN_VARIABLES;
        [self.log_n.max(min), (self.log_n + 2).max(min), self.log_n.max(min)]
    }

    /// The stream after `W`'s commitment: `H`'s commitment (64 B), the rounds, then the cells and `σ(ρ)`, or with the
    /// block fold the cubic's four coefficients and the half row's cells.
    pub fn stream_bytes(&self, fold: Fold) -> usize {
        let (m, r) = (self.log_n, self.log_row);
        let cells = match fold {
            Fold::Values => (1 << r) + 1,
            Fold::Block => 4 + (1 << (r - 1)),
        };
        64 + 24 * (r * ROLE_DEGREE + (m - r) * ROW_DEGREE + cells)
    }
}

fn base<S: Scalar>(x: F64) -> S {
    S::constant(leanvm_statement::field::E::new(x.0, 0, 0))
}

/// `eq(point, j)` for `j < 2^len`, bit 0 first.
pub fn eq_table<S: Scalar>(point: &[S]) -> Vec<S> {
    let mut table = vec![S::one()];
    for &x in point {
        let high: Vec<S> = table.iter().map(|&t| t * x).collect();
        for (t, &h) in table.iter_mut().zip(&high) {
            *t += h;
        }
        table.extend(high);
    }
    table
}

/// The multilinear indicators of aligned blocks of rows at `ρ_y`, memoised by their prefix: `sel(s, b)` is that of the
/// block of `2^s` rows starting at `b · 2^s`, `Π_{j ≥ s} eq(ρ_j, bit j − s of b)`. `None` is one.
struct Selectors<'a, S> {
    rho: &'a [S],
    one_plus: Vec<S>,
    memo: HashMap<(usize, usize), Option<S>>,
}

impl<'a, S: Scalar> Selectors<'a, S> {
    fn new(rho: &'a [S]) -> Self {
        Self {
            rho,
            one_plus: rho.iter().map(|&x| S::one() + x).collect(),
            memo: HashMap::new(),
        }
    }

    fn at(&mut self, s: usize, prefix: usize) -> Option<S> {
        if s == self.rho.len() {
            assert_eq!(prefix, 0, "a block inside the rows");
            return None;
        }
        if let Some(&x) = self.memo.get(&(s, prefix)) {
            return x;
        }
        let factor = if prefix & 1 == 1 { self.rho[s] } else { self.one_plus[s] };
        let x = Some(match self.at(s + 1, prefix >> 1) {
            None => factor,
            Some(up) => up * factor,
        });
        self.memo.insert((s, prefix), x);
        x
    }

    /// The block of `2^log_rows` rows from `first_row`.
    fn block(&mut self, first_row: usize, log_rows: usize) -> S {
        self.at(log_rows, first_row >> log_rows).unwrap_or_else(S::one)
    }
}

/// `P(ρ_k, ρ_y)` from the row's cells `v_j = W(j, ρ_y)` and `eq(ρ_k, ·)`: `Σ_k eq_k v_k (1 + Σ_{p: role k} sel_p) +
/// Σ_g F_g(v) Σ_{p ∈ g} eq_{role_p} sel_p`. With `weighted = Some((u, k))` (the block fold), the formulas'
/// bilinear form at `(p, u) = (v, u)`, their constants weighed `k` (`pi2::verifier::formula_weighted`).
pub fn pushes_at<S: Limbs>(
    z: &ZSpec,
    eqk: &[S],
    rho_y: &[S],
    v: &[S],
    gammas: &[S],
    weighted: Option<(&[S], S)>,
) -> S {
    let _phase = enter("pi2z: the pushes at the point");
    let one = S::one();
    let mut sel = Selectors::new(rho_y);
    let mut acc = S::zero();
    for (k, blocks) in z.covered.iter().enumerate() {
        let covered = blocks.iter().fold(S::zero(), |acc, &(b, s)| acc + sel.block(b, s));
        acc += eqk[k] * v[k] * (one + covered);
    }
    for g in &z.groups {
        let weight = g
            .uses
            .iter()
            .fold(S::zero(), |acc, &(role, b, s)| acc + eqk[role] * sel.block(b, s));
        let value = match weighted {
            None => formula(&g.formula, &|c| v[c], gammas),
            Some((u, k)) => formula_weighted(&g.formula, &|c| v[c], &|c| u[c], gammas, k),
        };
        acc += weight * value;
    }
    acc
}

/// The block fold's cells at `μ = x` from the half row's values `b` (S32's, `pi2::verifier::Fold::Block`): both halves
/// of the row `u` are `b`, the weighted cells `p` are `(1 + x) b` on the first half and `x b` on the second, the
/// constants weighed `1 + x`. `P(μ) = S Σ_j eq_j p_j + A P_w(p, u)` is then a cubic with `P(0) + P(1)` the last check's
/// `W(ρ) S + A P(ρ)`: every product the formulas read is of two cells of one half (`Spec::block_diagonal`).
pub fn block_cells<S: Scalar>(b: &[S], x: S) -> (Vec<S>, Vec<S>, S) {
    let k = S::one() + x;
    let u = [b, b].concat();
    let p = b.iter().map(|&v| k * v).chain(b.iter().map(|&v| x * v)).collect();
    (p, u, k)
}

/// `κ(ρ) = Σ_i κ_i eq(ρ, i)`.
pub fn kappa_at<S: Scalar>(z: &ZSpec, rho: &[S]) -> S {
    z.kappa.iter().fold(S::zero(), |acc, &(i, k)| {
        let eq = rho.iter().enumerate().fold(S::one(), |e, (j, &x)| {
            e * if i >> j & 1 == 1 { x } else { S::one() + x }
        });
        acc + base::<S>(k) * eq
    })
}

/// The verifier after `α, γ` (`pi2::verifier::reduce` hands it the public scalars and `W`'s commitment).
#[allow(clippy::too_many_arguments)]
pub fn reduce_rest<S: Limbs, C: Channel<S>>(
    spec: &Spec,
    z: &ZSpec,
    public: Vec<S>,
    witness_root: [S; 2],
    witness_ood: S,
    alpha: S,
    gamma: S,
    channel: &mut C,
) -> Result<Reduced<S>, VerifierError> {
    let (m, r) = (z.log_n, z.log_row);
    let one = S::one();
    let helper_root = channel.next_root()?;
    let helper_ood = channel.next_scalar()?;
    let &[tau, lambda] = &channel.sample_wide(2)[..] else {
        unreachable!("a wide draw of two")
    };
    let zero_point = squares(tau, m);
    let gammas = leanvm_statement::scalar::powers(gamma, spec.max_gamma + 1);
    let (c_num, c_den) = public_side(spec, &public, alpha, &gammas);
    channel.require_nonzero(c_den, VerifierError::RecDegenerate)?;
    let claim = lambda * c_num * {
        let _phase = enter("pi2z: c(α)'s inversion");
        inverse(c_den)
    };
    let (rho_k, claim) = sumcheck(channel, claim, ROLE_DEGREE + 1, &vec![None; r])?;
    let (rho_y, last) = sumcheck(channel, claim, ROW_DEGREE + 1, &vec![None; m - r])?;
    let rho: Vec<S> = [&rho_k[..], &rho_y[..]].concat();
    let eqk = eq_table(&rho_k);
    let a = rho
        .iter()
        .zip(beta())
        .fold(alpha, |acc, (&x, &b)| acc + base::<S>(b) * x);
    let eq_at = zero_point
        .iter()
        .zip(&rho)
        .fold(one, |acc, (&p, &x)| acc * (one + p + x));
    // The cells, `σ(ρ)` and `last`'s `Θ = W(ρ) S + A P(ρ)`: with the values, `v` and `σ(ρ)` read; with the block fold,
    // the cubic `P` (`Θ = P(0) + P(1)`), `x`, the half row `b(x)`, and `σ(ρ)` solved from `P(x)`.
    let (cells, top, sigma, theta) = match spec.fold {
        Fold::Values => {
            let v = channel.next_scalars(1 << r)?;
            let sigma = channel.next_scalar()?;
            let _phase = enter("pi2z: the last check and the claims");
            let w_at = (0..1 << r).fold(S::zero(), |acc, j| acc + eqk[j] * v[j]);
            let pushes = pushes_at(z, &eqk, &rho_y, &v, &gammas, None) + kappa_at(z, &rho);
            let theta = w_at * (alpha + sigma) + a * pushes;
            (v, None, sigma, theta)
        }
        Fold::Block => {
            let c = channel.next_scalars(4)?;
            let theta = c[1] + c[2] + c[3];
            let x = channel.sample();
            let b = channel.next_scalars(1 << (r - 1))?;
            let _phase = enter("pi2z: the last check and the claims");
            let (p, u, k) = block_cells(&b, x);
            let w_at = (0..1 << r).fold(S::zero(), |acc, j| acc + eqk[j] * p[j]);
            let pushes = pushes_at(z, &eqk, &rho_y, &p, &gammas, Some((&u, k))) + k * kappa_at(z, &rho);
            // `P(x) = (α + σ(ρ)) W_p + A P_w`: solved for `σ(ρ)`.
            let at_x = c[0] + x * (c[1] + x * (c[2] + x * c[3]));
            channel.require_nonzero(w_at, VerifierError::RecDegenerate)?;
            let sigma = alpha + (at_x + a * pushes) * inverse(w_at);
            (b, Some(x), sigma, theta)
        }
    };
    let fold = channel.sample();
    let s = alpha + sigma;
    // `last = eq (H A S + Θ) + λ H`, solved for `H(ρ)`.
    let numerator = last + eq_at * theta;
    let denominator = eq_at * a * s + lambda;
    channel.require_nonzero(denominator, VerifierError::RecDegenerate)?;
    let helper = numerator * inverse(denominator);

    let [wv, hv, sv] = z.stack_vars();
    let folded = cells.len().trailing_zeros() as usize;
    let rhos = squares(fold, folded);
    let mut cells = cells;
    for l in (0..folded).rev() {
        let half = 1 << l;
        for j in 0..half {
            cells[j] = cells[j] + rhos[l] * (cells[j] + cells[j + half]);
        }
        cells.truncate(half);
    }
    let ([y0, y1], scale) = extension();
    let ext = |x: F192| S::constant(x.into());
    let pad = |mut point: Vec<S>, vars: usize| {
        point.resize(vars, S::zero());
        point
    };
    let pair_points = public
        .iter()
        .map(|&x| leanvm_statement::transcript::pair_point(x))
        .collect();
    Ok(Reduced {
        pair_points,
        public,
        roots: [witness_root, helper_root],
        oods: [witness_ood, helper_ood],
        witness: (pad([&rhos[..], top.as_slice(), &rho_y[..]].concat(), wv), cells[0]),
        quotient: (
            pad([&rho[..], &[ext(y0), ext(y1)]].concat(), hv),
            ext(scale) * helper,
        ),
        setup: (pad(rho, sv), sigma),
    })
}
