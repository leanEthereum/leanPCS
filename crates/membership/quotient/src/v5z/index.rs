// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! v5z's index: what depends on the circuit alone, made once (`docs/membership.md`).
//!
//! - The wiring's two half polynomials `σ_u`, `σ_v` (degree `< n'`): `σ_u(y)` the label of the successor of the
//!   `ũ`-cell at `y`, `σ_v(y)` that of the `ṽ`-cell at `y + 1` (the copy slot at `y`, v5c). The committed table is their coefficients, `σ_u` then `σ_v` (`2^m`
//!   words, `m` variables, the top one choosing `σ_v`); its root and answer are the verifier's index commitment.
//! - Their values on `T'` (the prover's `h`) and on the quotient's coset's two halves (the prover's `q`).
//! - Of `D_u D_v = Σ_k α^k E_k` (`E_4 = 1`, `E_3 = σ_u + σ_v + 1 + γ`, `D_v = (α + y + 1 + γ)(α + σ_v)`), only what
//!   the `b` correction's denominator needs: `E_0 .. E_2`'s coefficients `n'` and `D_u D_v`'s top coefficient
//!   `c_u c_v` (the half wirings' top coefficients' product). The prover adds `b D_u D_v` to `q`'s values before
//!   their interpolation, `b` from `q`'s and `D_u D_v`'s coefficients `n'`, which it reads off the values by the
//!   weights `Index::coefficient_weights` (`ℓ_k / y` on the coset's half `k`): no coefficients of `E_k` kept (night
//!   `mtsplit`, 384 MiB at `2^22` rows).
//! - Not `Z'/Z_{P'}` on the coset, the pins' weight in `q`: the prover makes it a block at a time (one inversion a
//!   block), rather than keep its `2n'` words.

use primitives::field::F64;

use super::circuit::{HalfCircuit, gamma1, pole_condition_holds};
use crate::domain::{beta_ext, point};
use crate::half::{cell_at, label_index};
use crate::ntt;
use crate::opening::{self, Claim, Commitment, Oracle, Proof};

/// The circuit's index ([`Index::new`]).
pub struct Index {
    pub log_rows: usize,
    pub used_rows: usize,
    /// The commitment of the wiring table, its words apart. Private: an index is made by [`Index::new`], which checks
    /// the circuit.
    oracle: Oracle,
    /// The committed wiring table: `σ_u`'s coefficients then `σ_v`'s (its leading lanes).
    words: Table,
    /// The whole table, only when the commitment left trailing zero lanes out of its words (else
    /// [`Index::sigma_coefficients`] reads the committed words).
    whole: Option<Vec<F64>>,
    /// `[half k][σ_u, σ_v]` on the quotient's coset's half `k` (`n'` each).
    pub(crate) sigma_on: [[Table; 2]; 2],
    /// The `b` correction's denominator in `α` ([`Index::b_denominator`]).
    b_denominator: [F64; 3],
    /// `ℓ_0, ℓ_1`: the coefficient `n'` of a polynomial of degree `< 2n'` is `Σ_y f(y) ℓ_k / y` over the quotient's
    /// coset, `ℓ_k` on its half `k` ([`Index::coefficient_weights`]).
    weights: [F64; 2],
    /// `c_u c_v`, `D_u D_v`'s coefficient `2n'` (`E_0`'s).
    pub(crate) top: F64,
}

/// A table of the index: on the heap, or in a file mapping ([`Index::map_tables`]).
pub(crate) enum Table {
    Heap(Vec<F64>),
    File(pcs_claim::FileWords),
}

impl std::ops::Deref for Table {
    type Target = [F64];

    fn deref(&self) -> &[F64] {
        match self {
            Self::Heap(words) => words,
            Self::File(words) => words,
        }
    }
}

/// The offset of the quotient's coset `β_m + span(β_0 .. β_{m-1})` (`2n'` points, two halves of `n'`).
pub fn coset(m: usize) -> F64 {
    beta_ext()[m]
}

/// The offset of the coset's half `k`: `β_m + point(k n')`.
pub fn half_offset(m: usize, k: usize) -> F64 {
    coset(m) + point(k << (m - 1))
}

impl Index {
    /// The index of `circuit`. Panics on a wiring that is not a permutation of the cells or fails the pole condition
    /// ([`pole_condition_holds`]), or on which the `b` correction's denominator is the zero polynomial in `α`
    /// (completeness: [`Index::b_denominator`]).
    pub fn new(circuit: &HalfCircuit) -> Self {
        let mut seen = vec![false; circuit.sigma.len()];
        assert!(
            circuit.sigma.iter().all(|&c| seen.get_mut(c as usize).is_some_and(|s| !std::mem::replace(s, true))),
            "the wiring is not a permutation of the cells"
        );
        assert!(
            pole_condition_holds(&circuit.sigma),
            "the wiring fails v5z's pole condition: the sum would not catch every gate and pin error"
        );
        let index = Self::new_unchecked(circuit);
        assert!(
            index.b_denominator().iter().any(|c| !c.is_zero()),
            "(D_u D_v)_{{n'}} + c_u c_v is zero for every α: the prover's b is not defined"
        );
        index
    }

    /// [`Index::new`] without its checks (for the test that shows what the pole condition prevents).
    pub(crate) fn new_unchecked(circuit: &HalfCircuit) -> Self {
        let n = circuit.cells();
        assert_eq!(circuit.sigma.len(), n);
        let m = n.trailing_zeros() as usize;
        let np = n / 2;
        let su_vals: Vec<F64> =
            parallel::map_collect(np, |j| point(label_index(circuit.sigma[cell_at(j, 0)] as usize, n)));
        let sv_vals: Vec<F64> =
            parallel::map_collect(np, |j| point(label_index(circuit.sigma[cell_at(j ^ 1, 1)] as usize, n)));
        let mut words = vec![F64::ZERO; n];
        {
            let (su_c, sv_c) = words.split_at_mut(np);
            ntt::coefficients_from_cols(&[&su_vals[..], &sv_vals[..]], &mut [su_c, sv_c], F64::ZERO);
        }
        let (su_c, sv_c) = words.split_at(np);
        let sigma_on: [[Table; 2]; 2] = std::array::from_fn(|k| {
            let (mut a, mut b) = (vec![F64::ZERO; np], vec![F64::ZERO; np]);
            ntt::values_from_cols(&[su_c, sv_c], &mut [&mut a[..], &mut b[..]], half_offset(m, k));
            [Table::Heap(a), Table::Heap(b)]
        });

        let e = e_coefficients(su_c, sv_c);
        let top = su_c[np - 1] * sv_c[np - 1];
        let b_denominator = [e[0][np] + top, e[1][np], e[2][np]];
        drop(e);
        let weights = coefficient_weights(m);

        let (oracle, words) = opening::commit(words, false).into_parts();
        let whole = (words.len() < n).then(|| {
            let mut whole = words.clone();
            whole.resize(n, F64::ZERO);
            whole
        });
        Self {
            log_rows: circuit.log_rows,
            used_rows: circuit.used_rows,
            oracle,
            words: Table::Heap(words),
            whole,
            sigma_on,
            b_denominator,
            weights,
            top,
        }
    }

    /// Moves the index's tables (the wiring table and its values on the coset, `6n'` words, 384 MiB at `2^22` rows)
    /// to read-only mappings of files in `dir` ([`pcs_claim::FileWords`]): clean pages, which iOS does not count in an
    /// app's memory footprint (the iOS benchmark, `mobile/ios`). The same index; the proofs read them as before.
    ///
    /// # Errors
    ///
    /// If a file cannot be written or mapped; the tables not moved stay where they are.
    pub fn map_tables(&mut self, dir: &std::path::Path) -> std::io::Result<()> {
        for table in self.sigma_on.iter_mut().flatten().chain([&mut self.words]) {
            if let Table::Heap(words) = table {
                *table = Table::File(pcs_claim::FileWords::new(words, dir)?);
            }
        }
        Ok(())
    }

    /// `σ_u`, `σ_v`'s coefficients (`n'` each): the committed table's halves.
    pub(crate) fn sigma_coefficients(&self) -> (&[F64], &[F64]) {
        let words = self.whole.as_deref().unwrap_or(&self.words);
        words.split_at(words.len() / 2)
    }

    /// The circuit's commitment: its wiring table's (its codeword encoded again at every proof's opening).
    pub fn commitment(&self) -> Commitment {
        Commitment {
            root: self.oracle.root,
            ood: self.oracle.ood,
        }
    }

    /// The committed wiring table (its leading lanes).
    pub fn wiring(&self) -> &[F64] {
        &self.words
    }

    /// The opening of `claim` on the wiring table, which stays for the next proofs.
    pub(crate) fn open(&self, claim: &Claim) -> Proof {
        self.oracle.open(&self.words, &self.commitment().pcs_claim(claim))
    }

    /// The `b` correction's denominator `(D_u D_v)_{n'} + c_u c_v` as a polynomial in `α`, lowest first:
    /// `E_0[n'] + c_u c_v`, `E_1[n']`, `E_2[n']` (`E_3`, `E_4` have no coefficient `n'`). The prover solves `b` at the
    /// drawn `α`; a nonzero quadratic vanishes at two `α` at most (completeness error `≤ 2/|E|`).
    pub fn b_denominator(&self) -> [F64; 3] {
        self.b_denominator
    }

    /// `ℓ_0, ℓ_1`: a polynomial `f` of degree `< 2n'` in the novel basis has coefficient `n'` equal to
    /// `Σ_{y ∈ half 0} f(y) ℓ_0 / y + Σ_{y ∈ half 1} f(y) ℓ_1 / y` over the quotient's coset's two halves.
    ///
    /// Why: with `w = X_{n'} = Ŵ_{m−1}`, the coset's vanishing polynomial is `a (w^2 + w) + 1` (Cantor basis), so the
    /// Lagrange polynomial of `y` is `L_y(x) = a R_y(x) (w(x) + w(y) + 1) / Z_A'`, `R_y = (w(x) + w(y)) / (x + y)` of
    /// degree `< n'`; its coefficient `n'` is the quotient's by `w` at `0`, `a R_y(0) / Z_A' = w(y) / (w' y)` (`w'`
    /// the constant derivative of the linearized `w`). `w` is the constant `w_k` on half `k`: `ℓ_k = w_k / w'`.
    pub(crate) fn coefficient_weights(&self) -> [F64; 2] {
        self.weights
    }
}

/// [`Index::coefficient_weights`] for `2^m` points: `w_k` on each half, `1 / w'` from `X_{n'}`'s own coefficient
/// `n'` (one), `Σ_y w(y)^2 / y = 1 / κ` (the halves' sums of `1 / y` by one inversion each, in blocks).
fn coefficient_weights(m: usize) -> [F64; 2] {
    let np = 1usize << (m - 1);
    let w: [F64; 2] = std::array::from_fn(|k| crate::domain::chain(half_offset(m, k), m)[m - 1]);
    let sums: [F64; 2] = std::array::from_fn(|k| {
        let at = half_offset(m, k);
        const BLOCK: usize = 1 << 12;
        parallel::map_collect(np.div_ceil(BLOCK), |b| {
            // Σ 1/y over the block by one inversion: Σ_i Π_{j ≠ i} y_j / Π_j y_j, kept as a fraction.
            let (mut num, mut den) = (F64::ZERO, F64::ONE);
            for i in b * BLOCK..np.min((b + 1) * BLOCK) {
                let y = at + point(i);
                num = num * y + den;
                den *= y;
            }
            num * den.inv()
        })
        .into_iter()
        .fold(F64::ZERO, |a, x| a + x)
    });
    let kappa = (w[0] * w[0] * sums[0] + w[1] * w[1] * sums[1]).inv();
    [kappa * w[0], kappa * w[1]]
}

/// `E_0, E_1, E_2`'s coefficients below `2n'` (`2n'` words each; `E_0`'s coefficient `2n'`, `c_u c_v`, apart), from
/// `σ_u`'s and `σ_v`'s (`n'` each): their values on the quotient's coset, interpolated. The index keeps their
/// coefficients `n'` only ([`Index::b_denominator`]); the tests check them against `D_u D_v`.
pub(crate) fn e_coefficients(su_c: &[F64], sv_c: &[F64]) -> [Vec<F64>; 3] {
    let np = su_c.len();
    let n = 2 * np;
    let m = n.trailing_zeros() as usize;
    let gamma = gamma1(np);
    // E_0 .. E_2 on the coset, then their coefficients. On the coset X_{2n'} = w_m is 1 (`w_m(β_m) = β_0`), so a
    // polynomial of degree 2n' interpolates to its coefficients below 2n' with its top one added to coefficient 0.
    let mut e: [Vec<F64>; 3] = std::array::from_fn(|_| vec![F64::ZERO; n]);
    {
        let [e0, e1, e2] = &mut e;
        let (mut su, mut sv) = (vec![F64::ZERO; np], vec![F64::ZERO; np]);
        for k in 0..2 {
            let base = half_offset(m, k);
            ntt::values_from_cols(&[su_c, sv_c], &mut [&mut su[..], &mut sv[..]], base);
            let (su, sv) = (&su, &sv);
            let range = k * np..(k + 1) * np;
            parallel::map_reduce_chunks_mut(
                [&mut e0[range.clone()], &mut e1[range.clone()], &mut e2[range]],
                [1 << 12; 3],
                || (),
                || (),
                |(), (), c, [e0, e1, e2]| {
                    for i in 0..e0.len() {
                        let at = (c << 12) + i;
                        let x = base + point(at);
                        let (u, v) = (su[at], sv[at]);
                        let (xu, xgv) = (x + u, x + gamma + v);
                        let (xs, xgs) = (x * u, (x + gamma) * v);
                        e0[i] = xs * xgs;
                        e1[i] = xu * xgs + xs * xgv;
                        e2[i] = xs + xgs + xu * xgv;
                    }
                },
                |(), ()| (),
            );
        }
        ntt::coefficients_cols(&mut [&mut e0[..], &mut e1[..], &mut e2[..]], coset(m));
    }
    e[0][0] += su_c[np - 1] * sv_c[np - 1];
    e
}
