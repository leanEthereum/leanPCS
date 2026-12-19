// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! v5z's index: what depends on the circuit alone, made once (`docs/membership/V5Z.md` §2).
//!
//! - The wiring's two half polynomials `σ_u`, `σ_v` (degree `< n'`): `σ_u(y)` the label of the successor of the
//!   `ũ`-cell at `y`, `σ_v(y)` that of the `ṽ`-cell at `y + 1` (the copy slot at `y`, v5c). The committed table is their coefficients, `σ_u` then `σ_v` (`2^m`
//!   words, `m` variables, the top one choosing `σ_v`); its root and answer are the verifier's index commitment.
//! - Their values on `T'` (the prover's `h`) and on the quotient's coset's two halves (the prover's `q`).
//! - The coefficients of `D_u D_v = Σ_k α^k E_k` (`E_4 = 1`, `E_3 = σ_u + σ_v + 1 + γ`, `D_v = (α + y + 1 + γ)(α + σ_v)`), the `K`-polynomials the `b`
//!   correction adds `b α^k E_k` of to `q` (`V5.md` §2): `E_0 .. E_2` of degree `≤ 2n'`, `E_0`'s top coefficient
//!   `c_u c_v` (the half wirings' top coefficients' product); `E_3` is read from the committed table.
//! - `Z'/Z_{P'}` on the coset, the pins' weight in `q`.

use primitives::field::F64;

use super::circuit::{HalfCircuit, pins, pole_condition_holds};
use crate::domain::{beta_ext, point};
use crate::half::{cell_at, label_index};
use crate::ntt;
use crate::opening::{self, Committed};

/// The circuit's index ([`Index::new`]).
pub struct Index {
    pub log_rows: usize,
    pub used_rows: usize,
    /// The committed wiring table: `σ_u`'s coefficients then `σ_v`'s. Private: an index is made by [`Index::new`],
    /// which checks the circuit.
    committed: Committed,
    /// The whole table, only when the commitment left trailing zero lanes out of [`Committed::words`] (else
    /// [`Index::sigma_coefficients`] reads the committed words).
    whole: Option<Vec<F64>>,
    /// `[half k][σ_u, σ_v]` on the quotient's coset's half `k` (`n'` each).
    pub(crate) sigma_on: [[Vec<F64>; 2]; 2],
    /// `E_0, E_1, E_2`'s coefficients below `2n'` (`2n'` words each, `E_0`'s coefficient `2n'` in [`Index::top`]).
    pub(crate) e: [Vec<F64>; 3],
    /// `c_u c_v`, `D_u D_v`'s coefficient `2n'` (`E_0`'s).
    pub(crate) top: F64,
    /// `Z'/Z_{P'}` on the coset, both halves (`2n'`).
    pub(crate) pin_weight: Vec<F64>,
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
    /// The index of `circuit`. Panics on a circuit whose wiring fails the pole condition
    /// ([`pole_condition_holds`]), or on which the `b` correction's denominator is the zero polynomial in `α`
    /// (completeness: [`Index::b_denominator`]).
    pub fn new(circuit: &HalfCircuit) -> Self {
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
        // The label of the `ṽ`-cell at `y + 1`: `y + 1 + γ`.
        let gamma = point(np) + F64::ONE;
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
        let sigma_on: [[Vec<F64>; 2]; 2] = std::array::from_fn(|k| {
            let (mut a, mut b) = (vec![F64::ZERO; np], vec![F64::ZERO; np]);
            ntt::values_from_cols(&[su_c, sv_c], &mut [&mut a[..], &mut b[..]], half_offset(m, k));
            [a, b]
        });

        // E_0 .. E_2 on the coset, then their coefficients. On the coset X_{2n'} = w_m is 1 (`w_m(β_m) = β_0`), so a
        // polynomial of degree 2n' interpolates to its coefficients below 2n' with its top one added to coefficient 0.
        let mut e: [Vec<F64>; 3] = std::array::from_fn(|_| vec![F64::ZERO; n]);
        {
            let [e0, e1, e2] = &mut e;
            for k in 0..2 {
                let base = half_offset(m, k);
                let [su, sv] = &sigma_on[k];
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
        let top = su_c[np - 1] * sv_c[np - 1];
        e[0][0] += top;

        // Z'/Z_{P'} on the coset: Z' = w_{m-1} is a constant a half (`w_{m-1}(β_m + point(k n') + T') = β_1 + k`).
        let (pin_points, _) = pins();
        let mut pin_weight = vec![F64::ZERO; n];
        for k in 0..2 {
            let base = half_offset(m, k);
            let z = crate::domain::chain(base, m)[m - 1];
            parallel::chunks_mut(&mut pin_weight[k * np..(k + 1) * np], 1 << 12, |c, out| {
                for (i, o) in out.iter_mut().enumerate() {
                    let x = base + point((c << 12) + i);
                    *o = pin_points.iter().fold(F64::ONE, |acc, &p| acc * (x + p));
                }
                // One inversion a chunk (Montgomery's trick).
                let mut prefix = Vec::with_capacity(out.len());
                let mut acc = F64::ONE;
                for &v in out.iter() {
                    prefix.push(acc);
                    acc *= v;
                }
                let mut inv = acc.inv();
                for (o, p) in out.iter_mut().zip(prefix).rev() {
                    let next = inv * *o;
                    *o = z * inv * p;
                    inv = next;
                }
            });
        }

        let committed = opening::commit(words, false);
        let whole = (committed.words().len() < n).then(|| {
            let mut whole = committed.words().to_vec();
            whole.resize(n, F64::ZERO);
            whole
        });
        Self {
            log_rows: circuit.log_rows,
            used_rows: circuit.used_rows,
            committed,
            whole,
            sigma_on,
            e,
            top,
            pin_weight,
        }
    }

    /// `σ_u`, `σ_v`'s coefficients (`n'` each): the committed table's halves.
    pub(crate) fn sigma_coefficients(&self) -> (&[F64], &[F64]) {
        let words = self.whole.as_deref().unwrap_or(self.committed.words());
        words.split_at(words.len() / 2)
    }

    /// The circuit's commitment: its wiring table's (its codeword encoded again at every proof's opening).
    pub fn commit(&self) -> &Committed {
        &self.committed
    }

    /// The committed wiring table (its leading lanes: [`Committed::words`]).
    pub fn wiring(&self) -> &[F64] {
        self.committed.words()
    }

    /// The `b` correction's denominator `(D_u D_v)_{n'} + c_u c_v` as a polynomial in `α`, lowest first:
    /// `E_0[n'] + c_u c_v`, `E_1[n']`, `E_2[n']` (`E_3`, `E_4` have no coefficient `n'`). The prover solves `b` at the
    /// drawn `α`; a nonzero quadratic vanishes at two `α` at most (completeness error `≤ 2/|E|`).
    pub fn b_denominator(&self) -> [F64; 3] {
        let np = self.e[0].len() / 2;
        [self.e[0][np] + self.top, self.e[1][np], self.e[2][np]]
    }
}
