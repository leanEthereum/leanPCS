// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The membership circuit on v5z's half domain (`docs/membership/V5Z.md` §1, `V5.md` §1): the
//! [`crate::circuit::Circuit`] relabelled, its idle rows and random rows made **padding rows**.
//!
//! **Labels** ([`crate::half::label`]): cell `c` is position `c >> 1` of the column `ũ` or `ṽ`
//! ([`crate::half::column`]) over `T'`; row `r`'s cells `X, Y, C, V` are `ũ(y), ṽ(y), ṽ(y + 1), ũ(y + 1)`,
//! `y = point(2r) ∈ R'`. A `ũ`-position `y` is labelled `y`, a `ṽ`-position `y + γ`, `γ = β_{m-1}`.
//!
//! **Padding rows**: every row from the circuit's `used_rows` on (the circuit's idle rows and its 16 random rows):
//! its four cells fixed points of the wiring ([`crate::half::padded_sigma`]), `X, C, Y` uniform and `V = Y + C + X C`
//! (the gate holds), drawn per proof ([`super::prover::Randomness`]). They make the revealed values uniform
//! (`V5Z.md` §4); the masked layouts do not need them.
//!
//! **Pins**: the eleven anchors' `V` cells ([`pinned_cell`]), `ũ`-positions at `point(2k + 1)`.

use std::sync::OnceLock;

use primitives::field::F64;

use crate::circuit::{Circuit, PUBLIC_ROWS, pinned_cell};
use crate::domain::{beta_ext, point};
use crate::half;

/// A circuit as v5z sees it: its size, the rows its gates use, and its wiring with every row from `used_rows` on a
/// padding row (four fixed points).
#[derive(Clone, Debug)]
pub struct HalfCircuit {
    pub log_rows: usize,
    /// The rows the gates use (the anchors included); the rest are padding rows.
    pub used_rows: usize,
    /// Each cell's successor on its cycle, the padding rows' cells fixed points.
    pub sigma: Vec<u32>,
}

impl HalfCircuit {
    /// `circuit` with its rows from `used_rows` on made padding rows.
    pub fn of(circuit: &Circuit) -> Self {
        Self {
            log_rows: circuit.log_rows,
            used_rows: circuit.used_rows,
            sigma: half::padded_sigma(circuit),
        }
    }

    /// The cells, `n = 2^(log_rows + 2)`.
    pub fn cells(&self) -> usize {
        4 << self.log_rows
    }

    /// The padding rows: `used_rows .. 2^log_rows`.
    pub fn padding_rows(&self) -> std::ops::Range<usize> {
        self.used_rows..1 << self.log_rows
    }
}

/// `1 + γ` for `n'` positions (`γ = β_{m-1} = point(n')`): the copy slot's `ṽ`-cell at `y` sits at `y + 1`, labelled
/// `y + 1 + γ`.
pub(crate) fn gamma1(np: usize) -> F64 {
    point(np) + F64::ONE
}

/// The pole condition on v5's wiring (`docs/membership/V5Z_POLES.md`): `B ≡ 0` (the errors' part of `Σ_{T'} h`)
/// forces every gate and pin error to zero, by the peeling lemma ([`crate::half::peel`]). [`super::index::Index::new`]
/// asserts it, so no circuit that fails it is indexed.
pub fn pole_condition_holds(sigma: &[u32]) -> bool {
    half::peel(sigma).complete()
}

/// The pins' points `p_k = label(pinned_cell(k)) = point(2k + 1)` and their Lagrange weights `λ_k = 1 / Π_{j ≠ k}
/// (p_k + p_j)`: the interpolant of values `v_k` is `v(x) = Z_{P'}(x) Σ_k v_k λ_k / (x + p_k)`. The points do not
/// depend on the size (`label_index(4k + 3) = 2k + 1` below `n'`).
pub fn pins() -> &'static ([F64; PUBLIC_ROWS], [F64; PUBLIC_ROWS]) {
    static PINS: OnceLock<([F64; PUBLIC_ROWS], [F64; PUBLIC_ROWS])> = OnceLock::new();
    PINS.get_or_init(|| {
        let p: [F64; PUBLIC_ROWS] = std::array::from_fn(|k| point(half::label_index(pinned_cell(k), 1 << 20)));
        let lambda = std::array::from_fn(|k| {
            (0..PUBLIC_ROWS)
                .filter(|&j| j != k)
                .fold(F64::ONE, |acc, j| acc * (p[k] + p[j]))
                .inv()
        });
        (p, lambda)
    })
}

/// The interpolant of `values` on the pins ([`pins`]), as monomial coefficients, lowest first.
pub fn pin_interpolant(values: &[F64; PUBLIC_ROWS]) -> Vec<F64> {
    let (p, lambda) = pins();
    let mut out = vec![F64::ZERO; PUBLIC_ROWS];
    for k in 0..PUBLIC_ROWS {
        let mut basis = vec![F64::ONE];
        for j in (0..PUBLIC_ROWS).filter(|&j| j != k) {
            let mut next = vec![F64::ZERO; basis.len() + 1];
            for (i, &c) in basis.iter().enumerate() {
                next[i + 1] += c;
                next[i] += c * p[j];
            }
            basis = next;
        }
        let scale = lambda[k] * values[k];
        for (o, c) in out.iter_mut().zip(basis) {
            *o += scale * c;
        }
    }
    out
}

/// `τ` with `Z_{R'} = Σ_{k ≤ h−1} τ_k w_k` vanishing on `R' = span(β_1 .. β_{h−1})`, `h = m − 1` (`τ_{h−1} = 1`,
/// degree `n'/2`): one equation `Σ_{k ≤ j} τ_k β_{j−k} = 0` a basis vector `β_j`, as `w_k(β_j) = β_{j−k}`. Its linear
/// coefficient `τ_0 = Z_{R'}(1)` is the gate's weight on `R'` (`Z_{R'+1} = Z_{R'}(y + 1) = Z_{R'}(y) + τ_0`).
pub fn rows_vanishing(h: usize) -> Vec<F64> {
    let beta = beta_ext();
    // Unknowns τ_0 .. τ_{h-2}; equation j (1 ≤ j ≤ h − 1): Σ_{k<h-1, k≤j} τ_k β_{j-k} = β_{j-(h-1)} if j ≥ h − 1.
    let unknowns = h - 1;
    let mut rows: Vec<Vec<F64>> = (1..h)
        .map(|j| {
            let mut row: Vec<F64> = (0..unknowns)
                .map(|k| if k <= j { beta[j - k] } else { F64::ZERO })
                .collect();
            row.push(if j + 1 >= h { beta[j + 1 - h] } else { F64::ZERO });
            row
        })
        .collect();
    for col in 0..unknowns {
        let pivot = (col..unknowns).find(|&r| !rows[r][col].is_zero()).expect("a pivot");
        rows.swap(col, pivot);
        let inverse = rows[col][col].inv();
        rows[col].iter_mut().for_each(|x| *x *= inverse);
        for r in 0..unknowns {
            let factor = rows[r][col];
            if r != col && !factor.is_zero() {
                let pivot_row = rows[col].clone();
                rows[r].iter_mut().zip(&pivot_row).for_each(|(x, &p)| *x += factor * p);
            }
        }
    }
    (0..unknowns).map(|k| rows[k][unknowns]).chain([F64::ONE]).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Σ_k τ_k w_k(x)`.
    fn eval_linearized(tau: &[F64], x: F64) -> F64 {
        crate::domain::chain(x, tau.len())
            .iter()
            .zip(tau)
            .fold(F64::ZERO, |acc, (&w, &t)| acc + t * w)
    }

    /// `Z_{R'}` vanishes on `R'` and nowhere else on `T'`'s low points; `τ_0 = Z_{R'}(1)`.
    #[test]
    fn rows_vanishing_vanishes_on_the_rows() {
        for h in [4usize, 9, 18] {
            let tau = rows_vanishing(h);
            assert_eq!(tau.len(), h);
            for i in 0..1usize << h.min(12) {
                let z = eval_linearized(&tau, point(i));
                // R' = span(β_1 .. β_{h-1}): the even indices below 2^h.
                assert_eq!(z.is_zero(), i % 2 == 0 && i < 1 << h, "h {h}, point {i}");
            }
            assert_eq!(eval_linearized(&tau, F64::ONE), tau[0]);
        }
    }

    /// The pins' interpolant takes the pinned values.
    #[test]
    fn pins_interpolate() {
        let values: [F64; PUBLIC_ROWS] = std::array::from_fn(|k| F64(0x1234 * k as u64 + 7));
        let coeffs = pin_interpolant(&values);
        let (p, _) = pins();
        for k in 0..PUBLIC_ROWS {
            let v = coeffs.iter().rev().fold(F64::ZERO, |acc, &c| acc * p[k] + c);
            assert_eq!(v, values[k]);
            assert_eq!(p[k], point(2 * k + 1));
        }
    }
}
