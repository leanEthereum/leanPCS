// Part of this repository. The additive transform is crates/membership/quotient/src/domain.rs's (adapted there from leanVM's
// branch PCS-openings-aggregation, commit 651453c6). MIT OR Apache-2.0; see AGENTS.md.
//! Polynomials on the Cantor subspaces (docs/pi1.md), prover side.
//!
//! - `values` ↔ `novel`: the additive transform of `crates/membership/quotient/src/domain.rs`, novel basis
//!   `X_k = Π_{l : k_l = 1} w_l`, values at `offset + ω_i`.
//! - `novel` ↔ `B`: `B_k = Π_l (w_l if k_l else 1 + w_l) = Σ_{j ⊇ k} X_j`, so the novel coefficients are the subset
//!   sums of the `B` coefficients (`a_j = Σ_{k ⊆ j} b_k`), and in characteristic 2 the same transform inverts it.

use primitives::field::{F64, F192};

/// The novel coefficients, limb by limb, of the E-polynomial whose values on `V_r` are `values`.
pub fn novel_limbs(values: &[F192]) -> [Vec<F64>; 3] {
    let mut limbs =
        [0, 1, 2].map(|k| parallel::map_collect(values.len(), |i| F64([values[i].c0, values[i].c1, values[i].c2][k])));
    let [a, b, c] = &mut limbs;
    // The three limbs' passes in the same dispatches.
    quotient::ntt::coefficients_cols(&mut [&mut a[..], &mut b[..], &mut c[..]], F64::ZERO);
    limbs
}

/// [`novel_limbs`] of several E-polynomials, the inverse transforms of those of one length in the same dispatches.
pub fn novel_limbs_many(values: &[&[F192]]) -> Vec<[Vec<F64>; 3]> {
    let mut out: Vec<[Vec<F64>; 3]> = values
        .iter()
        .map(|v| [0, 1, 2].map(|k| parallel::map_collect(v.len(), |i| F64([v[i].c0, v[i].c1, v[i].c2][k]))))
        .collect();
    let mut lengths: Vec<usize> = values.iter().map(|v| v.len()).collect();
    lengths.sort_unstable();
    lengths.dedup();
    for len in lengths {
        let mut cols: Vec<&mut [F64]> = out
            .iter_mut()
            .filter(|l| l[0].len() == len)
            .flat_map(|l| l.iter_mut().map(|v| &mut v[..]))
            .collect();
        quotient::ntt::coefficients_cols(&mut cols, F64::ZERO);
    }
    out
}

/// `Σ_k b_k B_k(t)` for `B` coefficients `b` of a K-column: the multilinear extension at the digits `w[..r]`.
pub fn eval_k(b: &[F64], w: &[F192]) -> F192 {
    let r = b.len().trailing_zeros() as usize;
    primitives::multilinear::mle_eval_par(b, &w[..r])
}

/// [`eval_k`] for an E-column held as its three limbs: `Σ_l y^l Σ_k b_(l,k) B_k(t)`.
pub fn eval_limbs(b: [&[F64]; 3], w: &[F192]) -> F192 {
    let y = [F192::ONE, F192::new(0, 1, 0), F192::new(0, 0, 1)];
    b.iter()
        .zip(y)
        .fold(F192::ZERO, |acc, (limb, y)| acc + y * eval_k(limb, w))
}

#[cfg(test)]
mod tests {
    use super::*;
    use quotient::domain::{coefficients, point as omega};

    /// The digits `w_0(x), …, w_{count-1}(x)` of a K point.
    fn digits_k(x: F64, count: usize) -> Vec<F64> {
        std::iter::successors(Some(x), |&w| Some(w.square() + w))
            .take(count)
            .collect()
    }

    fn rng(seed: u64) -> impl FnMut() -> u64 {
        let mut state = seed | 1;
        move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        }
    }

    /// `B` coefficients read at the digits are the polynomial: at the points of `V_r` (its values) and off it.
    #[test]
    fn b_basis_is_the_multilinear_at_the_digits() {
        let mut next = rng(9);
        let r = 10;
        let vals: Vec<F64> = (0..1 << r).map(|_| F64(next())).collect();
        let mut novel = vals.clone();
        coefficients(&mut novel, F64::ZERO);
        let mut b = novel.clone();
        quotient::ntt::subset_sums(&mut b);
        for i in [0usize, 1, 5, 1000, 1023] {
            let w: Vec<F192> = digits_k(omega(i), r).into_iter().map(F192::from).collect();
            assert_eq!(eval_k(&b, &w), F192::from(vals[i]));
        }
        // Off the subspace: against the novel basis evaluated directly.
        let x = omega(5000);
        let w: Vec<F192> = digits_k(x, r).into_iter().map(F192::from).collect();
        let direct = quotient::domain::evaluate(&novel, 0, 1, &w);
        assert_eq!(eval_k(&b, &w), direct);
    }
}
