// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The Cantor basis of `K` and the two encodings of a column.
//!
//! `ω_i = Σ_k i_k β_k` with the Cantor basis `β`, `V_r = {ω_i : i < 2^r}`, and the subspace polynomials `w_0 = X`,
//! `w_(r+1) = w_r^2 + w_r`. A column of `2^r` rows committed in basis `B` has the polynomial whose value at `t` is the
//! multilinear extension of its words at `(w_0(t), …, w_(r−1)(t))`. A column committed as values is read at `t` at the
//! coordinates `y_l(t)`, the `GF(2)`-linear polynomials with `y_l(ω_i) = i_l` on `V_r`.

use leanvm_statement::field::{E, K};
use leanvm_statement::multilinear::extend;
use leanvm_statement::scalar::Scalar;
use primitives::field::F64;
use quotient::domain::point;
use quotient::ntt;
use std::iter::successors;

/// `ω_i`.
pub fn tag(index: u64) -> K {
    K(point(index as usize).0)
}

/// `w_0(t), …, w_(count−1)(t)`.
pub fn digits<S: Scalar>(t: S, count: usize) -> Vec<S> {
    successors(Some(t), |&w| Some(w.square() + w)).take(count).collect()
}

/// `w_m(t) / w_r(t) = Π_(r ≤ j < m) (1 + w_j(t))`, from the digits `w` of `t`.
pub fn ratio<S: Scalar>(w: &[S], r: usize, m: usize) -> S {
    extend(S::one(), &w[r..m])
}

/// The transposed inverse of the Moore matrix `M[j][m] = β_j^(2^m)` gives `a[l][m]` with
/// `y_l(x) = Σ_(m<r) a[l][m] x^(2^m)`.
fn functionals(r: usize) -> Vec<Vec<K>> {
    let mut rows: Vec<Vec<K>> = (0..r)
        .map(|j| {
            let conjugates = successors(Some(tag(1 << j)), |x| Some(x.square())).take(r);
            conjugates.chain((0..r).map(|c| K(u64::from(c == j)))).collect()
        })
        .collect();
    for column in 0..r {
        let pivot = (column..r)
            .find(|&i| rows[i][column].0 != 0)
            .expect("the Moore matrix is invertible");
        rows.swap(column, pivot);
        let inverse = rows[column][column].inv();
        let pivot_row: Vec<K> = rows[column].iter().map(|&x| x * inverse).collect();
        for (i, row) in rows.iter_mut().enumerate() {
            if i == column {
                row.clone_from(&pivot_row);
            } else {
                let factor = row[column];
                row.iter_mut().zip(&pivot_row).for_each(|(x, &p)| *x = *x + factor * p);
            }
        }
    }
    (0..r).map(|l| (0..r).map(|m| rows[m][r + l]).collect()).collect()
}

/// `y_0(t), …, y_(r−1)(t)`.
pub fn coordinates<S: Scalar>(t: S, r: usize) -> Vec<S> {
    let conjugates: Vec<S> = successors(Some(t), |&x| Some(x.square())).take(r).collect();
    functionals(r)
        .iter()
        .map(|row| S::sum(row.iter().zip(&conjugates).map(|(&a, &x)| S::constant(E::from(a)) * x)))
        .collect()
}

/// Values on `V_r` to coefficients in basis `B`.
pub fn to_basis(values: &[F64]) -> Vec<F64> {
    let mut coefficients = vec![F64::ZERO; values.len()];
    ntt::coefficients_from(values, &mut coefficients, F64::ZERO);
    ntt::subset_sums(&mut coefficients);
    coefficients
}

/// Values on `V_r` to values on `β_r + V_r`, for columns of any sizes, those of one size in one pass.
pub fn to_cosets(columns: &[&[F64]]) -> Vec<Vec<F64>> {
    let mut out = vec![Vec::new(); columns.len()];
    let mut sizes: Vec<usize> = columns.iter().map(|c| c.len()).collect();
    sizes.sort_unstable();
    sizes.dedup();
    for size in sizes {
        let at: Vec<usize> = (0..columns.len()).filter(|&i| columns[i].len() == size).collect();
        let mut cosets = ntt::coefficients_cols_of(&at.iter().map(|&i| columns[i]).collect::<Vec<_>>(), F64::ZERO);
        ntt::values_cols(
            &mut cosets.iter_mut().map(Vec::as_mut_slice).collect::<Vec<_>>(),
            point(size),
        );
        at.into_iter().zip(cosets).for_each(|(i, coset)| out[i] = coset);
    }
    out
}

#[cfg(test)]
mod tests {
    use crate::domain::{coordinates, digits, tag};
    use leanvm_statement::field::E;

    /// `w_l(ω_i) = ω_(i >> l)` and `y_l(ω_i) = i_l` on `V_r`.
    #[test]
    fn digits_and_coordinates_read_the_index() {
        let r = 9;
        for i in [0u64, 1, 5, 300, 511] {
            let x = E::from(tag(i));
            let w = digits(x, r + 1);
            assert!((0..=r).all(|l| w[l] == E::from(tag(i >> l))));
            let y = coordinates(x, r);
            assert!((0..r).all(|l| y[l] == E::new(i >> l & 1, 0, 0)));
        }
    }
}
