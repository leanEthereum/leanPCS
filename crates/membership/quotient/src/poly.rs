// Part of this repository. Moved here, unchanged, from the earlier membership protocol's `protocol.rs`.
// MIT OR Apache-2.0; see AGENTS.md.
//! The prover's polynomial kernels in the novel basis (`crate::domain`): products and quotients by the variable
//! ([`mul_x`], [`div_x`]), evaluations of interleaved polynomials (`evaluate_interleaved`), and the accumulation of
//! `K`-columns into `E`-limbs (`add_mixed`). Used by v5z's prover ([`crate::v5z::prover`]) and by
//! `crates/leanvm/rec`'s.

use primitives::field::{F64, F192, F192Unreduced};

use crate::ntt::{ESplat, Kx8, MixedSum};

/// The words of a run the workers write at once.
const COPY_RUN: usize = 1 << 16;

/// `low(j)`, the lowest power of two in `j > 0`.
fn low(j: usize) -> usize {
    j.isolate_lowest_one()
}

/// `x F` in the novel basis, `F` of `f.len() = 2^k` coefficients: the product's first `2^k` coefficients into `out`,
/// and its coefficient `2^k` returned (`F`'s top one: the basis is monic). With `F = F_e(w_1) + x F_o(w_1)` and
/// `x^2 = w_1 + x`, `x F = w_1 F_o(w_1) + x (F_e + F_o)(w_1)`, the even part again a product by the variable, one
/// level up; unrolled, coefficient `j ≥ 1` is `f[j − 1] + f[j + low(j) − 1]` and coefficient 0 is zero. No product:
/// the basis's own structure.
pub fn mul_x(f: &[F64], out: &mut [F64]) -> F64 {
    let len = f.len();
    assert!(len.is_power_of_two() && out.len() == len);
    parallel::chunks_mut(out, COPY_RUN, |chunk, out| {
        let base = chunk * COPY_RUN;
        for (i, o) in out.iter_mut().enumerate() {
            *o = mul_x_word(f, base + i);
        }
    });
    f[len - 1]
}

/// Coefficient `j < f.len()` of [`mul_x`]'s product.
#[inline(always)]
pub(crate) fn mul_x_word(f: &[F64], j: usize) -> F64 {
    if j == 0 {
        F64::ZERO
    } else {
        f[j - 1] + f[j + low(j) - 1]
    }
}

/// `F` and `r` with `G = x F + r`, `G` of `g.len() = 2^k` coefficients in the novel basis: `F`'s coefficients into
/// `out` (its top one zero) and `r = G(0) = g[0]` returned. The inverse of [`mul_x`]: `f[i] = g[i + 1] + f[i +
/// low(i + 1)]`, a sum along `j ↦ j + low(j)` from `j = i + 1`, made level by level from the largest `low(j)` down,
/// the words of a level independent: the levels of `low(j)` at least a block's length over the whole table, then
/// each block's own, in cache, from the word its block's end holds.
pub fn div_x(g: &[F64], out: &mut [F64]) -> F64 {
    let len = g.len();
    assert!(len.is_power_of_two() && out.len() == len);
    const BLOCK: usize = 1 << 12;
    let block = len.min(BLOCK);
    out[len - 1] = F64::ZERO;
    let ptr = parallel::SendPtr(out.as_mut_ptr());
    // `j = step (2 i + 1)`: `out[j − 1] = g[j] + out[j + step − 1]`, the latter of a level made before (its `low` is
    // at least `2 step`) or zero past the end.
    let level = |step: usize, i: usize| {
        let j = step * (2 * i + 1);
        // SAFETY: a level writes the words `j − 1`, `low(j) = step`, each once, and reads only words of larger
        // `low`, written by the levels before.
        unsafe {
            let above = if j + step < len {
                *ptr.add(j + step - 1)
            } else {
                F64::ZERO
            };
            *ptr.add(j - 1) = g[j] + above;
        }
    };
    let mut step = len / 2;
    while step >= block {
        let count = len / (2 * step);
        const TASK: usize = 1 << 12;
        parallel::for_each(count.div_ceil(TASK), |task| {
            (task * TASK..((task + 1) * TASK).min(count)).for_each(|i| level(step, i));
        });
        step /= 2;
    }
    // Each block's levels below its length: its words `j − 1`, `j` inside it, read words inside it or its last,
    // `(k + 1) block − 1`, of a level above.
    parallel::for_each(len / block, |k| {
        let mut step = block / 2;
        while step >= 1 {
            let per = block / (2 * step);
            (k * per..(k + 1) * per).for_each(|i| level(step, i));
            step /= 2;
        }
    });
    g[0]
}

/// [`crate::domain::evaluate`] of the `step` interleaved polynomials of `coeffs` (the `j`-th of coefficients
/// `coeffs[j + step * i]`) at once: `sum_i c_i prod_(k in i) digits[k]`, as the products of a table of the low
/// digits' and one of the high digits', the low sums accumulated unreduced, in parallel over the high index.
pub(crate) fn evaluate_interleaved(coeffs: &[F64], step: usize, digits: &[F192]) -> Vec<F192> {
    let d = digits.len();
    // A committed table may hold fewer words, its trailing zero lanes left out (`opening::commit`): the rest zero.
    let len = coeffs.len();
    assert!(
        len <= step << d && len.is_multiple_of(step),
        "the leading words of the {step} polynomials"
    );
    // `t[i]` the product of the digits at `i`'s bits.
    let tensor = |digits: &[F192]| {
        let mut t = vec![F192::ONE];
        for &x in digits {
            let len = t.len();
            for i in 0..len {
                let v = t[i] * x;
                t.push(v);
            }
        }
        t
    };
    let low = d.min(10);
    let (low_weights, high_weights) = (tensor(&digits[..low]), tensor(&digits[low..]));
    let run = step << low;
    let sums: Vec<Vec<F192>> = parallel::map_collect(high_weights.len(), |high| {
        let block = &coeffs[(high * run).min(len)..((high + 1) * run).min(len)];
        let mut acc = vec![F192Unreduced::ZERO; step];
        for (lo, cs) in block.chunks_exact(step).enumerate() {
            for (a, &c) in acc.iter_mut().zip(cs) {
                *a ^= low_weights[lo].mul_base_unreduced(c);
            }
        }
        acc.into_iter().map(|a| high_weights[high] * a.reduce()).collect()
    });
    (0..step)
        .map(|j| sums.iter().fold(F192::ZERO, |acc, s| acc + s[j]))
        .collect()
}

/// `q_e[j] += limb e of Σ_k c_k f_k[j]` for each limb `e` and word `j`, the `f_k` columns over `K`, eight words a step
/// and one reduction a limb.
pub(crate) fn add_mixed(q: [&mut [F64]; 3], terms: &[(F192, &[F64])]) {
    let [q0, q1, q2] = q;
    let len = q0.len();
    assert!(q1.len() == len && q2.len() == len, "three limb columns of one length");
    assert!(len.is_multiple_of(8) && terms.iter().all(|(_, f)| f.len() >= len));
    let terms: Vec<(ESplat, &[F64])> = terms.iter().map(|&(c, f)| (ESplat::new(c), f)).collect();
    const RUN: usize = 1 << 12;
    parallel::map_reduce_chunks_mut(
        [q0, q1, q2],
        [RUN; 3],
        || (),
        || (),
        |(), (), chunk, [q0, q1, q2]| {
            let base = chunk * RUN;
            for s in (0..q0.len()).step_by(8) {
                let mut acc = MixedSum::default();
                for (c, f) in &terms {
                    acc.add(c, Kx8::load(&f[base + s..]));
                }
                for (q, l) in [&mut q0[..], &mut q1[..], &mut q2[..]]
                    .into_iter()
                    .zip(acc.reduce().limbs())
                {
                    (Kx8::load(&q[s..]) + l).store_to(&mut q[s..]);
                }
            }
        },
        |(), ()| (),
    );
}

#[cfg(test)]
mod tests {
    use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};

    use super::*;
    use crate::opening;

    /// `F(r)` in the novel basis, `f` its coefficients.
    fn novel(f: &[F64], r: F192) -> F192 {
        let digits: Vec<F192> = std::iter::successors(Some(r), |&w| Some(w * w + w))
            .take(f.len().trailing_zeros() as usize)
            .collect();
        evaluate_interleaved(f, 1, &digits)[0]
    }

    /// [`mul_x`] and [`div_x`] are the product by `x` and its inverse in the novel basis, at random points; the
    /// remainder is the polynomial's value at 0; and `X_n / x = Σ_(j < n) X_j`.
    #[test]
    fn products_by_x_in_the_novel_basis() {
        let mut rng = StdRng::seed_from_u64(0xD1);
        for k in [1, 2, 3, 6, 11] {
            let len = 1usize << k;
            let mut f: Vec<F64> = (0..len).map(|_| F64(rng.next_u64())).collect();
            let mut g = vec![F64::ZERO; len];
            let top = mul_x(&f, &mut g);
            let r = F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
            let x_n = std::iter::successors(Some(r), |&w| Some(w * w + w)).nth(k).unwrap();
            assert_eq!(novel(&g, r) + x_n * F192::from(top), r * novel(&f, r), "x F, 2^{k}");
            // Back: exactly when the top coefficient is zero; with a remainder `G(0)` otherwise.
            f[len - 1] = F64::ZERO;
            mul_x(&f, &mut g);
            let c = F64(rng.next_u64());
            g[0] += c;
            let mut back = vec![F64::ZERO; len];
            assert_eq!(div_x(&g, &mut back), c);
            assert_eq!(back, f, "x F / x, 2^{k}");
            let mut x_n_coefficients = vec![F64::ZERO; 2 * len];
            x_n_coefficients[len] = F64::ONE;
            let mut quotient = vec![F64::ZERO; 2 * len];
            assert!(div_x(&x_n_coefficients, &mut quotient).is_zero());
            assert!(quotient[..len].iter().all(|&q| q == F64::ONE) && quotient[len..].iter().all(|q| q.is_zero()));
        }
    }

    /// A committed table whose top lane is zero holds fewer words (`opening::commit` leaves trailing zero lanes out):
    /// the interleaved evaluation of the witness's row polynomials, and the claim on it, are the whole table's.
    #[test]
    fn a_trimmed_witness_table_evaluates_as_the_whole() {
        let mut rng = StdRng::seed_from_u64(0x7E1);
        let m = 16;
        let n = 1usize << m;
        let mut table: Vec<F64> = (0..n).map(|_| F64(rng.next_u64())).collect();
        table[n - n / 64..].fill(F64::ZERO);
        let committed = opening::commit(table.clone(), false);
        assert!(committed.words().len() < n, "the zero lane is left out");
        let t = F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64());
        let digits: Vec<F192> = std::iter::successors(Some(t), |&w| Some(w * w + w)).take(m).collect();
        assert_eq!(
            evaluate_interleaved(committed.words(), 4, &digits[2..m]),
            evaluate_interleaved(&table, 4, &digits[2..m])
        );
        assert_eq!(
            evaluate_interleaved(committed.words(), 1, &digits),
            evaluate_interleaved(&table, 1, &digits)
        );
        let point: Vec<F192> = (0..m)
            .map(|_| F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64()))
            .collect();
        assert_eq!(
            opening::evaluate(committed.words(), &point),
            opening::evaluate(&table, &point)
        );
    }
}
