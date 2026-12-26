// Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
// file crates/flock/src/quotient/domain.rs: copied unchanged but for this header, the basis continued to `EXT_BASIS`
// vectors (`beta_ext`), `chain` generic over the field (`K` or `E`), and its row polynomial and coordinates left out
// (no caller since the earlier membership protocol). MIT OR Apache-2.0; see AGENTS.md.
//! The Cantor basis of `GF(2^64)`, its subspaces, and the additive transform between a polynomial's novel-basis
//! coefficients and its values on a coset.

use std::ops::{Add, Mul};
use std::sync::OnceLock;

use primitives::field::{F64, F192};

/// Basis vectors of [`beta`]: enough for a quotient domain of `2^26` points.
pub const BASIS: usize = 28;

/// Basis vectors of [`beta_ext`], the same basis continued: enough for the reduction at `2^31` rows. [`beta`] is its first [`BASIS`].
pub const EXT_BASIS: usize = 36;

/// `S(x) = x^2 + x`.
pub fn s(x: F64) -> F64 {
    x.square() + x
}

/// `beta[0] = 1` and `S(beta[k + 1]) = beta[k]`, each the solution with its low bit clear.
pub fn beta() -> &'static [F64; BASIS] {
    <&[F64; BASIS]>::try_from(&beta_ext()[..BASIS]).expect("a prefix")
}

/// [`beta`] continued to [`EXT_BASIS`] vectors.
pub fn beta_ext() -> &'static [F64; EXT_BASIS] {
    static BETA: OnceLock<[F64; EXT_BASIS]> = OnceLock::new();
    BETA.get_or_init(|| {
        // `S` is linear over GF(2): reduce its matrix once, keeping what each pivot was made of.
        let mut pivots = [(0u64, 0u64); 64];
        for j in 0..64 {
            let (mut image, mut source) = (s(F64(1 << j)).0, 1u64 << j);
            while image != 0 {
                let top = 63 - image.leading_zeros() as usize;
                if pivots[top].0 == 0 {
                    pivots[top] = (image, source);
                    break;
                }
                image ^= pivots[top].0;
                source ^= pivots[top].1;
            }
        }
        let solve = |target: F64| {
            let (mut image, mut source) = (target.0, 0u64);
            while image != 0 {
                let top = 63 - image.leading_zeros() as usize;
                assert!(pivots[top].0 != 0, "outside the image of S");
                image ^= pivots[top].0;
                source ^= pivots[top].1;
            }
            F64(source & !1)
        };
        let mut beta = [F64::ONE; EXT_BASIS];
        for k in 1..EXT_BASIS {
            beta[k] = solve(beta[k - 1]);
        }
        beta
    })
}

/// `B(i)`: the point of index `i`, the sum of `beta[k]` over its bits.
pub fn point(index: usize) -> F64 {
    static TABLES: OnceLock<Vec<[F64; 256]>> = OnceLock::new();
    let tables = TABLES.get_or_init(|| {
        (0..EXT_BASIS.div_ceil(8))
            .map(|byte| {
                std::array::from_fn(|low| {
                    (0..8)
                        .filter(|bit| (low >> bit) & 1 == 1 && 8 * byte + bit < EXT_BASIS)
                        .fold(F64::ZERO, |acc, bit| acc + beta_ext()[8 * byte + bit])
                })
            })
            .collect()
    });
    debug_assert!(index >> EXT_BASIS == 0);
    tables.iter().enumerate().fold(F64::ZERO, |acc, (byte, table)| {
        acc + table[(index >> (8 * byte)) & 0xff]
    })
}

/// `w_k(x)` for `k < count`: `w_0 = x`, `w_{k+1} = S(w_k)`, in `K` or in `E`.
pub fn chain<T: Copy + Add<Output = T> + Mul<Output = T>>(x: T, count: usize) -> Vec<T> {
    std::iter::successors(Some(x), |&w| Some(w * w + w))
        .take(count)
        .collect()
}

/// What the transform moves: the field, or its extension.
pub trait Module: Copy + Send + Sync + Add<Output = Self> {
    fn scale(self, by: F64) -> Self;
}

impl Module for F64 {
    fn scale(self, by: F64) -> Self {
        self * by
    }
}

impl Module for F192 {
    fn scale(self, by: F64) -> Self {
        self.mul_base(by)
    }
}

/// Blocks at most this long are transformed whole by one worker.
const LEAF: usize = 1 << 14;

fn forward_layer<M: Module>(lo: &mut [M], hi: &mut [M], lambda: F64) {
    for (a, b) in lo.iter_mut().zip(hi) {
        *a = *a + b.scale(lambda);
        *b = *b + *a;
    }
}

fn inverse_layer<M: Module>(lo: &mut [M], hi: &mut [M], lambda: F64) {
    for (a, b) in lo.iter_mut().zip(hi) {
        *b = *b + *a;
        *a = *a + b.scale(lambda);
    }
}

/// The layers `layers` (in the order given) of the transform on `data`, block `first` of its layer onwards.
fn layers<M: Module>(data: &mut [M], first: usize, offsets: &[F64], order: &[usize], forward: bool) {
    for &k in order {
        let block = 2 << k;
        for (j, chunk) in data.chunks_exact_mut(block).enumerate() {
            // `w_k` is constant on a block's low half.
            let lambda = offsets[k] + point(2 * (first / block + j));
            let (lo, hi) = chunk.split_at_mut(block / 2);
            if forward {
                forward_layer(lo, hi, lambda);
            } else {
                inverse_layer(lo, hi, lambda);
            }
        }
    }
}

/// Layers `k` and `k - 1` in one pass: each entry of a block's four quarters meets both of its butterflies.
fn fused<M: Module>(data: &mut [M], k: usize, offsets: &[F64], forward: bool) {
    let block = 2 << k;
    let quarter = block / 4;
    let piece = quarter.min(LEAF);
    let pieces = quarter / piece;
    let base = parallel::SendPtr(data.as_mut_ptr());
    parallel::for_each(data.len() / block * pieces, |task| {
        let (j, p) = (task / pieces, task % pieces);
        let (high, low) = (
            offsets[k] + point(2 * j),
            [offsets[k - 1] + point(4 * j), offsets[k - 1] + point(4 * j + 2)],
        );
        // SAFETY: a task touches its own piece of each quarter of its own block.
        let [q0, q1, q2, q3] = [0, 1, 2, 3].map(|r| unsafe { base.slice(j * block + r * quarter + p * piece, piece) });
        for i in 0..piece {
            let (mut a0, mut a1, mut a2, mut a3) = (q0[i], q1[i], q2[i], q3[i]);
            if forward {
                a0 = a0 + a2.scale(high);
                a2 = a2 + a0;
                a1 = a1 + a3.scale(high);
                a3 = a3 + a1;
                a0 = a0 + a1.scale(low[0]);
                a1 = a1 + a0;
                a2 = a2 + a3.scale(low[1]);
                a3 = a3 + a2;
            } else {
                a1 = a1 + a0;
                a0 = a0 + a1.scale(low[0]);
                a3 = a3 + a2;
                a2 = a2 + a3.scale(low[1]);
                a2 = a2 + a0;
                a0 = a0 + a2.scale(high);
                a3 = a3 + a1;
                a1 = a1 + a3.scale(high);
            }
            (q0[i], q1[i], q2[i], q3[i]) = (a0, a1, a2, a3);
        }
    });
}

fn transform<M: Module>(data: &mut [M], offset: F64, forward: bool) {
    let m = data.len().trailing_zeros() as usize;
    assert_eq!(data.len(), 1 << m);
    let offsets = chain(offset, m);
    let split = m.min(LEAF.trailing_zeros() as usize);
    let (small, large): (Vec<usize>, Vec<usize>) = if forward {
        ((0..split).rev().collect(), (split..m).rev().collect())
    } else {
        ((0..split).collect(), (split..m).collect())
    };
    let leaves = |data: &mut [M]| {
        parallel::chunks_mut(data, 1 << split, |j, chunk| {
            layers(chunk, j << split, &offsets, &small, forward)
        });
    };
    let wide = |data: &mut [M]| {
        // Two layers a pass over memory where the layers allow it.
        for pair in large.chunks(2) {
            match *pair {
                [a, b] => fused(data, a.max(b), &offsets, forward),
                [k] => {
                    let block = 2 << k;
                    for (j, chunk) in data.chunks_exact_mut(block).enumerate() {
                        let lambda = offsets[k] + point(2 * j);
                        let (lo, hi) = chunk.split_at_mut(block / 2);
                        parallel::map_reduce_chunks_mut(
                            [lo, hi],
                            [LEAF; 2],
                            || (),
                            || (),
                            |(), (), _, [lo, hi]| {
                                if forward {
                                    forward_layer(lo, hi, lambda);
                                } else {
                                    inverse_layer(lo, hi, lambda);
                                }
                            },
                            |(), ()| (),
                        );
                    }
                }
                _ => unreachable!(),
            }
        }
    };
    if forward {
        wide(data);
        leaves(data);
    } else {
        leaves(data);
        wide(data);
    }
}

/// Coefficients to values: entry `i` becomes the polynomial at `offset + B(i)`.
pub fn values<M: Module>(data: &mut [M], offset: F64) {
    transform(data, offset, true);
}

/// [`values`] on at most one worker's block (`LEAF` entries), by the calling thread alone (no dispatch to the pool,
/// so callable from a pool task): its leaves' layers, as [`values`] runs them on one block, so the same values.
pub(crate) fn values_small<M: Module>(data: &mut [M], offset: F64) {
    let m = data.len().trailing_zeros() as usize;
    assert!(data.len().is_power_of_two() && data.len() <= LEAF);
    let order: Vec<usize> = (0..m).rev().collect();
    layers(data, 0, &chain(offset, m), &order, true);
}

/// Values at `offset + B(i)` to coefficients.
pub fn coefficients<M: Module>(data: &mut [M], offset: F64) {
    transform(data, offset, false);
}

/// The polynomial of coefficients `coeffs[first + step * i]` at the point whose `w_k` are `digits`.
pub fn evaluate(coeffs: &[F64], first: usize, step: usize, digits: &[F192]) -> F192 {
    let len = 1 << digits.len();
    let at = |i: usize| coeffs[first + step * i];
    let Some((&low, rest)) = digits.split_first() else {
        return F192::from(at(0));
    };
    let mut folded: Vec<F192> = parallel::map_collect(len / 2, |i| F192::from(at(2 * i)) + low.mul_base(at(2 * i + 1)));
    for &digit in rest {
        let half = folded.len() / 2;
        for i in 0..half {
            folded[i] = folded[2 * i] + digit * folded[2 * i + 1];
        }
        folded.truncate(half);
    }
    folded[0]
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{RngCore as _, SeedableRng as _, rngs::StdRng};

    /// The transform inverts itself and agrees with direct evaluation, on a coset; a sum over the subspace is the
    /// top coefficient.
    #[test]
    fn transform_matches_the_basis() {
        let mut rng = StdRng::seed_from_u64(0xD0);
        let (m, offset) = (6, beta()[9]);
        let coeffs: Vec<F64> = (0..1 << m).map(|_| F64(rng.next_u64())).collect();
        let direct = |x: F64| {
            let w: Vec<F192> = chain(x, m).into_iter().map(F192::from).collect();
            evaluate(&coeffs, 0, 1, &w)
        };
        for offset in [F64::ZERO, offset] {
            let mut data = coeffs.clone();
            values(&mut data, offset);
            for (i, &v) in data.iter().enumerate() {
                assert_eq!(F192::from(v), direct(offset + point(i)));
            }
            if offset.is_zero() {
                let sum = data.iter().fold(F64::ZERO, |acc, &v| acc + v);
                assert_eq!(sum, coeffs[(1 << m) - 1]);
            }
            coefficients(&mut data, offset);
            assert_eq!(data, coeffs);
        }

        // The basis is a Cantor basis, as `Base.QuotientSecurity.Cantor`'s `CantorBasis` asks.
        assert_eq!(beta()[0], F64::ONE);
        assert!((0..BASIS - 1).all(|k| s(beta()[k + 1]) == beta()[k]));
        assert!((0..EXT_BASIS - 1).all(|k| s(beta_ext()[k + 1]) == beta_ext()[k]));
        assert_eq!(&beta_ext()[..BASIS], beta());
    }

    /// Above one worker's block the layers are fused in pairs: the transform still matches the basis there.
    #[test]
    fn wide_transform_matches_the_basis() {
        let mut rng = StdRng::seed_from_u64(0xD2);
        let (m, offset) = (19, beta()[21]);
        let coeffs: Vec<F192> = (0..1 << m)
            .map(|_| F192::new(rng.next_u64(), rng.next_u64(), rng.next_u64()))
            .collect();
        let mut data = coeffs.clone();
        values(&mut data, offset);
        for _ in 0..4 {
            let i = rng.next_u64() as usize & ((1 << m) - 1);
            let w: Vec<F192> = chain(offset + point(i), m).into_iter().map(F192::from).collect();
            let direct = (0..1usize << m).fold(F192::ZERO, |acc, j| {
                acc + (0..m).filter(|k| (j >> k) & 1 == 1).fold(coeffs[j], |p, k| p * w[k])
            });
            assert_eq!(data[i], direct);
        }
        coefficients(&mut data, offset);
        assert_eq!(data, coeffs);
    }

    /// Digit `k` of a cell is its bit `k` plus a function of its higher bits, at the protocol's size: what
    /// `Base.QuotientSecurity.Encoding`'s `sum_digitsEval` assumes of the cells.
    #[test]
    fn digits_are_triangular() {
        let mut rng = StdRng::seed_from_u64(0xD1);
        let m = 22;
        for _ in 0..2000 {
            let i = rng.next_u64() as usize & ((1 << m) - 1);
            let digits = chain(point(i), m);
            for (k, &digit) in digits.iter().enumerate() {
                let higher = i & !((2 << k) - 1);
                assert_eq!(digit + chain(point(higher), m)[k], F64(((i >> k) & 1) as u64));
            }
        }
    }
}
