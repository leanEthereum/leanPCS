// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The Frobenius form of the weighted sum, `C_ι = Σ_k ψ^k(t_k)`, and its six folds.

use crate::prover::load;
use crate::prover::weights::Weights;
use crate::prover::witness::transpose8;
use crate::{LANES, PACK, Packs, Table, USED_ROWS, dual, psi};
use leanvm_statement::field::{E, K, ONE, ZERO};
use leanvm_statement::scalar::powers;
use leanvm_verifier::keccak::RMFE_EMBED;
use primitives::field::{F64, F64x8, F192, F192x8, Prod8};
use std::array::from_fn;

/// A product of two embeddings has degree at most 46.
const PRODUCT_BITS: usize = 48;

/// One pass over `B` supplies the product bit sums for `t_k` and the first row round. Pair `m` contains packs `2m`
/// and `2m + 1`, with column words `s` and `t`.
pub struct BitSums {
    /// `Σ u^(2m) H_x(q) [bit b of s(x + 1) s(x + 2)]`.
    even: [E; PRODUCT_BITS],
    /// The same of `t(x + 1) t(x + 2)`.
    odd: [E; PRODUCT_BITS],
    /// The same of `(s + t)(x + 1) (s + t)(x + 2)`.
    sum: [E; PRODUCT_BITS],
    /// `Σ u^(2m) L_x(q) s(x)` and `Σ u^(2m) L_x(q) (s + t)(x)`.
    linear: [E; 2],
    /// `Σ u^p H_x(q) [bit b of B(x + 1) B(x + 2)]` over the nested packs `p`.
    nested: [E; PRODUCT_BITS],
}

impl BitSums {
    /// Each row and column of `table` contributes eight pairs of packs at a time. The products' transposed bits index
    /// tables of sums of eight powers of `u²`, from the power `u^first` of the table's first pack.
    pub fn new(table: Table, words: &[F64], weights: &Weights, u: E) -> Self {
        let pairs = table.count() / 2;
        let offset = u.pow(table.first as u64);
        let squares: Vec<F192> = powers(u.square(), pairs)
            .into_iter()
            .map(|x| F192::from(offset * x))
            .collect();
        let power_sums: Vec<[Wide; 256]> = squares
            .as_chunks::<8>()
            .0
            .iter()
            .map(|powers| {
                let mut sums = [[0; 4]; 256];
                for mask in 1..256usize {
                    let power = powers[mask.trailing_zeros() as usize];
                    sums[mask] = xor(sums[mask & (mask - 1)], [power.c0, power.c1, power.c2, 0]);
                }
                sums
            })
            .collect();
        let chunk_words =
            |x: usize, q: usize, chunk: usize| &words[table.column(x) + table.word(16 * chunk, q)..][..16];
        let zero = || Self {
            even: [ZERO; PRODUCT_BITS],
            odd: [ZERO; PRODUCT_BITS],
            sum: [ZERO; PRODUCT_BITS],
            linear: [ZERO; 2],
            nested: [ZERO; PRODUCT_BITS],
        };
        let sums = parallel::fold_reduce(
            USED_ROWS,
            zero,
            |total, q| {
                let mut bits = [[[[0; 4]; PRODUCT_BITS]; 3]; 5];
                let mut linear = [[Prod8::ZERO; 2]; 5];
                for (chunk, sums) in power_sums.iter().enumerate() {
                    let words: [&[F64]; 5] = from_fn(|x| chunk_words(x, q, chunk));
                    let power = F192x8::from_array(squares[8 * chunk..][..8].try_into().expect("eight powers"));
                    for x in 0..5 {
                        let (a, b, own) = (words[(x + 1) % 5], words[(x + 2) % 5], words[x]);
                        let products: [[u64; 8]; 3] = [
                            from_fn(|i| (a[2 * i] * b[2 * i]).0),
                            from_fn(|i| (a[2 * i + 1] * b[2 * i + 1]).0),
                            from_fn(|i| ((a[2 * i] + a[2 * i + 1]) * (b[2 * i] + b[2 * i + 1])).0),
                        ];
                        for (bits, products) in bits[x].iter_mut().zip(&products) {
                            for byte in 0..PRODUCT_BITS / 8 {
                                let rows =
                                    (0..8).fold(0, |rows, i| rows | (products[i] >> (8 * byte) & 0xff) << (8 * i));
                                for (z, mask) in transpose8(rows).to_le_bytes().into_iter().enumerate() {
                                    bits[8 * byte + z] = xor(bits[8 * byte + z], sums[mask as usize]);
                                }
                            }
                        }
                        let even = F64x8::from_array(&from_fn(|i| own[2 * i]));
                        let sum = F64x8::from_array(&from_fn(|i| own[2 * i] + own[2 * i + 1]));
                        linear[x][0] ^= power.mul_base_unreduced(even);
                        linear[x][1] ^= power.mul_base_unreduced(sum);
                    }
                }
                for x in 0..5 {
                    let h = weights.product[q][x];
                    let e = |w: Wide| E::new(w[0], w[1], w[2]);
                    for b in 0..PRODUCT_BITS {
                        total.even[b] += h * e(bits[x][0][b]);
                        total.odd[b] += h * e(bits[x][1][b]);
                        total.sum[b] += h * e(bits[x][2][b]);
                    }
                    for i in 0..2 {
                        total.linear[i] += weights.linear[q][x] * E::from(linear[x][i].reduce());
                    }
                }
            },
            |mut a, b| {
                for i in 0..PRODUCT_BITS {
                    a.even[i] += b.even[i];
                    a.odd[i] += b.odd[i];
                    a.sum[i] += b.sum[i];
                }
                a.linear = [a.linear[0] + b.linear[0], a.linear[1] + b.linear[1]];
                a
            },
        );
        Self {
            nested: nested_sums(table, words, weights, u),
            ..sums
        }
    }

    /// The products' terms of `t_k`, `m_k Σ φ^k(u^p H_x(q)) B(x + 1) B(x + 2)`, for each `k`.
    pub fn terms(&self, u: E) -> [E; 64] {
        let sums = conjugate_sums(from_fn(|b| self.even[b] + u * self.odd[b] + self.nested[b]));
        from_fn(|k| sums[k] * dual().decode[k])
    }

    /// For `M(a) = Σ_k f_k m_k φ^k(a)`, each pair uses `h = M(u^(2m) H)` and `h + h' = M(u^(2m) (1 + u) H)`. The
    /// product at the odd pack is the sum of the three bit sums.
    pub fn message(&self, u: E, factors: &[E]) -> [E; 3] {
        let coefficients: Vec<E> = factors.iter().zip(dual().decode).map(|(&f, m)| f * m).collect();
        let image = |v: [E; PRODUCT_BITS]| -> E {
            let sums = conjugate_sums(v);
            (0..64).fold(ZERO, |image, k| image + coefficients[k] * sums[k])
        };
        let one_plus_u = ONE + u;
        let middle = from_fn(|b| one_plus_u * (self.even[b] + self.sum[b] + self.odd[b]));
        [
            image(self.even) + self.linear[0],
            image(self.sum) + image(middle) + one_plus_u * self.linear[1],
            image(from_fn(|b| one_plus_u * self.sum[b])),
        ]
    }
}

/// The bit sums of the products of the nested packs of `table`, pack `p` weighed by `u^p`.
fn nested_sums(table: Table, words: &[F64], weights: &Weights, u: E) -> [E; PRODUCT_BITS] {
    let nested = table.nested_packs();
    let offset = u.pow(table.nested.unwrap_or(0) as u64);
    let up: Vec<E> = powers(u, nested).into_iter().map(|x| offset * x).collect();
    parallel::fold_reduce(
        USED_ROWS,
        || [ZERO; PRODUCT_BITS],
        |total, q| {
            for (e, &up) in up.iter().enumerate() {
                let word = |x: usize| words[table.column(x % 5) + table.nested_word(e, q)];
                for x in 0..5 {
                    let (product, h) = ((word(x + 1) * word(x + 2)).0, up * weights.product[q][x]);
                    (0..PRODUCT_BITS)
                        .filter(|b| product >> b & 1 == 1)
                        .for_each(|b| total[b] += h);
                }
            }
        },
        |a, b| from_fn(|i| a[i] + b[i]),
    )
}

/// An element of `E` in four words, for one vector add.
type Wide = [u64; 4];

fn xor(a: Wide, b: Wide) -> Wide {
    from_fn(|i| a[i] ^ b[i])
}

/// `Σ_b g^b φ^k(v_b)` for each `k < 64`.
fn conjugate_sums(mut v: [E; PRODUCT_BITS]) -> [E; 64] {
    from_fn(|_| {
        let sum = v.iter().enumerate().fold(ZERO, |sum, (b, &x)| sum + x * K(1 << b));
        v = v.map(E::square);
        sum
    })
}

/// The raw lanes contribute `Σ_(l, p, i) φ^k(u^p) W_(l, k) φ^k(e_i) Raw(l)[16 p + i]` to each `t_k`, eight
/// conjugates at a time.
pub fn raw_terms(packs: Packs, raw: &[F64], weights: &Weights, u: E) -> [E; 64] {
    let conjugates = conjugates(u, packs);
    let embeddings = embeddings();
    let embedded: [[F192x8; PACK]; 8] =
        from_fn(|g| from_fn(|i| F192x8::from_array(&from_fn(|j| F192::from(E::from(embeddings[8 * g + j][i]))))));
    let forms: Vec<[F192x8; 8]> = weights
        .raw_forms
        .iter()
        .map(|w| from_fn(|g| F192x8::from_array(&from_fn(|j| F192::from(w[8 * g + j])))))
        .collect();
    let sums = parallel::fold_reduce(
        2 * LANES * packs.count(),
        || [Prod8::ZERO; 8],
        |sums, task| {
            let (l, p) = (task >> packs.log, task % packs.count());
            let calls = &raw[l * packs.calls() + PACK * p..][..PACK];
            for (g, sum) in sums.iter_mut().enumerate() {
                let embedded = (0..PACK).fold(Prod8::ZERO, |m, i| {
                    m ^ embedded[g][i].mul_base_unreduced(F64x8::from_array(&[calls[i]; 8]))
                });
                *sum ^= (load(&conjugates[p][8 * g..]) * forms[l][g]).mul_unreduced(embedded.reduce_lanes());
            }
        },
        |mut a, b| {
            a.iter_mut().zip(b).for_each(|(a, b)| *a ^= b);
            a
        },
    );
    let sums = sums.map(|s| s.reduce_lanes().to_array());
    from_fn(|k| E::from(sums[k / 8][k % 8]))
}

/// The folded weight at raw row `l · calls + 16 p + i` is `Σ_k f_k φ^k(u^p) W_(l, k) φ^k(e_i)`. The padding above
/// the 50 lanes has zero weight.
pub fn raw_weights(packs: Packs, weights: &Weights, u: E, factors: &[E]) -> Vec<E> {
    let conjugates = conjugates(u, packs);
    let embeddings = embeddings();
    let halves: [[F64x8; 2]; 64] =
        from_fn(|k| from_fn(|h| F64x8::from_array(&from_fn(|i| F64(embeddings[k][8 * h + i].0)))));
    let scaled: Vec<[E; 64]> = weights
        .raw_forms
        .iter()
        .map(|w| from_fn(|k| factors[k] * w[k]))
        .collect();
    let mut raw = vec![ZERO; 64 * packs.calls()];
    parallel::chunks_mut(&mut raw[..2 * LANES * packs.calls()], PACK, |task, row| {
        let (l, p) = (task >> packs.log, task % packs.count());
        let mut sums = [Prod8::ZERO; 2];
        for k in 0..64 {
            let weight = F192x8::splat(F192::from(scaled[l][k]) * conjugates[p][k]);
            for (sum, &half) in sums.iter_mut().zip(&halves[k]) {
                *sum ^= weight.mul_base_unreduced(half);
            }
        }
        let [low, high] = sums.map(|s| s.reduce_lanes().to_array());
        for (w, x) in row.iter_mut().zip(low.into_iter().chain(high)) {
            *w = E::from(x);
        }
    });
    raw
}

/// `φ^k(u^p)` for each pack `p` and conjugate `k`.
fn conjugates(u: E, packs: Packs) -> Vec<[F192; 64]> {
    let up = powers(u, packs.count());
    parallel::map_collect(packs.count(), |p| {
        let mut conjugate = F192::from(up[p]);
        from_fn(|_| {
            let this = conjugate;
            conjugate = conjugate.square();
            this
        })
    })
}

/// `φ^k(e_i)` for each conjugate `k` and call `i`.
fn embeddings() -> [[K; PACK]; 64] {
    let mut e = RMFE_EMBED.map(|e| K(e as u64));
    from_fn(|_| {
        let this = e;
        e = e.map(K::square);
        this
    })
}

/// For `n = t.len() / 2`, the fold message is `Σ_(k < n) ψ^k(t_(k + n))`.
pub fn upper(t: &[E]) -> E {
    let n = t.len() / 2;
    psi(t[n..].iter().fold(ZERO, |sum, &x| sum.square() + x), n - 1)
}

/// The lower half receives `t_k += φ^k(λ) t_(k + n)` and the fold discards the upper half.
pub fn halve(t: &mut Vec<E>, lambda: E) {
    let n = t.len() / 2;
    let mut conjugate = lambda;
    for k in 0..n {
        let upper = t[n + k];
        t[k] += conjugate * upper;
        conjugate = conjugate.square();
    }
    t.truncate(n);
}
