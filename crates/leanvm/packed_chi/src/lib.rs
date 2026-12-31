// Part of this repository. The embedding and its decode map are leanVM's (`leanvm_verifier::keccak`), MIT OR
// Apache-2.0; see AGENTS.md.
//! The packed χ argument proves that each call of a list is Keccak-f[1600]. See `docs/middle.md` §5.2 and §10.
//!
//! Sixteen calls are a pack. The embedding `ε` of leanVM's Keccak puts one bit of each call of a pack in one word of
//! `K`, and the decode map `Dec` takes the product of two embeddings to the embedding of the AND of their bits. So a
//! round is linear in its state after θ, ρ and π, except for one product per bit in χ.
//!
//! The committed words are five columns `B(x)`, each round's state after θ, ρ and π, and the raw lanes, the input
//! and the output of each call. Word `p + P (z + 64 plane(j, y))` of `B(x)` holds bit `z` of lane `(x, y)` in round `j`
//! of pack `p`. The equation of round `j ≤ 24` at lane `l`, bit `z` and pack `p` gets the weight
//! `u^p v^(l + 25 z + 1600 j)`. Six Frobenius folds and one sumcheck on the rows reduce the weighted sum to one claim.
//!
//! The argument gives the host protocol terms of its rounds. The prover writes the words ([`prover::witness`]), sends
//! the fold messages ([`prover::fold`]) and adds the row messages of [`prover::cubic::Cubic`] to the host's. The
//! verifier gets the target from [`round_constants`] and the weights at the row point from [`factors`] and
//! [`terminal`], and [`cover`] adds the weights of the products. What remains are claims on `B(0) … B(4)` and the raw
//! lanes at the row point.

#![forbid(unsafe_code)]

use leanvm_statement::field::{E, GEN, K};
use leanvm_statement::multilinear::{dot, eq_kernel, extend};
use leanvm_statement::scalar::{Scalar, powers};
use leanvm_verifier::keccak::{RMFE_EMBED, RMFE_PROJECT};
use primitives::hash::{PI, RC, RHO};
use std::array::from_fn;
use std::sync::OnceLock;

pub mod prover;

pub use leanvm_verifier::keccak::PACK;
/// Rounds of Keccak-f[1600].
pub const ROUNDS: usize = 24;
pub use leanvm_verifier::STATE_LANES as LANES;
/// Rows per pack in a column of `B`, covering 64 bits of 128 planes.
pub const PACK_ROWS: usize = 64 * 128;
/// Occupied rows per pack in a column of `B`, covering 64 bits of 120 planes across 24 rounds.
pub const USED_ROWS: usize = 64 * 120;

/// Each packed fold covers a power of two of the remaining terms.
pub const FOLDS: [usize; 6] = [32, 16, 8, 4, 2, 1];

/// The plane of round `j` and lane row `y` is `j mod 8 + 8 (y + 5 ⌊j / 8⌋)`.
pub fn plane(j: usize, y: usize) -> usize {
    j % 8 + 8 * (y + 5 * (j / 8))
}

/// The argument groups the calls into `2^log` packs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Packs {
    pub log: usize,
}

impl Packs {
    /// The smallest power of two that holds all calls in packs of 16, with at least 16 packs for the prover's vector
    /// width.
    pub fn for_calls(calls: usize) -> Self {
        Self {
            log: calls.div_ceil(PACK).next_power_of_two().trailing_zeros().max(4) as usize,
        }
    }

    pub fn count(self) -> usize {
        1 << self.log
    }

    pub fn calls(self) -> usize {
        PACK << self.log
    }

    pub fn call_vars(self) -> usize {
        self.log + PACK.ilog2() as usize
    }

    pub fn lane_degree(self) -> usize {
        let h = self.call_vars();
        (h - 2) << (h - 1)
    }

    /// Variables of a column of `B`.
    pub fn row_vars(self) -> usize {
        self.log + PACK_ROWS.trailing_zeros() as usize
    }

    /// The row of `B(x)` that holds bit `z` of lane row `y` in round `j` of pack `p`.
    pub fn row(self, p: usize, j: usize, y: usize, z: usize) -> usize {
        p + ((z + 64 * plane(j, y)) << self.log)
    }
}

/// The embedding `ε` places one bit from each call of a pack in a word of `K`.
pub fn embed(bits: u16) -> u64 {
    (0..PACK)
        .filter(|&i| bits >> i & 1 == 1)
        .fold(0, |word, i| word ^ RMFE_EMBED[i] as u64)
}

/// The `GF(2)`-linear map `Dec` on `K` takes the product of two embeddings to the embedding of their bitwise AND.
pub fn decode(q: u64) -> u64 {
    embed((0..PACK).fold(0, |bits, i| {
        bits | (((q & RMFE_PROJECT[i]).count_ones() & 1) as u16) << i
    }))
}

/// `a^(2^n)`, `φ^n(a)`.
pub fn phi<S: Scalar>(a: S, n: usize) -> S {
    (0..n).fold(a, |a, _| a.square())
}

/// The inverse of `φ^n` on `E` is `ψ^n = φ^(192 - n)`.
pub fn psi<S: Scalar>(a: S, n: usize) -> S {
    if n == 0 { a } else { phi(a, 192 - n) }
}

/// The trace-dual basis `μ` of `(1, g, …, g^63)` gives bit `z` of `q` as `Tr(μ_z q)`. The decode coefficients
/// `m_k = Σ_z μ_z φ^k(Dec(g^z))` give `Dec(q) = Σ_k ψ^k(m_k q)` on `K`.
pub struct Dual {
    pub mu: [K; 64],
    pub decode: [K; 64],
}

pub fn dual() -> &'static Dual {
    static DUAL: OnceLock<Dual> = OnceLock::new();
    DUAL.get_or_init(|| {
        // The coefficients of `(f(T) + f(g)) / (T + g)` over `f'(g) = g^2 + 1`, `f` the modulus of `K`.
        let mut mu = [K(0); 64];
        mu[63] = K(5).inv();
        for i in (1..64).rev() {
            mu[i - 1] = K(2) * mu[i] + if 0x1b_u64 >> i & 1 == 1 { mu[63] } else { K(0) };
        }
        let trace = |a: K| (0..64).fold((K(0), a), |(sum, a), _| (sum + a, a.square())).0;
        for i in 0..64 {
            for z in 0..64 {
                assert_eq!(trace(mu[i] * K(1 << z)), K((i == z) as u64));
            }
        }
        let conjugate = |a: K, k: usize| (0..k).fold(a, |a, _| a.square());
        let decode = from_fn(|k| (0..64).fold(K(0), |m, z| m + mu[z] * conjugate(K(decode(1 << z)), k)));
        Dual { mu, decode }
    })
}

/// The round constants contribute `C_ι = ε(1^16) Σ_p Σ_(j < 24) Σ_(z ∈ RC_j) H_j[0, 0, z, p]`.
pub fn round_constants<S: Scalar>(packs: Packs, u: S, v: S) -> S {
    let lane = powers(v, 5);
    let bit = powers(v.pow(25), 65);
    let round = powers(bit[64], 25);
    let column = S::sum(powers(lane[4] * v, 5));
    let (here, next) = (S::one() + lane[1] * column, lane[4] * column);
    let mut sum = S::zero();
    for j in 0..ROUNDS {
        let weight = |z: usize| {
            if j == ROUNDS - 1 {
                bit[z]
            } else {
                here * bit[z] + next * bit[(z + 1) % 64]
            }
        };
        sum += round[j + 1] * S::sum((0..64).filter(|&z| RC[j] >> z & 1 == 1).map(weight));
    }
    let packs_sum = (0..packs.log)
        .fold((S::one(), u), |(sum, u), _| (sum * (S::one() + u), u.square()))
        .0;
    sum * packs_sum * S::constant(E::from(K(embed(u16::MAX))))
}

/// The fold factors start at `f_0 = 1`. Each challenge `λ_n` for `n = 32, 16, …, 1` gives `f_(k + n) = f_k φ^k(λ_n)`
/// for `k < n`.
pub fn factors<S: Scalar>(lambdas: &[S]) -> Vec<S> {
    let mut factors = vec![S::one()];
    for &lambda in lambdas.iter().rev() {
        let mut conjugate = lambda;
        for k in 0..factors.len() {
            factors.push(factors[k] * conjugate);
            conjugate = conjugate.square();
        }
    }
    factors
}

/// `Σ_p eq(r, p) x^p = Π_i (1 + r_i (1 + x^(2^i)))`.
fn moment<S: Scalar>(r: &[S], x: S) -> S {
    r.iter()
        .fold((S::one(), x), |(product, x), &r| {
            (product * (S::one() + r * (x + S::one())), x.square())
        })
        .0
}

/// `Θ(t) = Σ_z μ_z t^z` and `Θ'(t) = Σ_z μ_z t^((z + 1) mod 64)`, in closed form.
fn raw_moments<S: Scalar>(t: S) -> (S, S) {
    let (mu, g) = (S::constant(E::from(dual().mu[63])), S::constant(GEN));
    let d = t + g;
    let d3 = d * d.square();
    let d63 = (0..4).fold(d3, |p, _| p.square() * d);
    let t2 = t.square();
    let moment = mu * (d63 + d3 + t2 + t * g + S::constant(E::from(K(5))));
    (moment, moment * g + mu * (t + t * t2 + t2.square()))
}

/// The weights at the row point `r`, the multilinear extensions of the dense weights after the folds.
pub struct Terminal<S> {
    /// `L̃_x(r)`, the weight of `B(x)`.
    pub linear: [S; 5],
    /// `H̃'_x(r)`, the weight of the product of `B(x + 1)` and `B(x + 2)`.
    pub product: [S; 5],
    /// `W̃(r)`, the weight of the raw lanes.
    pub raw: S,
}

/// The row weights at `r` use the fold factors `f`. At each conjugate the weights factor into moments of `u`, of the
/// lanes, bits and rounds of `v`, and of `μ`.
pub fn terminal<S: Scalar>(packs: Packs, u: S, v: S, factors: &[S], r: &[S]) -> Terminal<S> {
    let (pack, rest) = r.split_at(packs.log);
    let (bit, rest) = rest.split_at(6);
    let (low_round, group) = rest.split_at(3);
    let (eq_bit, eq_low, eq_group) = (eq_kernel(bit), eq_kernel(low_round), eq_kernel(group));
    let (call, rest) = r.split_at(4);
    let (raw_pack, rest) = rest.split_at(packs.log);
    let (lane, empty) = rest.split_at(6);
    let eq_call = eq_kernel(call);
    let mut eq_lane = eq_kernel(lane);
    let outside = extend(S::one(), empty);
    eq_lane.iter_mut().for_each(|x| *x *= outside);

    let mut out = Terminal {
        linear: [S::zero(); 5],
        product: [S::zero(); 5],
        raw: S::zero(),
    };
    let mut embedding = RMFE_EMBED.map(|e| K(e as u64));
    let (mut u, mut v) = (u, v);
    for (k, &factor) in factors.iter().enumerate() {
        let lanes = powers(v, LANES + 1);
        let row: [S; 5] = from_fn(|y| lanes[5 * y]);
        let column_sum = S::sum(row);
        let lane_x = |x: usize| lanes[x % 5];
        let bit_step = lanes[LANES];
        let round_step = phi(bit_step, 6);
        // Σ over the rounds of `eq · J^j` on lane row `y`, all 24, and `Σ eq · J^(j + 1)` over the first 23.
        let round_powers = powers(round_step, 9);
        let groups = powers(round_powers[8], 4);
        let low = dot(&round_powers[..8], &eq_low);
        let all: [S; 5] = from_fn(|y| low * S::sum((0..3).map(|i| eq_group[5 * i + y] * groups[i])));
        let first: [S; 5] = from_fn(|y| round_step * all[y] + eq_low[7] * eq_group[10 + y] * groups[3]);
        let first_sum = S::sum(first);
        let direct = round_step * dot(&row, &all);
        let packs_moment = moment(pack, u);
        let bits = moment(bit, bit_step);
        let bits_shifted = bit_step * bits + eq_bit[63] * (S::one() + round_step);
        let column = |x: usize| lane_x(x) * column_sum;
        let product: [S; 5] = from_fn(|x| {
            packs_moment
                * (bits * (lane_x(x) * direct + column(x + 1) * first_sum) + bits_shifted * column(x + 4) * first_sum)
        });
        let weight = factor * S::constant(E::from(dual().decode[k]));
        for x in 0..5 {
            out.product[x] += weight * product[x];
        }
        if k == 0 {
            out.linear = from_fn(|x| product[x] + product[(x + 3) % 5]);
            // `Rot_c = Σ_z eq(r, (z + c) mod 64) Z^z`, down from `Rot_64 = Rot_0` with no division.
            let mut rotated = [S::zero(); 64];
            rotated[0] = bits;
            for c in (1..64).rev() {
                rotated[c] = bit_step * rotated[(c + 1) % 64] + eq_bit[c] * (S::one() + round_step);
            }
            for l in 0..LANES {
                out.linear[PI[l] % 5] += packs_moment * lanes[l] * all[PI[l] / 5] * rotated[RHO[l] as usize];
            }
        }
        let (moment_z, moment_shifted) = raw_moments(bit_step);
        let calls = S::sum((0..PACK).map(|i| eq_call[i] * S::constant(E::from(embedding[i]))));
        let (mut input, mut input_shifted, mut output) = (S::zero(), S::zero(), S::zero());
        for x in 0..5 {
            let row_sum = S::sum((0..5).map(|y| eq_lane[x + 5 * y]));
            input += S::sum((0..5).map(|y| eq_lane[x + 5 * y] * lanes[x + 5 * y])) + row_sum * column(x + 1);
            input_shifted += row_sum * column(x + 4);
            output += S::sum((0..5).map(|y| eq_lane[LANES + x + 5 * y] * lanes[x + 5 * y]));
        }
        out.raw += factor
            * moment(raw_pack, u)
            * calls
            * (moment_z * (input + groups[3] * output) + moment_shifted * input_shifted);
        embedding = embedding.map(K::square);
        (u, v) = (u.square(), v.square());
    }
    out
}

/// The sent values `B̂_0, B̂_2, B̂_4` cover the five products. Each other factor weighs its slot. Powers of `ξ`
/// combine the checks of the sent values. The function adds the resulting weights to `slots` and returns the check's
/// contribution to the target.
pub fn cover<S: Scalar>(slots: &mut [S], product: &[S; 5], even: &[S; 3], xi: S) -> S {
    for x in 0..5 {
        let (a, b) = ((x + 1) % 5, (x + 2) % 5);
        let (known, other) = if a % 2 == 0 { (a, b) } else { (b, a) };
        slots[other] += product[x] * even[known / 2];
    }
    let xis = powers(xi, 4);
    for i in 0..3 {
        slots[2 * i] += xis[i + 1];
    }
    dot(&xis[1..], even)
}
