// Part of this repository. The embedding and its decode map are leanVM's (`leanvm_verifier::keccak`), MIT OR
// Apache-2.0; see AGENTS.md.
//! The packed χ argument proves that each call of a list is Keccak-f[1600]. See `docs/pi1.md` §5.2 and §10.
//!
//! Sixteen calls are a pack. The embedding `ε` of leanVM's Keccak puts one bit of each call of a pack in one word of
//! `K`, and the decode map `Dec` takes the product of two embeddings to the embedding of the AND of their bits. So a
//! round is linear in its state after θ, ρ and π, except for one product per bit in χ.
//!
//! The committed words are five columns `B(x)` of each table ([`Table`]), each round's state after θ, ρ and π, and the
//! raw lanes, the input and the output of each call. In one page, word `p + P (z + 64 plane(j, y))` of `B(x)` holds bit
//! `z` of lane `(x, y)` in round `j` of pack `p`. The equation of round `j ≤ 24` at lane `l`, bit `z` and pack `p` gets the weight
//! `u^p v^(l + 25 z + 1600 j)`. Six Frobenius folds and one sumcheck on the rows reduce the weighted sum to one claim.
//!
//! The argument gives the host protocol terms of its rounds. The prover writes the words ([`prover::witness`]), sends
//! the fold messages ([`prover::fold`]) and adds the row messages of [`prover::cubic::Cubic`] to the host's. The
//! verifier gets the target from [`round_constants`] and the weights at the row point of a table from [`factors`] and
//! [`terminal`], and [`cover`] adds the weights of the products. [`raw_terminal`] gives the weight of the raw lanes.
//! What remains are claims on `B(0) … B(4)` of each table and the raw lanes at the row point.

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
pub use leanvm_verifier::keccak::STATE_LANES as LANES;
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

/// The argument groups the calls into `2^log` packs of 16, which the raw lanes hold. The tables of `B` hold the first
/// [`Packs::table_calls`] calls, and the raw rows past them are zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Packs {
    pub log: usize,
    /// A main table holds half the packs in four pages, and an overflow table one more page.
    pub overflow: bool,
    /// The overflow table holds [`Table::nested_packs`] more packs in its last group.
    pub nested: bool,
}

impl Packs {
    /// The main table is the largest power of two of packs at or below the calls in packs of 16, with at least 16 packs
    /// for the prover's vector width. The rest goes to a second table of a quarter of its packs, then to that table's
    /// nested packs, else the main table is twice as large. The second table is one page of the main table because the
    /// terminal is written for that shape.
    pub fn for_calls(calls: usize) -> Self {
        let packs = calls.div_ceil(PACK);
        let main_log = packs.max(16).ilog2() as usize;
        let main = 1 << main_log;
        let rest = packs.saturating_sub(main);
        let layout = |log, overflow, nested| Self { log, overflow, nested };
        if rest == 0 {
            layout(main_log, false, false)
        } else if main_log >= 6 && rest <= main / 4 + main / 64 {
            layout(main_log + 1, true, rest > main / 4)
        } else {
            layout(main_log + 1, false, false)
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

    /// Variables of a column of the main table, the row variables of the joint sumcheck.
    pub fn row_vars(self) -> usize {
        self.tables()[0].row_vars()
    }

    /// The main table, then the overflow table. Their columns follow one another from word 0. The nested packs of the
    /// overflow table follow its packs.
    pub fn tables(self) -> Vec<Table> {
        if !self.overflow {
            return vec![Table {
                first: 0,
                log: self.log,
                page_log: self.log,
                start: 0,
                nested: None,
            }];
        }
        assert!(self.log >= 7, "an overflow page of at least 16 packs");
        let main = Table {
            first: 0,
            log: self.log - 1,
            page_log: self.log - 3,
            start: 0,
            nested: None,
        };
        let overflow = Table {
            first: main.count(),
            log: main.page_log,
            page_log: main.page_log,
            start: 5 << main.row_vars(),
            nested: self.nested.then_some(main.count() + (1 << main.page_log)),
        };
        vec![main, overflow]
    }

    /// The calls that the tables hold.
    pub fn table_calls(self) -> usize {
        PACK * self
            .tables()
            .iter()
            .map(|t| t.count() + t.nested_packs())
            .sum::<usize>()
    }

    /// Words of the columns of all tables. The raw lanes follow them.
    pub fn b_words(self) -> usize {
        self.tables().iter().map(|t| 5 << t.row_vars()).sum()
    }
}

/// A table of `B` holds `2^log` packs from pack `first`, in pages of `2^page_log` packs. Its column `x` starts at word
/// `start + x 2^row_vars`, and in it page `g` holds word `p + 2^page_log (z + 64 plane)` of its pack `p` from
/// `g 2^(page_log + 13)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Table {
    pub first: usize,
    pub log: usize,
    pub page_log: usize,
    pub start: usize,
    /// The last group, the planes from 120, holds [`Table::nested_packs`] packs from this pack.
    pub nested: Option<usize>,
}

impl Table {
    pub fn count(self) -> usize {
        1 << self.log
    }

    pub fn row_vars(self) -> usize {
        self.log + PACK_ROWS.trailing_zeros() as usize
    }

    /// The first word of column `x`.
    pub fn column(self, x: usize) -> usize {
        self.start + (x << self.row_vars())
    }

    /// The word in a column of the table's pack `p` on pack row `q`.
    pub fn word(self, p: usize, q: usize) -> usize {
        let page = self.page_log;
        (p & ((1 << page) - 1)) | q << page | (p >> page) << (page + PACK_ROWS.trailing_zeros() as usize)
    }

    /// The word of `B(x)` that holds bit `z` of lane row `y` in round `j` of the table's pack `p`.
    pub fn row(self, p: usize, j: usize, y: usize, z: usize) -> usize {
        self.word(p, z + 64 * plane(j, y))
    }

    /// One nested pack for each 16 packs of a table of one page.
    pub fn nested_packs(self) -> usize {
        self.nested.map_or(0, |_| {
            assert_eq!(self.log, self.page_log, "nested packs in a table of one page");
            self.count() / 16
        })
    }

    /// The word in a column of nested pack `e` on pack row `q = z + 64 plane(j, y)`. Its group `g = y + 5 ⌊j / 8⌋` goes
    /// to the last group of the table's pack `e + g 2^log / 16`, and `z` and `j mod 8` stay.
    pub fn nested_word(self, e: usize, q: usize) -> usize {
        self.word(e + q / 512 * self.nested_packs(), USED_ROWS + q % 512)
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

/// The round constants contribute `C_ι = ε(1^16) Σ_p Σ_(j < 24) Σ_(z ∈ RC_j) H_j[0, 0, z, p]`, over the packs of the
/// tables.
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
    let run = |first: usize, log: usize| {
        let sum = (0..log)
            .fold((S::one(), u), |(sum, u), _| (sum * (S::one() + u), u.square()))
            .0;
        u.pow(first as u64) * sum
    };
    let packs_sum = S::sum(packs.tables().into_iter().map(|t| {
        let nested = t.nested_packs();
        let packs = run(t.first, t.log);
        if nested == 0 {
            packs
        } else {
            packs + run(t.nested.expect("nested packs"), nested.ilog2() as usize)
        }
    }));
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

/// The weights of a table at its row point `r`, the multilinear extensions of the dense weights after the folds.
pub struct Terminal<S> {
    /// `L̃_x(r)`, the weight of `B(x)`.
    pub linear: [S; 5],
    /// `H̃'_x(r)`, the weight of the product of `B(x + 1)` and `B(x + 2)`.
    pub product: [S; 5],
}

/// The powers of a conjugate of `v` that the lanes, the bits and the rounds take.
struct Steps<S> {
    lanes: Vec<S>,
    column_sum: S,
    /// `J^i`, `i < 9`, with `J` the step of a round.
    round_powers: Vec<S>,
    /// `J^(8 i)`, `i < 4`.
    groups: Vec<S>,
}

impl<S: Scalar> Steps<S> {
    fn new(v: S) -> Self {
        let lanes = powers(v, LANES + 1);
        let column_sum = S::sum((0..5).map(|y| lanes[5 * y]));
        let round_powers = powers(phi(lanes[LANES], 6), 9);
        let groups = powers(round_powers[8], 4);
        Self {
            lanes,
            column_sum,
            round_powers,
            groups,
        }
    }

    fn bit(&self) -> S {
        self.lanes[LANES]
    }

    fn column(&self, x: usize) -> S {
        self.lanes[x % 5] * self.column_sum
    }
}

/// The weights of `table` at its row point `r` use the fold factors `f`. At each conjugate the weights factor into
/// the pack moment of `u` and moments of the lanes, bits and rounds of `v`. The weights of the nested packs are those of
/// a table of one page at the point of their pack, bit, low round and group coordinates, times `eq(group, 15)`.
pub fn terminal<S: Scalar>(table: Table, u: S, v: S, factors: &[S], r: &[S]) -> Terminal<S> {
    assert_eq!(r.len(), table.row_vars(), "a point on the rows of the table");
    if let Some(first) = table.nested {
        let nested = Table {
            first,
            log: table.log - 4,
            page_log: table.log - 4,
            start: table.start,
            nested: None,
        };
        let (pack, rows) = r.split_at(table.log);
        let (nested_pack, group) = pack.split_at(nested.log);
        let point = [nested_pack, &rows[..9], group].concat();
        let (own, nested) = (
            terminal(Table { nested: None, ..table }, u, v, factors, r),
            terminal(nested, u, v, factors, &point),
        );
        let at = rows[10..13].iter().fold(rows[9], |at, &r| at * r);
        return Terminal {
            linear: from_fn(|x| own.linear[x] + at * nested.linear[x]),
            product: from_fn(|x| own.product[x] + at * nested.product[x]),
        };
    }
    let (low_pack, rest) = r.split_at(table.page_log);
    let (bit, rest) = rest.split_at(6);
    let (low_round, rest) = rest.split_at(3);
    let (group, chunk) = rest.split_at(4);
    let pack = [low_pack, chunk].concat();
    let (eq_bit, eq_low, eq_group) = (eq_kernel(bit), eq_kernel(low_round), eq_kernel(group));

    let mut out = Terminal {
        linear: [S::zero(); 5],
        product: [S::zero(); 5],
    };
    let (mut u, mut v) = (u, v);
    for (k, &factor) in factors.iter().enumerate() {
        let steps = Steps::new(v);
        let (lanes, bit_step, round_step) = (&steps.lanes, steps.bit(), steps.round_powers[1]);
        let row: [S; 5] = from_fn(|y| lanes[5 * y]);
        // Σ over the rounds of `eq · J^j` on lane row `y`, all 24, and `Σ eq · J^(j + 1)` over the first 23.
        let (round_powers, groups) = (&steps.round_powers, &steps.groups);
        let low = dot(&round_powers[..8], &eq_low);
        let all: [S; 5] = from_fn(|y| low * S::sum((0..3).map(|i| eq_group[5 * i + y] * groups[i])));
        let first: [S; 5] = from_fn(|y| round_step * all[y] + eq_low[7] * eq_group[10 + y] * groups[3]);
        let first_sum = S::sum(first);
        let direct = round_step * dot(&row, &all);
        let packs_moment = u.pow(table.first as u64) * moment(&pack, u);
        let bits = moment(bit, bit_step);
        let bits_shifted = bit_step * bits + eq_bit[63] * (S::one() + round_step);
        let product: [S; 5] = from_fn(|x| {
            bits * (lanes[x % 5] * direct + steps.column(x + 1) * first_sum)
                + bits_shifted * steps.column(x + 4) * first_sum
        });
        let weight = factor * S::constant(E::from(dual().decode[k])) * packs_moment;
        for x in 0..5 {
            out.product[x] += weight * product[x];
        }
        if k == 0 {
            let mut linear: [S; 5] = from_fn(|x| product[x] + product[(x + 3) % 5]);
            // `Rot_c = Σ_z eq(r, (z + c) mod 64) Z^z`, down from `Rot_64 = Rot_0` with no division.
            let mut rotated = [S::zero(); 64];
            rotated[0] = bits;
            for c in (1..64).rev() {
                rotated[c] = bit_step * rotated[(c + 1) % 64] + eq_bit[c] * (S::one() + round_step);
            }
            for l in 0..LANES {
                linear[PI[l] % 5] += lanes[l] * all[PI[l] / 5] * rotated[RHO[l] as usize];
            }
            out.linear = linear.map(|w| packs_moment * w);
        }
        (u, v) = (u.square(), v.square());
    }
    out
}

/// `W̃(r)`, the weight of the raw lanes at a point `r` with the fold factors `f`. The first coordinates of `r` are 4 for
/// the call in a pack, `log` for the pack and 6 for the lane. Each other coordinate `r_i` adds the factor `1 + r_i`.
pub fn raw_terminal<S: Scalar>(packs: Packs, u: S, v: S, factors: &[S], r: &[S]) -> S {
    let (call, rest) = r.split_at(4);
    let (raw_pack, rest) = rest.split_at(packs.log);
    let (lane, empty) = rest.split_at(6);
    let eq_call = eq_kernel(call);
    let mut eq_lane = eq_kernel(lane);
    let outside = extend(S::one(), empty);
    eq_lane.iter_mut().for_each(|x| *x *= outside);
    // `eq` of the lane coordinates from `m` on at the aligned run of `2^m` lanes from `a`.
    let high = |a: usize, m: usize| {
        (m..6).fold(outside, |e, i| {
            e * if a >> i & 1 == 1 { lane[i] } else { S::one() + lane[i] }
        })
    };

    let mut raw = S::zero();
    let mut embedding = RMFE_EMBED.map(|e| K(e as u64));
    let (mut u, mut v) = (u, v);
    for &factor in factors {
        let steps = Steps::new(v);
        let lanes = &steps.lanes;
        let (moment_z, moment_shifted) = raw_moments(steps.bit());
        let calls = S::sum((0..PACK).map(|i| eq_call[i] * S::constant(E::from(embedding[i]))));
        // `Σ_l eq(r, l) v^(l - base)` over aligned runs `[a, a + 2^m)`, each a moment of `v`.
        let runs = |runs: &[(usize, usize)], base: usize| {
            S::sum(
                runs.iter()
                    .map(|&(a, m)| high(a, m) * lanes[a - base] * moment(&lane[..m], v)),
            )
        };
        let (mut input, mut input_shifted) = (runs(&[(0, 4), (16, 3), (24, 0)], 0), S::zero());
        let output = runs(&[(25, 0), (26, 1), (28, 2), (32, 4), (48, 1)], LANES);
        for x in 0..5 {
            let row_sum = S::sum((0..5).map(|y| eq_lane[x + 5 * y]));
            input += row_sum * steps.column(x + 1);
            input_shifted += row_sum * steps.column(x + 4);
        }
        raw += factor
            * moment(raw_pack, u)
            * calls
            * (moment_z * (input + steps.groups[3] * output) + moment_shifted * input_shifted);
        embedding = embedding.map(K::square);
        (u, v) = (u.square(), v.square());
    }
    raw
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
