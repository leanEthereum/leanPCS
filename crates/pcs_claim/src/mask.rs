// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The masked layout of `docs/membership.md`: a table whose plain WHIR opening reveals nothing about its data
//! beyond the claim's value.
//!
//! A table of `n` variables (`d = n - 6` in-lane bits, six lane bits) holds data of `n - 2` variables at two fixed
//! coordinates: bit `d - 1` (`h`, the top in-lane bit) is `1` and bit `d` (`a`, lane bit `0`, the first variable WHIR
//! folds) is `0`. Every other word is uniform. A claim `D(p) = v` on the data is the claim `f(P) = v` at
//! [`embed_point`](crate::mask::embed_point)`(p)`.
//!
//! The tests check the document's construction (Lemma 3) on real WHIR encodings: the rows a plain opening shows and
//! its first six round polynomials are section 1's, and for a data difference `δ` with `δ(p) = 0` the construction
//! gives a mask difference `ρ` with `V(embed(δ) + ρ) = 0`. The PCS is leanPCS ([`crate::lean_pcs`]): the openings,
//! and the first-level query counts `|Q|` the constructions stay inside (`345`, so `r = 9`). Section 4
//! of the tests (adopted from the adversarial review of the switch to leanPCS) checks the constructions at v5z's
//! smallest sizes, the whole opening (every message, root, grind and row equal at the same coins, only level 0's
//! sibling digests differing), that an unopened row's first sponge block is free given the view, and, ignored, the
//! constructions at a real v5z proof's coins (`quotient`'s `v5z_level0_coins` writes them).

use primitives::field::{F64, F192};

/// The in-lane bits of a table of `n` variables.
fn in_lane(n: usize) -> usize {
    n - crate::LANE_FOLD
}

/// The table index of data word `j`, in a table of `n` variables: its low `d - 1` bits in the lane's `h = 1` half,
/// its high five bits as the lane's bits `1 .. 5`, lane bit `0` (`a`) clear.
pub fn data_index(n: usize, j: usize) -> usize {
    let d = in_lane(n);
    let half = 1usize << (d - 1);
    (j & (half - 1)) | half | ((j >> (d - 1)) << (d + 1))
}

/// The masked table of `data` (`2^(n-2)` words, `n - 2 >= 8`): the data at [`data_index`], every other word drawn
/// from `random` (uniform and fresh for statistical zero knowledge).
pub fn embed(data: &[F64], mut random: impl FnMut() -> F64) -> Vec<F64> {
    let n = data.len().trailing_zeros() as usize + 2;
    assert!(
        data.len().is_power_of_two() && n >= crate::LANE_FOLD + 2,
        "data of at least 2^(LANE_FOLD) words"
    );
    let mut table: Vec<F64> = (0..1usize << n).map(|_| random()).collect();
    for (j, &word) in data.iter().enumerate() {
        table[data_index(n, j)] = word;
    }
    table
}

/// The point of the masked table at which it takes the data's value at `p` (`n - 2` coordinates): `1` inserted at
/// coordinate `d - 1` (`h`) and `0` at coordinate `d` (`a`).
pub fn embed_point(p: &[F192]) -> Vec<F192> {
    let n = p.len() + 2;
    let d = in_lane(n);
    [&p[..d - 1], &[F192::ONE, F192::ZERO], &p[d - 1..]].concat()
}

/// The pruned layouts' partner lanes (`docs/membership.md`). A lane is `a + 2 g`: `a` its bit 0 (the first variable
/// WHIR folds, the claim's coordinate `0`), `g` its group (lane bits `1 .. 5`). The partner lanes (`a = 1`) masked are
/// those of the groups [`PARTNER_DENSE`] (masks at every in-lane position) and [`PARTNER_SHORT`] (masks at the first
/// [`short_run`] positions, and at `h = 1` of `W` the first [`H_RUN`]); every other partner lane is zero, and so
/// encoded and hashed as zero. `PARTNER_DENSE` holds a `K`-basis of the fold's weights (groups `0 .. 3`: the group's
/// bits 0, 1 free); `PARTNER_DENSE ∪ PARTNER_SHORT` is the 3-cube on the group's bits 0, 1, 4 and the groups 4 and 8,
/// on which the separating products of `docs/membership.md` live.
pub const PARTNER_DENSE: [usize; 4] = [0, 1, 2, 3];
/// See [`PARTNER_DENSE`].
pub const PARTNER_SHORT: [usize; 6] = [4, 8, 16, 17, 18, 19];
/// The in-lane positions of `W`'s short partner lanes' `h = 1` masks (the claim's moves, stage 1 of Lemma 3: three
/// positions `< 64` whose weights at the claim's in-lane point span `E`).
pub const H_RUN: usize = 64;

/// Whether the pruned layouts mask the partner lane (`a = 1`) of group `g` ([`PARTNER_DENSE`]).
pub fn partner_masked(g: usize) -> bool {
    PARTNER_DENSE.contains(&g) || PARTNER_SHORT.contains(&g)
}

/// The short masks' run for a table of `n` variables opened once by leanPCS: `2^(r+3)` in-lane positions,
/// `2^r > |Q|` with `|Q|` the first level's queries (`docs/membership.md`: room to interpolate the opened rows and one
/// more, an unopened row's; the constructions use `2^r` of the `2^(r+3)`, the rest a margin): `2^12` at `n = 18 .. 32`
/// (`|Q| = 345`).
pub fn short_run(n: usize) -> usize {
    let r = (crate::lean_pcs::first_level_queries(n) + 1)
        .next_power_of_two()
        .trailing_zeros() as usize;
    1 << (r + 3)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lean_pcs::{commit, first_level_queries, open, seed, verify_claim};
    use crate::test_whir::{encoded_rows, eq_bits, eq_table as build_eq_table_ext};
    use crate::{LANE_FOLD, LOG_INV_RATE, evaluate};
    use leanvm_verifier as verifier;
    use rand::{Rng as _, RngCore as _, SeedableRng as _, rngs::StdRng};

    // ---------------------------------------------------------------------------------------------------------
    // Small fields and linear algebra.

    trait Field:
        Copy
        + PartialEq
        + std::ops::Add<Output = Self>
        + std::ops::Mul<Output = Self>
        + std::ops::AddAssign
        + std::ops::MulAssign
    {
        const ZERO: Self;
        const ONE: Self;
        fn inv(self) -> Self;
    }
    impl Field for F64 {
        const ZERO: Self = F64::ZERO;
        const ONE: Self = F64::ONE;
        fn inv(self) -> Self {
            F64::inv(self)
        }
    }
    impl Field for F192 {
        const ZERO: Self = F192::ZERO;
        const ONE: Self = F192::ONE;
        fn inv(self) -> Self {
            F192::inv(self)
        }
    }

    /// Solve `m x = b` (square), or `None` if `m` is singular.
    fn solve<T: Field>(mut m: Vec<Vec<T>>, mut b: Vec<T>) -> Option<Vec<T>> {
        let n = b.len();
        for col in 0..n {
            let pivot = (col..n).find(|&r| m[r][col] != T::ZERO)?;
            m.swap(col, pivot);
            b.swap(col, pivot);
            let inv = m[col][col].inv();
            for x in m[col].iter_mut() {
                *x *= inv;
            }
            b[col] *= inv;
            for r in 0..n {
                let f = m[r][col];
                if r != col && f != T::ZERO {
                    for c in 0..n {
                        let v = m[col][c];
                        m[r][c] += f * v;
                    }
                    let bc = b[col];
                    b[r] += f * bc;
                }
            }
        }
        Some(b)
    }

    /// Some `x` with `m x = b` (`m`: rows of `cols` entries), the free unknowns zero, or `None` if there is none.
    fn solve_any<T: Field>(mut m: Vec<Vec<T>>, mut b: Vec<T>, cols: usize) -> Option<Vec<T>> {
        let mut pivots = Vec::new();
        let mut row = 0;
        for col in 0..cols {
            let Some(p) = (row..m.len()).find(|&r| m[r][col] != T::ZERO) else {
                continue;
            };
            m.swap(row, p);
            b.swap(row, p);
            let inv = m[row][col].inv();
            for x in m[row].iter_mut() {
                *x *= inv;
            }
            b[row] *= inv;
            for r in 0..m.len() {
                let f = m[r][col];
                if r != row && f != T::ZERO {
                    for c in 0..cols {
                        let v = m[row][c];
                        m[r][c] += f * v;
                    }
                    let br = b[row];
                    b[r] += f * br;
                }
            }
            pivots.push(col);
            row += 1;
        }
        if b[row..].iter().any(|&v| v != T::ZERO) {
            return None;
        }
        let mut x = vec![T::ZERO; cols];
        for (r, &p) in pivots.iter().enumerate() {
            x[p] = b[r];
        }
        Some(x)
    }

    /// A basis of `{u : m u = 0}` over `K` (`m`: rows of equal length).
    fn kernel(mut m: Vec<Vec<F64>>, cols: usize) -> Vec<Vec<F64>> {
        let mut pivots = Vec::new();
        let mut row = 0;
        for col in 0..cols {
            let Some(p) = (row..m.len()).find(|&r| m[r][col] != F64::ZERO) else {
                continue;
            };
            m.swap(row, p);
            let inv = m[row][col].inv();
            for x in m[row].iter_mut() {
                *x *= inv;
            }
            for r in 0..m.len() {
                let f = m[r][col];
                if r != row && f != F64::ZERO {
                    for c in 0..cols {
                        let v = m[row][c];
                        m[r][c] += f * v;
                    }
                }
            }
            pivots.push(col);
            row += 1;
        }
        (0..cols)
            .filter(|c| !pivots.contains(c))
            .map(|free| {
                let mut u = vec![F64::ZERO; cols];
                u[free] = F64::ONE;
                for (r, &p) in pivots.iter().enumerate() {
                    u[p] = m[r][free];
                }
                u
            })
            .collect()
    }

    fn coords(e: F192) -> [F64; 3] {
        [F64(e.c0), F64(e.c1), F64(e.c2)]
    }

    /// The `K`-coordinates of `E`-values in the basis `b` (three values spanning `E` over `K`).
    struct KBasis {
        inv: Vec<Vec<F64>>,
    }

    impl KBasis {
        fn new(b: [F192; 3]) -> Option<Self> {
            // Columns: the coordinates of b_0, b_1, b_2. Invert by solving for the unit vectors.
            let m: Vec<Vec<F64>> = (0..3).map(|r| (0..3).map(|c| coords(b[c])[r]).collect()).collect();
            let cols: Option<Vec<Vec<F64>>> = (0..3)
                .map(|i| {
                    let mut e = vec![F64::ZERO; 3];
                    e[i] = F64::ONE;
                    solve(m.clone(), e)
                })
                .collect();
            let cols = cols?;
            let inv = (0..3).map(|r| (0..3).map(|c| cols[c][r]).collect()).collect();
            Some(Self { inv })
        }

        /// `κ` with `Σ κ_i b_i = e`.
        fn of(&self, e: F192) -> [F64; 3] {
            let c = coords(e);
            std::array::from_fn(|r| (0..3).fold(F64::ZERO, |acc, k| acc + self.inv[r][k] * c[k]))
        }
    }

    /// The first three of `values` (by index) that form a `K`-basis of `E`, greedily.
    fn k_basis(values: &[F192]) -> ([usize; 3], KBasis) {
        for i in 0..values.len() {
            for j in i + 1..values.len() {
                for k in j + 1..values.len() {
                    if let Some(basis) = KBasis::new([values[i], values[j], values[k]]) {
                        return ([i, j, k], basis);
                    }
                }
            }
        }
        panic!("the values span less than E over K");
    }

    // ---------------------------------------------------------------------------------------------------------
    // The PCS's encoding: the novel basis of `span(1, Y, Y^2, ...)`.

    /// `Ŵ_0(y), ..., Ŵ_{levels-1}(y)`: the normalized subspace polynomials of the PCS's NTT basis (`K`'s
    /// polynomial basis `1, Y, Y^2, ...`).
    struct Subspace {
        norms: Vec<F64>,
    }

    impl Subspace {
        fn new(levels: usize) -> Self {
            let mut norms: Vec<F64> = Vec::with_capacity(levels);
            for b in 0..levels {
                let mut w = F64(1u64 << b);
                for &nj in &norms {
                    w *= w + nj;
                }
                norms.push(w);
            }
            Self { norms }
        }

        fn at(&self, y: F64) -> Vec<F64> {
            let mut w = y;
            self.norms
                .iter()
                .map(|&nb| {
                    let out = w * nb.inv();
                    w *= w + nb;
                    out
                })
                .collect()
        }
    }

    /// `Σ_x coeffs[x] X_x(y)`, `X_x = Π_{b in x} Ŵ_b`, with `w = Ŵ_*(y)`.
    fn novel_eval(coeffs: &[F64], w: &[F64]) -> F64 {
        let mut v = coeffs.to_vec();
        let mut b = 0;
        while v.len() > 1 {
            v = (0..v.len() / 2).map(|x| v[2 * x] + w[b] * v[2 * x + 1]).collect();
            b += 1;
        }
        v[0]
    }

    /// `Σ_x coeffs[x] eq(point, x)`.
    fn ml_k(coeffs: &[F64], point: &[F192]) -> F192 {
        let eq = build_eq_table_ext(point);
        coeffs
            .iter()
            .zip(&eq)
            .fold(F192::ZERO, |acc, (&c, &e)| acc + e.mul_base(c))
    }

    fn ml_e(values: &[F192], point: &[F192]) -> F192 {
        let eq = build_eq_table_ext(point);
        values.iter().zip(&eq).fold(F192::ZERO, |acc, (&c, &e)| acc + c * e)
    }

    fn lane(table: &[F64], n: usize, s: usize) -> &[F64] {
        let d = in_lane(n);
        &table[s << d..(s + 1) << d]
    }

    /// `φ_c(s) = f(c^in, s)` for the 64 lanes.
    fn phi(table: &[F64], n: usize, c_in: &[F192]) -> Vec<F192> {
        (0..1 << LANE_FOLD).map(|s| ml_k(lane(table, n, s), c_in)).collect()
    }

    /// Section 1's round polynomials `S_1 .. S_6` (coefficients `c0, c1, c2`) of `Σ_c γ_c eq(c, ·) f` over the lane
    /// bits, folded in order by `alpha`.
    fn level0_rounds(table: &[F64], n: usize, point: &[F192], alpha: &[F192]) -> Vec<[F192; 3]> {
        let d = in_lane(n);
        // eq(c^lane, ·) and φ_c over the 64 lanes, as tables folded bit 0 first.
        let (mut e, mut f) = (build_eq_table_ext(&point[d..]), phi(table, n, &point[..d]));
        let fold = |t: &[F192], r: F192| -> Vec<F192> {
            (0..t.len() / 2)
                .map(|u| t[2 * u] * (F192::ONE + r) + t[2 * u + 1] * r)
                .collect()
        };
        let gy = F192::Y;
        let mut out = Vec::new();
        for &a in alpha.iter().take(LANE_FOLD) {
            let at = |y: F192| -> F192 {
                let (e, f) = (fold(&e, y), fold(&f, y));
                e.iter().zip(&f).fold(F192::ZERO, |s, (&x, &z)| s + x * z)
            };
            let (s0, s1, sg) = (at(F192::ZERO), at(F192::ONE), at(gy));
            // S(Y) = c0 + c1 Y + c2 Y^2 through (0, s0), (1, s1), (g, sg).
            let c12 = s1 + s0;
            let c2 = (sg + s0 + c12 * gy) * (gy * gy + gy).inv();
            out.push([s0, c12 + c2, c2]);
            e = fold(&e, a);
            f = fold(&f, a);
        }
        out
    }

    /// leanVM's query sampling (`verifier::whir::sample_queries`).
    fn sample_queries(tr: &mut verifier::Transcript<'_>, block_length: u64, count: usize) -> Vec<u64> {
        let depth = block_length.trailing_zeros() as usize;
        let per_word = 192 / depth;
        let mut result = Vec::with_capacity(count);
        while result.len() < count {
            let s = tr.sample();
            let bits = [s.c0, s.c1, s.c2, 0];
            for chunk in 0..per_word.min(count - result.len()) {
                let (limb, shift) = (chunk * depth / 64, chunk * depth % 64);
                let window = (bits[limb] as u128 | (bits[limb + 1] as u128) << 64) >> shift;
                result.push(window as u64 & (block_length - 1));
            }
        }
        result
    }

    /// The tests' table: `2^20` words, room at leanPCS's `|Q| = 345` for the constructions' high parts.
    const N: usize = 20;

    fn random_k(rng: &mut StdRng) -> F64 {
        F64(rng.next_u64())
    }

    /// Which lanes a layout's masks may use (`docs/membership.md`): the groups whose `a = 0` lane is not zero
    /// (`a0`), and those whose partner lane (`a = 1`) is masked densely (`dense`) or at short runs (`short`).
    #[derive(Clone)]
    struct Support {
        dense: Vec<usize>,
        short: Vec<usize>,
        a0: Vec<usize>,
    }

    impl Support {
        /// `W`'s layout as v5z has it: every partner lane dense.
        fn full_w() -> Self {
            Self {
                dense: (0..32).collect(),
                short: vec![],
                a0: (0..32).collect(),
            }
        }
        /// `W`'s pruned layout: the partner lanes of [`PARTNER_DENSE`] and [`PARTNER_SHORT`].
        fn pruned_w() -> Self {
            Self {
                dense: PARTNER_DENSE.to_vec(),
                short: PARTNER_SHORT.to_vec(),
                a0: (0..32).collect(),
            }
        }
        /// `T`'s layout as v5z has it: dense in groups `0 .. 3`, short elsewhere, every lane masked.
        fn full_t() -> Self {
            Self {
                dense: (0..4).collect(),
                short: (4..32).collect(),
                a0: (0..32).collect(),
            }
        }
        /// `T`'s pruned layout as deployed: data (and `B_1`) at `a = 0` of the groups `0 ..= 24`, the partner lanes of
        /// [`PARTNER_DENSE`] and [`PARTNER_SHORT`], the rest zero.
        fn pruned_t() -> Self {
            Self {
                dense: PARTNER_DENSE.to_vec(),
                short: PARTNER_SHORT.to_vec(),
                a0: (0..=24).collect(),
            }
        }
        fn partners(&self) -> Vec<usize> {
            let mut g: Vec<usize> = self.dense.iter().chain(&self.short).copied().collect();
            g.sort_unstable();
            g
        }
        /// The lanes not zero, ascending.
        fn lanes(&self) -> Vec<usize> {
            let mut l: Vec<usize> = self
                .a0
                .iter()
                .map(|&g| 2 * g)
                .chain(self.partners().iter().map(|&g| 2 * g + 1))
                .collect();
            l.sort_unstable();
            l
        }
        /// The lanes of the dense groups (both values of `a`).
        fn dense_lanes(&self) -> Vec<usize> {
            let mut l: Vec<usize> = self.dense.iter().flat_map(|&g| [2 * g, 2 * g + 1]).collect();
            l.sort_unstable();
            l
        }
    }

    /// The first three of `values[i]`, `i ∈ among`, that form a `K`-basis of `E` (as [`k_basis`]).
    fn k_basis_among(values: &[F192], among: &[usize]) -> ([usize; 3], KBasis) {
        let sub: Vec<F192> = among.iter().map(|&i| values[i]).collect();
        let (b, kb) = k_basis(&sub);
        (b.map(|i| among[i]), kb)
    }

    /// The pruned supports' lane sets checked against the layouts' constants.
    #[test]
    fn the_pruned_supports_are_the_layouts() {
        assert_eq!(Support::pruned_w().lanes().len(), 32 + 10);
        assert_eq!(Support::pruned_t().lanes().len(), 25 + 10);
        assert!((0..32).all(|g| partner_masked(g) == Support::pruned_w().partners().contains(&g)));
        // T's zero lanes: the partner lanes outside the ten groups and a = 0 of the groups 25 ..
        let zero: Vec<usize> = (0..64).filter(|l| !Support::pruned_t().lanes().contains(l)).collect();
        assert_eq!(zero.len(), 29);
        // A leaf's first sponge block (lanes 0 .. 16: a leaf lists its lanes from lane 0, 17 words a block) holds the
        // same 14 masked lanes in W's layout and in T's (a = 0 of the groups 0 .. 8, the partner lanes of the groups
        // 0 .. 4), its second (lanes 17 .. 33) 10; the lanes of [`SHIFT_BASIS`] are masked, past both.
        let in_block = |sup: &Support, b: std::ops::Range<usize>| -> Vec<usize> {
            sup.lanes().into_iter().filter(|l| b.contains(l)).collect()
        };
        let first: Vec<usize> = (0..=16).filter(|l| l % 2 == 0 || [1, 3, 5, 7, 9].contains(l)).collect();
        for sup in [Support::pruned_w(), Support::pruned_t()] {
            assert_eq!(in_block(&sup, 0..SPONGE_BLOCK), first);
            assert_eq!(first.len(), 14);
            assert_eq!(in_block(&sup, SPONGE_BLOCK..2 * SPONGE_BLOCK).len(), 10);
            assert!(
                SHIFT_BASIS
                    .iter()
                    .all(|l| *l >= 2 * SPONGE_BLOCK && sup.lanes().contains(l))
            );
        }
        assert_eq!(short_run(28), 1 << 12);
        assert_eq!(short_run(26), 1 << 12);
    }

    // ---------------------------------------------------------------------------------------------------------
    // 1. Section 1 against a real opening.

    /// A plain opening of a masked table: the claim at `embed_point(p)` is the data's value at `p`, the opening
    /// verifies, and the verifier's replay shows section 1's rows (`L_s(y_π)`) and round polynomials.
    #[test]
    fn a_plain_opening_shows_section_1s_view() {
        let mut rng = StdRng::seed_from_u64(1);
        let data: Vec<F64> = (0..1 << (N - 2)).map(|_| random_k(&mut rng)).collect();
        let table = embed(&data, || random_k(&mut rng));
        let p = (0..N - 2).map(|_| rng.random()).collect::<Vec<F192>>();
        let point = embed_point(&p);
        assert_eq!(
            evaluate(&table, &point),
            evaluate(&data, &p),
            "the claim reads the data alone"
        );
        let committed = commit(table.clone(), true);
        let claim = committed.claim_at(point.clone());
        let proof = open(&committed, &claim);
        verify_claim(&claim, &proof).expect("the opening verifies");

        // Replay level 0 (leanPCS's `verify_folds`, then `verify_whir`'s first level): each round's message, its grind
        // and its challenge; level 1's root, out-of-domain sample and answer, the grind, the queries, `λ`.
        let [iv, public_input] = seed(&claim).map(|w| {
            let mut d = [0u8; 32];
            for (k, word) in w.iter().enumerate() {
                d[8 * k..8 * k + 8].copy_from_slice(&word.to_le_bytes());
            }
            verifier::Digest(d)
        });
        let mut tr = verifier::Transcript::new(&proof, iv, public_input, true);
        let target = claim.value;
        let to_v = verifier::E::from;
        let fold_bits = crate::lean_pcs::config(N).fold_grinding_bits[0];
        let mut polys = Vec::new();
        let mut alpha = Vec::new();
        let mut running = to_v(target);
        for _ in 0..LANE_FOLD {
            let poly = tr.sumcheck_round_poly(3, running, None).unwrap();
            tr.grind_check(fold_bits).unwrap();
            let a = tr.sample();
            alpha.push(F192::from(a));
            running = poly.iter().rev().fold(verifier::E::new(0, 0, 0), |acc, &c| acc * a + c);
            polys.push(poly);
        }
        let d = in_lane(N);
        tr.next_scalars(2).unwrap();
        tr.samples(d);
        tr.next_scalar().unwrap();
        tr.grind_check(17).unwrap();
        let block = 1u64 << (d + LOG_INV_RATE);
        let queries = sample_queries(&mut tr, block, first_level_queries(N));
        // Level 0's opening is read first from the back: a row of 64 words at each distinct position, ascending.
        let mut sorted = queries.clone();
        sorted.sort_unstable();
        sorted.dedup();
        let row_of = |q: u64| -> Vec<verifier::K> {
            let i = sorted.binary_search(&q).unwrap();
            let bytes = &proof[proof.len() - 512 * (i + 1)..proof.len() - 512 * i];
            bytes
                .chunks(8)
                .map(|w| verifier::K(u64::from_le_bytes(w.try_into().unwrap())))
                .collect()
        };
        let rows: Vec<Vec<verifier::K>> = queries.iter().map(|&q| row_of(q)).collect();

        // The rows: lane s at row position s (a leaf lists its lanes from lane 0).
        let sub = Subspace::new(d);
        for (&pi, row) in queries.iter().zip(&rows) {
            let w = sub.at(F64(pi));
            for s in 0..64 {
                assert_eq!(F64(row[s].0), novel_eval(lane(&table, N, s), &w), "row {pi}, lane {s}");
            }
        }
        // The round polynomials: S_1 .. S_6 of eq(P, ·).
        let ours = level0_rounds(&table, N, &point, &alpha);
        for (i, (mine, theirs)) in ours.iter().zip(&polys).enumerate() {
            let theirs: Vec<F192> = theirs.iter().map(|&x| F192::from(x)).collect();
            assert_eq!(mine.to_vec(), theirs, "round {}", i + 1);
        }
    }

    // ---------------------------------------------------------------------------------------------------------
    // 2. Lemma 3's construction.

    /// The words of a leaf's sponge block: SHAKE256's rate, 136 bytes. A leaf lists its lanes from lane 0, so its
    /// first block is lanes `0 .. 16`, its second `17 .. 33`.
    const SPONGE_BLOCK: usize = 17;

    /// Stage 2's basis lanes when a row's first blocks are prescribed ([`Shift`]): `a = 0` of the groups `20 .. 23`,
    /// masked at their short runs in `W`'s pruned layout and in `T`'s, past a leaf's first two sponge blocks. Their
    /// fold weights are `(1 + α_0) α_3 (1 + α_4) α_5` times the 2-cube on the lane bits 1, 2 (as [`PARTNER_DENSE`]'s):
    /// they span `E` unless `α_1` or `α_2 ∈ K`.
    const SHIFT_BASIS: [usize; 4] = [40, 42, 44, 46];

    /// A row the opening does not open, prescribed (`docs/membership.md`, (V5)): the constructions make the row at
    /// the last query `tau` (`64` words, by lane) on every lane outside `basis`, the view cancelled. Stage 2 takes
    /// its three basis lanes among `basis` (masked lanes, `tau` zero there): the row's words there are those
    /// `Σ_s c_s row_s = f_1(y) = 0` gives, the one relation the view puts on the row.
    #[derive(Clone)]
    struct Shift {
        tau: Vec<F64>,
        basis: Vec<usize>,
    }

    impl Shift {
        /// The lanes stage 2's basis is chosen among: `self.basis`, masked in `sup` and not prescribed.
        fn basis_in(&self, sup: &Support) -> &[usize] {
            let lanes = sup.lanes();
            assert!(
                self.basis
                    .iter()
                    .all(|u| lanes.contains(u) && self.tau[*u] == F64::ZERO),
                "the shift's basis lanes are masked and not prescribed"
            );
            &self.basis
        }
    }

    /// The view's linear part at fixed coins, for the construction's checks.
    struct Coins {
        alpha: Vec<F192>,
        point: Vec<F192>,
        /// Distinct query positions.
        queries: Vec<usize>,
        /// If set, the last query is a position the opening does not open: stage 2 makes its row [`Shift::tau`]
        /// instead of zero, the view otherwise cancelled (an unopened row is free given the view).
        moved: Option<Shift>,
    }

    /// Lemma 3: `Δ = embed(δ) + ρ` with `V(Δ) = 0`, for `δ(p) = 0`, `ρ` in the lanes of `sup` alone (Lemma 3' of
    /// `docs/membership.md` for the pruned support): stage 1's basis among the dense partner lanes, the claim's moves
    /// in the masked partner lanes, stage 2 in the lanes not zero (its basis the first three that span, or among
    /// [`Shift::basis`]: every masked lane has the `h = 0` run stage 2 writes).
    fn cancel(delta: &[F64], c: &Coins, sup: &Support) -> Vec<F64> {
        let n = delta.len().trailing_zeros() as usize + 2;
        let d = in_lane(n);
        let half = 1usize << (d - 1);
        let (alpha, point) = (&c.alpha, &c.point);
        let one = F192::ONE;
        let mut t = vec![F64::ZERO; 1 << n];
        for (j, &w) in delta.iter().enumerate() {
            t[data_index(n, j)] = w;
        }
        let at = |s: usize, x: usize| (s << d) + x;
        let data_lane = |u_b: usize| &delta[u_b * half..(u_b + 1) * half];

        // Stage 1: S (the h = 1 halves of the lanes a = 1), solving f_1's data half, then (P).
        let alpha_b = &alpha[1..LANE_FOLD];
        let eq_b: Vec<F192> = (0..32).map(|u| eq_bits(alpha_b, u)).collect();
        let (basis_b, kb) = k_basis_among(&eq_b, &sup.dense);
        let ratio = (one + alpha[0]) * alpha[0].inv();
        let mut s_half = vec![vec![F64::ZERO; half]; 32];
        for x in 0..half {
            let v = (0..32).fold(F192::ZERO, |acc, u| acc + eq_b[u].mul_base(data_lane(u)[x])) * ratio;
            let k = kb.of(v);
            for i in 0..3 {
                s_half[basis_b[i]][x] = k[i];
            }
        }
        // (P): σ = T at R'_0 .. R'_4, σ(u) = S_u(P^{x'}), T(u) = ratio · δ_u(P^{x'}).
        let p_x = &point[..d - 1];
        let p_b = &point[d + 1..];
        let r_pts: Vec<Vec<F192>> = (0..5).map(|j| [&alpha_b[..j], &p_b[j..]].concat()).collect();
        let sigma = |s: &[Vec<F64>]| -> Vec<F192> { (0..32).map(|u| ml_k(&s[u], p_x)).collect() };
        let tau: Vec<F192> = (0..32).map(|u| ml_k(data_lane(u), p_x) * ratio).collect();
        let nu_b = |u: usize| -> Vec<F64> {
            // e_u + Σ κ_i(eq_b[u]) e_{basis_i}: a K-relation of the weights eq(α_B, ·).
            let mut v = vec![F64::ZERO; 32];
            v[u] = F64::ONE;
            for (i, k) in kb.of(eq_b[u]).into_iter().enumerate() {
                v[basis_b[i]] += k;
            }
            v
        };
        let free_b: Vec<usize> = sup.partners().into_iter().filter(|u| !basis_b.contains(u)).collect();
        let sig0 = sigma(&s_half);
        let rhs: Vec<F192> = r_pts.iter().map(|r| ml_e(&tau, r) + ml_e(&sig0, r)).collect();
        let m: Vec<Vec<F192>> = r_pts
            .iter()
            .map(|r| {
                let eq = build_eq_table_ext(r);
                free_b
                    .iter()
                    .map(|&u| {
                        let nu = nu_b(u);
                        (0..32).fold(F192::ZERO, |acc, v| acc + eq[v].mul_base(nu[v]))
                    })
                    .collect()
            })
            .collect();
        let e = solve_any(m, rhs, free_b.len()).expect("(N3): R'_0 .. R'_4 independent modulo α_B's conjugates");
        let chosen = free_b.clone();
        // H_k with H_k(P^{x'}) = e_k, on three in-lane words whose weights span E.
        let eq_px = build_eq_table_ext(p_x);
        let (hx, kh) = k_basis(&eq_px[..64]);
        for (&u, &ek) in chosen.iter().zip(&e) {
            if ek == F192::ZERO {
                continue;
            }
            let nu = nu_b(u);
            let h = kh.of(ek);
            for v in 0..32 {
                if nu[v] != F64::ZERO {
                    for i in 0..3 {
                        s_half[v][hx[i]] += nu[v] * h[i];
                    }
                }
            }
        }
        let sig = sigma(&s_half);
        for r in &r_pts {
            assert_eq!(ml_e(&sig, r), ml_e(&tau, r), "σ = T at R'");
        }
        assert_eq!(
            ml_e(&sig, alpha_b),
            ml_e(&tau, alpha_b),
            "σ(α_B) = T(α_B), by f_1's data half"
        );
        for u in 0..32 {
            for x in 0..half {
                t[at(2 * u + 1, half + x)] = s_half[u][x];
            }
        }

        // Stage 2: the h = 0 halves, the rows at the queries and f_1's other half.
        let sub = Subspace::new(d);
        let ws: Vec<Vec<F64>> = c.queries.iter().map(|&pi| sub.at(F64(pi as u64))).collect();
        let q = c.queries.len();
        let b_at = |t: &[F64], s: usize, k: usize| novel_eval(&t[at(s, half)..at(s, 2 * half)], &ws[k][..d - 1]);
        // The row at the last query moved to `c.moved`'s, if set; the others zero.
        let moved = |k: usize| c.moved.as_ref().filter(|_| k + 1 == q);
        let targets: Vec<Vec<F64>> = (0..64)
            .map(|s| {
                (0..q)
                    .map(|k| ws[k][d - 1] * b_at(&t, s, k) + moved(k).map_or(F64::ZERO, |m| m.tau[s]))
                    .collect()
            })
            .collect();
        let vand: Vec<Vec<F64>> = (0..q)
            .map(|k| {
                (0..q)
                    .map(|j| {
                        (0..d - 1)
                            .filter(|b| (j >> b) & 1 == 1)
                            .fold(F64::ONE, |acc, b| acc * ws[k][b])
                    })
                    .collect()
            })
            .collect();
        let c_s: Vec<F192> = (0..64).map(|s| eq_bits(alpha, s)).collect();
        let lanes = sup.lanes();
        let (basis_s, ks) = k_basis_among(&c_s, c.moved.as_ref().map_or(&lanes[..], |m| m.basis_in(sup)));
        for s in (0..64).filter(|s| !lanes.contains(s)) {
            assert!(
                targets[s].iter().all(|&v| v == F64::ZERO),
                "a zero lane's rows are zero"
            );
        }
        let mut acc = vec![F192::ZERO; half];
        for s in lanes.iter().copied().filter(|s| !basis_s.contains(s)) {
            let a = solve(vand.clone(), targets[s].clone()).expect("distinct query points");
            for (x, &w) in a.iter().enumerate() {
                t[at(s, x)] = w;
                acc[x] += c_s[s].mul_base(w);
            }
        }
        for (x, &v) in acc.iter().enumerate() {
            for (i, k) in ks.of(v).into_iter().enumerate() {
                t[at(basis_s[i], x)] = k;
            }
        }
        for (i, &b) in basis_s.iter().enumerate() {
            for k in (0..q).filter(|&k| moved(k).is_none()) {
                let a_val = novel_eval(&t[at(b, 0)..at(b, half)], &ws[k][..d - 1]);
                assert_eq!(a_val, targets[b][k], "basis lane {i} meets its rows");
            }
        }

        t
    }

    fn coins(rng: &mut StdRng, n: usize, q: usize) -> Coins {
        let d = in_lane(n);
        let p = (0..n - 2).map(|_| rng.random()).collect::<Vec<F192>>();
        let mut queries = Vec::new();
        while queries.len() < q {
            let pi = (rng.next_u64() as usize) & ((1 << (d + 1)) - 1);
            if !queries.contains(&pi) {
                queries.push(pi);
            }
        }
        Coins {
            alpha: (0..LANE_FOLD).map(|_| rng.random()).collect::<Vec<F192>>(),
            point: embed_point(&p),
            queries,
            moved: None,
        }
    }

    /// Random data with `δ(p) = 0` (three words fixed to cancel its value at `p`).
    fn null_difference(rng: &mut StdRng, n: usize, p_data: &[F192]) -> Vec<F64> {
        let mut delta: Vec<F64> = (0..1 << (n - 2)).map(|_| random_k(rng)).collect();
        let eq = build_eq_table_ext(p_data);
        let (idx, kb) = k_basis(&eq[..64]);
        let k = kb.of(evaluate(&delta, p_data));
        for i in 0..3 {
            delta[idx[i]] += k[i];
        }
        assert_eq!(evaluate(&delta, p_data), F192::ZERO);
        delta
    }

    /// Lemma 3 on random coins and data differences: `ρ` is on the random part, and `V(embed(δ) + ρ) = 0`: `f_1 = 0`,
    /// the rows at the queries are zero (by the PCS's own encoding), the claim's six round polynomials and its value
    /// zero.
    #[test]
    fn the_construction_cancels_the_view() {
        check_cancellation(N, &[100, 101]);
    }

    /// [`the_construction_cancels_the_view`] at the size of the membership witness table masked (`2^26` words).
    #[test]
    #[ignore = "a 2^26-word table: cargo test --release -p pcs_claim --lib -- --ignored mask"]
    fn the_construction_cancels_the_view_at_w_size() {
        check_cancellation(26, &[200]);
    }

    /// Lemma 3' (`docs/membership.md`): the construction inside `W`'s pruned support, ten partner lanes of 32.
    #[test]
    fn the_pruned_construction_cancels_the_view() {
        check_cancellation_in(N, &[110, 111], &Support::pruned_w());
        check_cancellation_in(18, &[114], &Support::pruned_w());
    }

    /// Negative controls: the claim's five moves need eight partner groups whose points separate (`docs/membership.md`).
    /// Five groups give two relations for five conditions; the 3-cube on the group bits `0 .. 2` (eight groups)
    /// confuses `R'_3` and `R'_4`, equal there but for a scale.
    #[test]
    #[should_panic(expected = "(N3)")]
    fn five_partner_groups_are_too_few() {
        let sup = Support {
            dense: PARTNER_DENSE.to_vec(),
            short: vec![4],
            a0: (0..32).collect(),
        };
        check_cancellation_in(N, &[120], &sup);
    }

    /// Eight partner groups not a cube (`{0, 1, 2, 3, 4, 8, 16, 17}`): the construction succeeds at random coins, but
    /// no triangular separation covers them (`docs/membership.md`: its bound would be a Schwartz–Zippel one over `K`), so
    /// the deployed layouts take the ten groups of `PARTNER_DENSE ∪ PARTNER_SHORT`.
    #[test]
    fn eight_partner_groups_work_at_random_coins() {
        let sup = Support {
            dense: PARTNER_DENSE.to_vec(),
            short: vec![4, 8, 16, 17],
            a0: (0..32).collect(),
        };
        check_cancellation_in(N, &[122, 123], &sup);
        let sup = Support {
            dense: PARTNER_DENSE.to_vec(),
            short: vec![4, 8, 16, 17],
            a0: (0..=24).collect(),
        };
        check_kernel_cancellation_in(20, &[124], partner_constants(), &[0, 1, 2], &sup);
    }

    /// See [`five_partner_groups_are_too_few`].
    #[test]
    #[should_panic(expected = "(N3)")]
    fn a_three_cube_of_partner_groups_does_not_separate() {
        let sup = Support {
            dense: PARTNER_DENSE.to_vec(),
            short: vec![4, 5, 6, 7],
            a0: (0..32).collect(),
        };
        check_cancellation_in(N, &[121], &sup);
    }

    /// [`the_pruned_construction_cancels_the_view`] at `W`'s size (`2^26` words).
    #[test]
    #[ignore = "a 2^26-word table: cargo test --release -p pcs_claim --lib -- --ignored pruned"]
    fn the_pruned_construction_cancels_the_view_at_w_size() {
        check_cancellation_in(26, &[210], &Support::pruned_w());
    }

    fn check_cancellation(n: usize, seeds: &[u64]) {
        check_cancellation_in(n, seeds, &Support::full_w());
    }

    /// `ρ` in `W`'s mask space of `sup` (`docs/membership.md`): zero in the lanes `sup` leaves zero; at `h = 0`
    /// only below the short run; at `h = 1` of a short partner lane only below [`H_RUN`]; the data untouched.
    fn assert_in_w_masks(t: &[F64], delta: &[F64], n: usize, sup: &Support) {
        let run = short_run(n);
        let d = in_lane(n);
        let half = 1usize << (d - 1);
        let lanes = sup.lanes();
        for (j, &w) in delta.iter().enumerate() {
            assert_eq!(t[data_index(n, j)], w, "the data untouched");
        }
        for s in 0..64 {
            let words = &t[s << d..(s + 1) << d];
            if !lanes.contains(&s) {
                assert!(words.iter().all(|&w| w == F64::ZERO), "lane {s} is zero");
                continue;
            }
            assert!(
                words[run.min(half)..half].iter().all(|&w| w == F64::ZERO),
                "lane {s}: h = 0 past the run"
            );
            if s & 1 == 1 && sup.short.contains(&(s >> 1)) {
                assert!(
                    words[half + H_RUN..].iter().all(|&w| w == F64::ZERO),
                    "lane {s}: h = 1 past H_RUN"
                );
            }
        }
    }

    fn check_cancellation_in(n: usize, seeds: &[u64], sup: &Support) {
        let q = first_level_queries(n);
        let d = in_lane(n);
        for &seed in seeds {
            let mut rng = StdRng::seed_from_u64(seed);
            let c = coins(&mut rng, n, q);
            let p_data: Vec<F192> = [&c.point[..d - 1], &c.point[d + 1..]].concat();
            let delta = null_difference(&mut rng, n, &p_data);
            let t = cancel(&delta, &c, sup);

            // ρ is on the random part, in sup's masks.
            assert_in_w_masks(&t, &delta, n, sup);
            // The view: f_1, the rows at the queries (by the PCS's encoding), the claim's round polynomials and value.
            view_is_cancelled(&t, n, &c.alpha, &c.point, &encoded_rows(&t, n, &c.queries));
        }
    }

    /// Why the partner lanes: with the data in every lane (no `a`), round 1's polynomial reads the data alone (the
    /// claim's point has `h = 1`, so no `h = 0` half reaches it): two data with the same claim value give different
    /// polynomials, whatever the masks.
    #[test]
    fn without_partner_lanes_round_1_leaks() {
        let mut rng = StdRng::seed_from_u64(7);
        let n = N;
        let d = in_lane(n);
        let half = 1usize << (d - 1);
        let mut point = (0..n).map(|_| rng.random()).collect::<Vec<F192>>();
        point[d - 1] = F192::ONE;
        let alpha = (0..LANE_FOLD).map(|_| rng.random()).collect::<Vec<F192>>();
        // Data (2^(n-1) words) at h = 1 of every lane; masks at h = 0.
        let place = |data: &[F64], rng: &mut StdRng| -> Vec<F64> {
            let mut t: Vec<F64> = (0..1usize << n).map(|_| random_k(rng)).collect();
            for (j, &w) in data.iter().enumerate() {
                t[(j & (half - 1)) | half | ((j >> (d - 1)) << d)] = w;
            }
            t
        };
        let p_data: Vec<F192> = [&point[..d - 1], &point[d..]].concat();
        let data1: Vec<F64> = (0..1 << (n - 1)).map(|_| random_k(&mut rng)).collect();
        // data2 = data1 + δ with δ(p) = 0.
        let mut delta: Vec<F64> = (0..1 << (n - 1)).map(|_| random_k(&mut rng)).collect();
        let eq = build_eq_table_ext(&p_data);
        let (idx, kb) = k_basis(&eq[..64]);
        for (i, k) in kb.of(evaluate(&delta, &p_data)).into_iter().enumerate() {
            delta[idx[i]] += k;
        }
        let data2: Vec<F64> = data1.iter().zip(&delta).map(|(&a, &b)| a + b).collect();
        let round1 = |t: &[F64]| level0_rounds(t, n, &point, &alpha)[0];
        let (t1, t1b, t2) = (
            place(&data1, &mut rng),
            place(&data1, &mut rng),
            place(&data2, &mut rng),
        );
        assert_eq!(evaluate(&t1, &point), evaluate(&t2, &point), "the same claim value");
        assert_eq!(round1(&t1), round1(&t1b), "the masks do not reach it");
        assert_ne!(round1(&t1), round1(&t2), "the data does");
    }

    // ---------------------------------------------------------------------------------------------------------
    // 4. The kernel layout: three bits read with fixed weights, no `h` and no `a` (`docs/membership.md`).

    /// Gaussian elimination of `m` (`rows × cols`) once, for many right sides: some `x` with `m x = b`, the free
    /// unknowns zero.
    struct Solver<T: Field> {
        tm: Vec<Vec<T>>,
        pivots: Vec<usize>,
        cols: usize,
    }

    impl<T: Field> Solver<T> {
        fn new(mut m: Vec<Vec<T>>, cols: usize) -> Self {
            let rows = m.len();
            let mut tm: Vec<Vec<T>> = (0..rows)
                .map(|i| (0..rows).map(|j| if i == j { T::ONE } else { T::ZERO }).collect())
                .collect();
            let mut pivots = Vec::new();
            let mut row = 0;
            for col in 0..cols {
                if row == rows {
                    break;
                }
                let Some(p) = (row..rows).find(|&r| m[r][col] != T::ZERO) else {
                    continue;
                };
                m.swap(row, p);
                tm.swap(row, p);
                let inv = m[row][col].inv();
                for x in m[row].iter_mut() {
                    *x *= inv;
                }
                for x in tm[row].iter_mut() {
                    *x *= inv;
                }
                for r in 0..rows {
                    let f = m[r][col];
                    if r != row && f != T::ZERO {
                        for c in 0..cols {
                            let v = m[row][c];
                            m[r][c] += f * v;
                        }
                        for c in 0..rows {
                            let v = tm[row][c];
                            tm[r][c] += f * v;
                        }
                    }
                }
                pivots.push(col);
                row += 1;
            }
            Self { tm, pivots, cols }
        }

        fn rank(&self) -> usize {
            self.pivots.len()
        }

        fn solve(&self, b: &[T]) -> Option<Vec<T>> {
            let y: Vec<T> = self
                .tm
                .iter()
                .map(|r| r.iter().zip(b).fold(T::ZERO, |a, (&x, &v)| a + x * v))
                .collect();
            if y[self.pivots.len()..].iter().any(|&v| v != T::ZERO) {
                return None;
            }
            let mut x = vec![T::ZERO; self.cols];
            for (r, &p) in self.pivots.iter().enumerate() {
                x[p] = y[r];
            }
            Some(x)
        }
    }

    /// The kernel layout's index (`d` in-lane bits): in-lane `x'' + 2^{d-2} f` (`f = f_0 + 2 f_1`, the fixed
    /// in-lane bits `d - 2`, `d - 1`), lane `B + 2 g` (`B` the fixed lane bit, lane bit `0`, folded first; `g` the
    /// group, lane bits `1 .. 5`); slot `s = f + 4 B`.
    fn kidx(d: usize, g: usize, xpp: usize, s: usize) -> usize {
        xpp + ((s & 3) << (d - 2)) + (((s >> 2) + 2 * g) << d)
    }

    /// The claim's weights on the eight slots: `eq((P_{d-2}, P_{d-1}, P_d), s)`.
    fn slot_weights(point: &[F192], d: usize) -> [F192; 8] {
        let bit = |p: F192, b: usize| if b == 1 { p } else { F192::ONE + p };
        std::array::from_fn(|s| bit(point[d - 2], s & 1) * bit(point[d - 1], (s >> 1) & 1) * bit(point[d], s >> 2))
    }

    /// A basis of `N = {k ∈ K^8 : Σ_s w_s k_s = 0}`: the masks the claim does not read.
    fn slot_kernel(w: &[F192; 8]) -> Vec<Vec<F64>> {
        let m: Vec<Vec<F64>> = (0..3).map(|c| (0..8).map(|s| coords(w[s])[c]).collect()).collect();
        let n = kernel(m, 8);
        assert_eq!(n.len(), 5, "the weights span E over K");
        n
    }

    /// Rows `[query][lane]` of the PCS's encoding (lane `u` at `u`: a leaf lists its lanes from lane 0), checked
    /// against [`novel_eval`] at the first query. (The orientation is not inferred from the rows: rows the
    /// construction made zero read the same either way.)
    fn lane_rows(t: &[F64], n: usize, queries: &[usize], sub: &Subspace) -> Vec<Vec<F64>> {
        let rows = encoded_rows(t, n, queries);
        let w = sub.at(F64(queries[0] as u64));
        for u in [3usize, 60] {
            assert_eq!(
                rows[0][u],
                novel_eval(lane(t, n, u), &w),
                "encoded_rows: lane {u} at index {u}"
            );
        }
        rows
    }

    /// The kernel layout's fixed coordinates `(P_{d-2}, P_{d-1}, P_d)` (limb bit 0, the digit, limb bit 1): weights
    /// `p / (1 + p)` = `Y`, `ω`, `Y^2`, so a coefficient's limbs `(c_0, c_1, c_2)` (limb 3 the kernel's) read as
    /// `c_0 + c_1 Y + c_2 Y^2` and the digits as `q_0 + ω q_1`, `ω = Y + Y^2` (checked by [`k3a_holds`]).
    fn layout_constants() -> [F192; 3] {
        let ratio = |r: F192| r * (F192::ONE + r).inv(); // p with p / (1 + p) = r
        let y = F192::Y;
        [ratio(y), ratio(y + y * y), ratio(y * y)]
    }

    fn frob(x: F192) -> F192 {
        (0..64).fold(x, |a, _| a * a)
    }

    /// (K3a): for every value class of `X(y) = (1, Ŵ_{d-2}(y), Ŵ_{d-1}(y), Ŵ_{d-2} Ŵ_{d-1}(y))` on the encoding domain,
    /// `e_P, φ(e_P), φ^2(e_P), X(y)` are independent over `E` (`e_P = eq((P_{d-2}, P_{d-1}), ·)`).
    fn k3a_holds(fixed: &[F192; 3], d: usize) -> bool {
        let e: [F192; 4] = std::array::from_fn(|f| eq_bits(&fixed[..2], f));
        let conj = |v: [F192; 4]| v.map(frob);
        let (e1, e2) = (conj(e), conj(conj(e)));
        let sub = Subspace::new(d);
        (0..8usize).all(|j| {
            let w = sub.at(F64((j << (d - 2)) as u64));
            let (x1, x2) = (F192::from(w[d - 2]), F192::from(w[d - 1]));
            let x = [F192::ONE, x1, x2, x1 * x2];
            let m: Vec<Vec<F192>> = (0..4).map(|f| vec![e[f], e1[f], e2[f], x[f]]).collect();
            solve(m, vec![F192::ONE, F192::ZERO, F192::ZERO, F192::ZERO]).is_some()
        })
    }

    /// `T`'s layout in v5z: the limb bits in-lane, the lane bit `a` at the Boolean coordinate `0` (partner lanes,
    /// as in the masked layout). Limb bit 0 reads `Y^2`, limb bit 1 `Y` (limbs `(c_0, c_2, c_1)` of
    /// `c_0 + c_1 Y + c_2 Y^2`): the order `(Y, Y^2)` fails (K3a) ([`limb_basis_search`]).
    fn partner_constants() -> [F192; 3] {
        let ratio = |r: F192| r * (F192::ONE + r).inv();
        [ratio(F192::Y * F192::Y), ratio(F192::Y), F192::ZERO]
    }

    #[test]
    #[ignore = "a search: cargo test --release -p pcs_claim --lib -- --ignored --nocapture limb_basis_search"]
    fn limb_basis_search() {
        let ratio = |r: F192| r * (F192::ONE + r).inv();
        let y = F192::Y;
        let one = F192::ONE;
        let cands = [
            ("Y", y),
            ("Y+1", y + one),
            ("Y^2", y * y),
            ("Y^2+1", y * y + one),
            ("Y^2+Y", y * y + y),
            ("Y^2+Y+1", y * y + y + one),
        ];
        for (na, a) in cands {
            for (nb, b) in cands {
                if na == nb {
                    continue;
                }
                let fixed = [ratio(a), ratio(b), F192::ZERO];
                let ok = [14, 20, 21, 22].iter().all(|&d| k3a_holds(&fixed, d));
                eprintln!("a = {na}, b = {nb}: {ok}");
            }
        }
    }

    /// (K3a) at every in-lane size leanPCS commits (`d = n − LANE_FOLD`, `n` from its `MIN_VARIABLES` to
    /// `MAX_VARIABLES`), so at every size of v5z's `T` (`n = log_rows + 6`, 19 to 28).
    #[test]
    fn the_layout_constants_meet_k3a() {
        let sizes = crate::lean_pcs::MIN_VARIABLES - LANE_FOLD..=crate::lean_pcs::MAX_VARIABLES - LANE_FOLD;
        let failing: Vec<(usize, bool, bool)> = sizes
            .map(|d| (d, k3a_holds(&layout_constants(), d), k3a_holds(&partner_constants(), d)))
            .filter(|&(_, a, b)| !(a && b))
            .collect();
        assert!(
            failing.is_empty(),
            "(K3a) fails at (d, kernel layout, partner lanes): {failing:?}"
        );
    }

    struct KCoins {
        alpha: Vec<F192>,
        point: Vec<F192>,
        queries: Vec<usize>,
        /// As [`Coins::moved`], for `δ = 0`.
        moved: Option<Shift>,
    }

    /// The kernel layout's construction (`docs/membership.md`, Lemma 6): `Δ = δ + ρ` with `ρ` a mask (in every
    /// group and `x''`, a vector of `N` on the eight slots) and `V(Δ) = 0`, for `δ(P) = 0`. `N = N_κ ⊕ N'`:
    /// `N_κ` is `κ` alone in either lane (`κ ∈ K^4` the `K`-relation of `e_P = eq(P^f, ·)`), invisible to every
    /// point whose in-lane fixed coordinates are `P`'s; `N'` (three directions) is the rest. Stage 1 (`N'`, Lemma 3's
    /// `S`): `f_1 ≡ 0` modulo `E κ`, then the claim's points `R_1 .. R_5`; stage 2 (`N_κ`, Lemma 3's `A`): every row,
    /// and `f_1`'s `κ`-part.
    ///
    /// `sup` restricts `ρ` to its lanes (Lemma 6' of `docs/membership.md` for the pruned support): `G_b` among the
    /// dense groups, the claim's moves in the masked partner groups, stage 2's basis lanes in the dense groups (whose
    /// masks are dense: they solve the dense `φ`). With a row prescribed ([`KCoins::moved`]) `δ = 0`: stage 1 does
    /// nothing, `φ` is of stage 2's interpolations alone, in the short runs, and its basis lanes are among
    /// [`Shift::basis`], dense or not.
    fn cancel_kernel(delta: &[F64], c: &KCoins, sup: &Support) -> Vec<F64> {
        let n = delta.len().trailing_zeros() as usize;
        let d = in_lane(n);
        let xb = d - 2;
        let (alpha, point) = (&c.alpha, &c.point);
        let one = F192::ONE;
        let nk = slot_kernel(&slot_weights(point, d));
        let mut t = delta.to_vec();
        let add = |t: &mut [F64], g: usize, xpp: usize, k: &[F64]| {
            for s in 0..8 {
                t[kidx(d, g, xpp, s)] += k[s];
            }
        };
        let scale = |k: &[F64], x: F64| -> Vec<F64> { k.iter().map(|&v| v * x).collect() };
        let cg: Vec<F192> = (0..32).map(|g| eq_bits(&alpha[1..LANE_FOLD], g)).collect();
        let cu: Vec<F192> = (0..64).map(|u| eq_bits(alpha, u)).collect();
        let pi = |k: &[F64]| -> [F192; 4] {
            std::array::from_fn(|f| (one + alpha[0]).mul_base(k[f]) + alpha[0].mul_base(k[f + 4]))
        };
        let e_of = |cf: &[F192]| -> [F192; 4] { std::array::from_fn(|f| eq_bits(cf, f)) };
        let e_p = e_of(&point[d - 2..d]);

        // κ: the K-relation of e_P; k*_B = κ in lane B's four slots; N' completes them to a basis of N.
        let kappa = {
            let m: Vec<Vec<F64>> = (0..3).map(|cc| (0..4).map(|f| coords(e_p[f])[cc]).collect()).collect();
            let k = kernel(m, 4);
            assert_eq!(k.len(), 1, "e_P's entries span E over K");
            k.into_iter().next().unwrap()
        };
        let kstar: [Vec<F64>; 2] = std::array::from_fn(|b| {
            (0..8)
                .map(|s| if s >> 2 == b { kappa[s & 3] } else { F64::ZERO })
                .collect()
        });
        let nprime: Vec<Vec<F64>> = {
            let mut chosen: Vec<Vec<F64>> = kstar.to_vec();
            for v in &nk {
                let mut trial = chosen.clone();
                trial.push(v.clone());
                let m: Vec<Vec<F64>> = (0..8).map(|s| trial.iter().map(|w| w[s]).collect()).collect();
                if kernel(m, trial.len()).is_empty() {
                    chosen = trial;
                }
            }
            assert_eq!(chosen.len(), 5);
            chosen[2..].to_vec()
        };
        // Projection of E^4 modulo E κ: subtract the f*-coordinate's multiple of κ, drop f*.
        let fs = (0..4).find(|&f| kappa[f] != F64::ZERO).unwrap();
        let kinv = kappa[fs].inv();
        let proj = |v: &[F192; 4]| -> Vec<F192> {
            let m = v[fs].mul_base(kinv);
            (0..4)
                .filter(|&f| f != fs)
                .map(|f| v[f] + m.mul_base(kappa[f]))
                .collect()
        };
        let to_k = |v: &[F192]| -> Vec<F64> { v.iter().flat_map(|&e| coords(e)).collect() };
        let f1_at = |t: &[F64], xpp: usize| -> [F192; 4] {
            std::array::from_fn(|f| {
                (0..64).fold(F192::ZERO, |a, u| {
                    a + cu[u].mul_base(t[xpp + (f << (d - 2)) + (u << d)])
                })
            })
        };

        // Stage 1: f_1 ≡ 0 mod E κ at every x'', by N' in three groups whose c'_g are a K-basis of E (N1, K2').
        let (gb, _) = k_basis_among(&cg, &sup.dense);
        let mut cols: Vec<Vec<F192>> = Vec::new();
        for &g in &gb {
            for v in &nprime {
                let p = pi(v);
                cols.push(proj(&std::array::from_fn(|f| cg[g] * p[f])));
            }
        }
        let smat: Vec<Vec<F64>> = (0..9)
            .map(|rr| cols.iter().map(|col| coords(col[rr / 3])[rr % 3]).collect())
            .collect();
        let s1 = Solver::new(smat, 9);
        assert_eq!(s1.rank(), 9, "(K2'): Π(N') spans E^4 / E κ");
        let comb3 = |x: &[F64]| -> Vec<F64> {
            (0..8)
                .map(|s| x.iter().zip(&nprime).fold(F64::ZERO, |a, (&xi, v)| a + xi * v[s]))
                .collect()
        };
        for xpp in 0..1usize << xb {
            let x = s1.solve(&to_k(&proj(&f1_at(&t, xpp)))).unwrap();
            for (gi, &g) in gb.iter().enumerate() {
                add(&mut t, g, xpp, &comb3(&x[3 * gi..3 * gi + 3]));
            }
        }
        // (P): moves n' (N' in a group g ∉ G_b, G_b compensating modulo E κ) times H, H(P^{x''}) = e (N2).
        let p_lane = &point[d..];
        let rj: Vec<Vec<F192>> = (1..6).map(|j| [&alpha[..j], &p_lane[j..]].concat()).collect();
        let lanes_of = |mv: &[(usize, Vec<F64>)], cf: &[F192]| -> Vec<F192> {
            let fw = e_of(cf);
            let mut lv = vec![F192::ZERO; 64];
            for (g, k) in mv {
                for b in 0..2 {
                    lv[b + 2 * g] += (0..4).fold(F192::ZERO, |a, f| a + fw[f].mul_base(k[f + 4 * b]));
                }
            }
            lv
        };
        let mut moves: Vec<Vec<(usize, Vec<F64>)>> = Vec::new();
        for g in sup.partners().into_iter().filter(|g| !gb.contains(g)) {
            for v in &nprime {
                let p = pi(v);
                let x = s1.solve(&to_k(&proj(&std::array::from_fn(|f| cg[g] * p[f])))).unwrap();
                let mut mv = vec![(g, v.clone())];
                for (gi, &gbg) in gb.iter().enumerate() {
                    mv.push((gbg, comb3(&x[3 * gi..3 * gi + 3])));
                }
                moves.push(mv);
            }
        }
        let phi_p = phi(&t, n, &point[..d]);
        let resid: Vec<F192> = rj.iter().map(|rp| ml_e(&phi_p, rp)).collect();
        let effects: Vec<Vec<F192>> = moves
            .iter()
            .map(|mv| {
                let lv = lanes_of(mv, &point[d - 2..d]);
                rj.iter().map(|rp| ml_e(&lv, rp)).collect()
            })
            .collect();
        let m: Vec<Vec<F192>> = (0..5)
            .map(|j| (0..moves.len()).map(|i| effects[i][j]).collect())
            .collect();
        let e = solve_any(m, resid, moves.len()).expect("(K5) = (N3): the moves reach R_1 .. R_5");
        let eq_px = build_eq_table_ext(&point[..xb]);
        let (hx, kh) = k_basis(&eq_px[..64]);
        for (mv, &ei) in moves.iter().zip(&e).filter(|(_, ei)| **ei != F192::ZERO) {
            for (i, h) in kh.of(ei).into_iter().enumerate() {
                if h != F64::ZERO {
                    for (g, k) in mv {
                        add(&mut t, *g, hx[i], &scale(k, h));
                    }
                }
            }
        }
        let phi_p = phi(&t, n, &point[..d]);
        for rp in &rj {
            assert_eq!(ml_e(&phi_p, rp), F192::ZERO, "stage 1 sets R_1 .. R_5");
        }

        // Stage 2: f_1 = φ κ now; every row, and φ, by N_κ: a_u(x'') κ in lane u. Lanes outside three basis lanes
        // interpolate their rows (⟨X(y), κ⟩ ≠ 0 by (K3a)); the basis lanes then solve f_1 = 0 coefficientwise, and
        // meet their rows as Σ_u c_u row_u(y) = f_1(y) = 0.
        let sub = Subspace::new(d);
        let ws: Vec<Vec<F64>> = c.queries.iter().map(|&p| sub.at(F64(p as u64))).collect();
        let q = c.queries.len();
        let xk = |k: usize| -> F64 {
            (0..4).fold(F64::ZERO, |a, f| {
                let mut x = F64::ONE;
                if f & 1 == 1 {
                    x *= ws[k][d - 2];
                }
                if f & 2 == 2 {
                    x *= ws[k][d - 1];
                }
                a + x * kappa[f]
            })
        };
        let r = q.next_power_of_two().trailing_zeros() as usize;
        assert!(r <= xb, "room to interpolate the rows");
        let vand: Vec<Vec<F64>> = (0..q)
            .map(|k| {
                (0..1usize << r)
                    .map(|j| (0..r).filter(|b| (j >> b) & 1 == 1).fold(F64::ONE, |a, b| a * ws[k][b]))
                    .collect()
            })
            .collect();
        let interp = Solver::new(vand.clone(), 1 << r);
        assert_eq!(interp.rank(), q, "distinct queries");
        let (bl, kb) = match &c.moved {
            None => k_basis_among(&cu, &sup.dense_lanes()),
            Some(m) => {
                assert!(delta.iter().all(|&w| w == F64::ZERO), "a row is prescribed at δ = 0");
                k_basis_among(&cu, m.basis_in(sup))
            }
        };
        let rows = lane_rows(&t, n, &c.queries, &sub);
        let lanes = sup.lanes();
        for u in (0..64).filter(|u| !lanes.contains(u)) {
            let moved = |k: usize| c.moved.as_ref().filter(|_| k + 1 == q).map_or(F64::ZERO, |m| m.tau[u]);
            assert!(
                (0..q).all(|k| rows[k][u] == F64::ZERO && moved(k) == F64::ZERO),
                "a zero lane's rows are zero"
            );
        }
        for u in lanes.iter().copied().filter(|u| !bl.contains(u)) {
            // The row at the last query moved to `c.moved`'s, if set; the others zero.
            let moved = |k: usize| c.moved.as_ref().filter(|_| k + 1 == q).map_or(F64::ZERO, |m| m.tau[u]);
            let vals: Vec<F64> = (0..q).map(|k| (rows[k][u] + moved(k)) * xk(k).inv()).collect();
            let a = interp.solve(&vals).unwrap();
            for (xpp, &aj) in a.iter().enumerate() {
                if aj != F64::ZERO {
                    add(&mut t, u >> 1, xpp, &scale(&kstar[u & 1], aj));
                }
            }
        }
        for xpp in 0..1usize << xb {
            let f1 = f1_at(&t, xpp);
            let phi_x = f1[fs].mul_base(kinv);
            for f in 0..4 {
                assert_eq!(f1[f], phi_x.mul_base(kappa[f]), "f_1 ∈ E κ after stage 1");
            }
            for (i, kv) in kb.of(phi_x).into_iter().enumerate() {
                let u = bl[i];
                add(&mut t, u >> 1, xpp, &scale(&kstar[u & 1], kv));
            }
        }

        t
    }

    fn check_kernel_cancellation(n: usize, seeds: &[u64]) {
        check_kernel_cancellation_at(n, seeds, layout_constants(), &[0, 1, 2, 3, 4, 6]);
    }

    fn check_kernel_cancellation_at(n: usize, seeds: &[u64], fixed: [F192; 3], data_slots: &[usize]) {
        check_kernel_cancellation_in(n, seeds, fixed, data_slots, &Support::full_t());
    }

    /// `ρ` in `T`'s mask space of `sup` (`docs/membership.md`): zero in the lanes `sup` leaves zero, and outside
    /// the dense groups only below the short run (`run`).
    fn assert_in_t_masks(rho: impl Fn(usize) -> F64, n: usize, sup: &Support, run: usize) {
        let d = in_lane(n);
        let lanes = sup.lanes();
        for g in 0..32 {
            for xpp in 0..1usize << (d - 2) {
                for s in 0..8 {
                    let w = rho(kidx(d, g, xpp, s));
                    if w == F64::ZERO {
                        continue;
                    }
                    assert!(
                        lanes.contains(&((s >> 2) + 2 * g)),
                        "ρ in the zero lane {}",
                        (s >> 2) + 2 * g
                    );
                    assert!(
                        sup.dense.contains(&g) || xpp < run,
                        "ρ outside M at group {g}, x'' {xpp}"
                    );
                }
            }
        }
    }

    /// `data_slots`: the slots `f + 4 B` holding data (the rest hold masks only), in the groups `sup.a0`.
    fn check_kernel_cancellation_in(n: usize, seeds: &[u64], fixed: [F192; 3], data_slots: &[usize], sup: &Support) {
        let q = first_level_queries(n);
        let d = in_lane(n);
        for &seed in seeds {
            let mut rng = StdRng::seed_from_u64(seed);
            let mut point = (0..n).map(|_| rng.random()).collect::<Vec<F192>>();
            point[d - 2..d + 1].copy_from_slice(&fixed);
            let mut queries = Vec::new();
            while queries.len() < q {
                let pi = (rng.next_u64() as usize) & ((1 << (d + 1)) - 1);
                if !queries.contains(&pi) {
                    queries.push(pi);
                }
            }
            let c = KCoins {
                alpha: (0..LANE_FOLD).map(|_| rng.random()).collect::<Vec<F192>>(),
                point,
                queries,
                moved: None,
            };
            // δ on the data slots (limb 3, f_0 = B = 1, excluded), δ(P) = 0 by three words of slot 0.
            let mut delta = vec![F64::ZERO; 1 << n];
            for &g in &sup.a0 {
                for xpp in 0..1usize << (d - 2) {
                    for &s in data_slots {
                        delta[kidx(d, g, xpp, s)] = random_k(&mut rng);
                    }
                }
            }
            let eq = build_eq_table_ext(&c.point);
            let (idx, kb) = k_basis(&eq[..64]);
            for (i, k) in kb.of(evaluate(&delta, &c.point)).into_iter().enumerate() {
                delta[idx[i]] += k;
            }
            assert_eq!(evaluate(&delta, &c.point), F192::ZERO);

            let t = cancel_kernel(&delta, &c, sup);

            // ρ = Δ − δ is a mask: a vector of N in every group and x''.
            let w = slot_weights(&c.point, d);
            for g in 0..32 {
                for xpp in 0..1usize << (d - 2) {
                    let read = (0..8).fold(F192::ZERO, |a, s| {
                        let i = kidx(d, g, xpp, s);
                        a + w[s].mul_base(t[i] + delta[i])
                    });
                    assert_eq!(read, F192::ZERO, "the mask at group {g}, x'' {xpp}");
                }
            }
            // ρ lies in the sparse mask space M (docs/membership.md): outside groups 0..3, only at x'' < short_run(n).
            assert_in_t_masks(|i| t[i] + delta[i], n, sup, short_run(n));
            // The view: f_1, the rows at the queries (by the PCS's encoding), the claim's round polynomials and value.
            view_is_cancelled(&t, n, &c.alpha, &c.point, &encoded_rows(&t, n, &c.queries));
        }
    }

    /// The kernel layout's construction on random coins.
    #[test]
    fn the_kernel_layout_cancels_the_view() {
        check_kernel_cancellation(22, &[300]);
    }

    /// The kernel layout with partner lanes (`T` in v5z: the limbs in-lane, `a` Boolean): data in limbs 0..2 of
    /// the lanes `a = 0`.
    #[test]
    fn the_partner_kernel_layout_cancels_the_view() {
        check_kernel_cancellation_at(22, &[320], partner_constants(), &[0, 1, 2]);
    }

    /// [`the_partner_kernel_layout_cancels_the_view`] at `T`'s size in v5z (`2^28` words).
    #[test]
    #[ignore = "a 2^28-word table: cargo test --release -p pcs_claim --lib -- --ignored partner_kernel"]
    fn the_partner_kernel_layout_cancels_the_view_at_t_size() {
        check_kernel_cancellation_at(28, &[331], partner_constants(), &[0, 1, 2]);
    }

    /// At more coins and at `2^23` words: the construction's masks stay at `x'' < short_run(n)` outside the dense
    /// groups.
    #[test]
    #[ignore = "more coins: cargo test --release -p pcs_claim --lib -- --ignored deployed_run"]
    fn the_partner_kernel_layout_stays_in_the_deployed_run() {
        let seeds: Vec<u64> = (340..346).collect();
        check_kernel_cancellation_at(22, &seeds, partner_constants(), &[0, 1, 2]);
        check_kernel_cancellation_at(23, &[346], partner_constants(), &[0, 1, 2]);
    }

    /// Lemma 6' (`docs/membership.md`): the partner kernel layout inside `T`'s pruned support (35 lanes of 64).
    #[test]
    fn the_pruned_partner_kernel_layout_cancels_the_view() {
        let sup = Support::pruned_t();
        check_kernel_cancellation_in(22, &[350, 351], partner_constants(), &[0, 1, 2], &sup);
        check_kernel_cancellation_in(20, &[353], partner_constants(), &[0, 1, 2], &sup);
    }

    /// [`the_pruned_partner_kernel_layout_cancels_the_view`] at `T`'s size (`2^28` words).
    #[test]
    #[ignore = "a 2^28-word table: cargo test --release -p pcs_claim --lib -- --ignored pruned"]
    fn the_pruned_partner_kernel_layout_cancels_the_view_at_t_size() {
        check_kernel_cancellation_in(28, &[354], partner_constants(), &[0, 1, 2], &Support::pruned_t());
    }

    /// [`the_kernel_layout_cancels_the_view`] at `T`'s size (`2^27` words).
    #[test]
    #[ignore = "a 2^27-word table: cargo test --release -p pcs_claim --lib -- --ignored kernel_layout"]
    fn the_kernel_layout_cancels_the_view_at_t_size() {
        check_kernel_cancellation(27, &[310]);
    }

    // ---------------------------------------------------------------------------------------------------------
    // 4. On leanPCS, from the adversarial review of the switch to it: the constructions at v5z's smallest sizes, the
    // opening's whole inventory at the same coins, an unopened row free given the view, and the coins of real proofs.

    /// v5z's smallest supported sizes (`2^14`, `2^15` rows): `W` at `2^18`, `2^19` words, `T` at `2^20`, `2^21`.
    #[test]
    fn the_constructions_cancel_the_view_at_the_smallest_sizes() {
        check_cancellation(18, &[900, 901]);
        check_cancellation(19, &[902]);
        check_kernel_cancellation_at(20, &[903, 904], partner_constants(), &[0, 1, 2]);
        check_kernel_cancellation_at(21, &[905], partner_constants(), &[0, 1, 2]);
    }

    use crate::test_whir::{Opening, run_opening};

    /// Two openings at the same coins are the same but for level 0's sibling digests (the tables differ): every
    /// scalar (each message, root and grind), every coin, every opened row and position.
    fn same_but_level_0_siblings(a: &Opening, b: &Opening) {
        assert_eq!(a.folds, b.folds, "the same coins");
        assert_eq!(a.scalars.len(), b.scalars.len());
        for (i, (x, y)) in a.scalars.iter().zip(&b.scalars).enumerate() {
            assert_eq!(x, y, "scalar {i} of {}", a.scalars.len());
        }
        assert_eq!(a.opens.len(), b.opens.len());
        for (level, (x, y)) in a.opens.iter().zip(&b.opens).enumerate() {
            assert_eq!(x.0, y.0, "positions, level {level}");
            assert_eq!(x.1, y.1, "rows, level {level}");
            if level == 0 {
                assert_ne!(x.2, y.2, "level 0's sibling digests differ: other tables");
            } else {
                assert_eq!(x.2, y.2, "siblings, level {level}");
            }
        }
    }

    /// Distinct positions, in the order first drawn.
    fn distinct(queries: &[usize]) -> Vec<usize> {
        let mut out = Vec::new();
        for &q in queries {
            if !out.contains(&q) {
                out.push(q);
            }
        }
        out
    }

    /// `W`'s layout, the opening's whole inventory: the opening of `embed(D) + R` and of `embed(D') + R + ρ` (`ρ`
    /// Lemma 3's at the first's coins) are the same at the same coins, every message, root, grind and row, but for
    /// level 0's sibling digests (the hashes of unopened rows). Without `ρ`, the messages differ.
    #[test]
    fn the_whole_opening_of_w_is_the_same_but_for_level_0_siblings() {
        let n = N;
        let mut rng = StdRng::seed_from_u64(0xE2E);
        let p = (0..n - 2).map(|_| rng.random()).collect::<Vec<F192>>();
        let point = embed_point(&p);
        let data: Vec<F64> = (0..1 << (n - 2)).map(|_| random_k(&mut rng)).collect();
        let mut mask_rng = StdRng::seed_from_u64(0xE2F);
        let t1 = pruned_w_table(&data, &mut mask_rng);
        let first = run_opening(&t1, n, &point, 77);
        let c = Coins {
            alpha: first.folds[..LANE_FOLD].to_vec(),
            point: point.clone(),
            queries: distinct(&first.opens[0].0),
            moved: None,
        };
        let delta = null_difference(&mut rng, n, &p);
        let diff = cancel(&delta, &c, &Support::pruned_w());
        assert_in_w_masks(&diff, &delta, n, &Support::pruned_w());
        let t2: Vec<F64> = t1.iter().zip(&diff).map(|(&a, &b)| a + b).collect();
        let changed = (0..1usize << (n - 2))
            .filter(|&j| t1[data_index(n, j)] != t2[data_index(n, j)])
            .count();
        assert!(changed > 1 << (n - 3), "the data differ");
        same_but_level_0_siblings(&first, &run_opening(&t2, n, &point, 77));
        let mut t3 = t1.clone();
        for (j, &w) in delta.iter().enumerate() {
            t3[data_index(n, j)] += w;
        }
        let control = run_opening(&t3, n, &point, 77);
        assert_ne!(control.scalars, first.scalars, "without ρ the opening differs");
    }

    /// [`the_whole_opening_of_w_is_the_same_but_for_level_0_siblings`] for `T`'s layout (the kernel layout with
    /// partner lanes, Lemma 6).
    #[test]
    fn the_whole_opening_of_t_is_the_same_but_for_level_0_siblings() {
        let n = 22;
        let d = in_lane(n);
        let mut rng = StdRng::seed_from_u64(0xE30);
        let mut point = (0..n).map(|_| rng.random()).collect::<Vec<F192>>();
        point[d - 2..d + 1].copy_from_slice(&partner_constants());
        // A table of T's pruned shape: its zero lanes zero (so committed and opened as such).
        let lanes = Support::pruned_t().lanes();
        let t1: Vec<F64> = (0..1usize << n)
            .map(|i| {
                if lanes.contains(&(i >> d)) {
                    random_k(&mut rng)
                } else {
                    F64::ZERO
                }
            })
            .collect();
        let first = run_opening(&t1, n, &point, 78);
        let c = KCoins {
            alpha: first.folds[..LANE_FOLD].to_vec(),
            point: point.clone(),
            queries: distinct(&first.opens[0].0),
            moved: None,
        };
        let delta = partner_data(&mut rng, n, 25, &c.point);
        let diff = cancel_kernel(&delta, &c, &Support::pruned_t());
        assert_in_t_masks(|i| diff[i] + delta[i], n, &Support::pruned_t(), short_run(n));
        let t2: Vec<F64> = t1.iter().zip(&diff).map(|(&a, &b)| a + b).collect();
        same_but_level_0_siblings(&first, &run_opening(&t2, n, &point, 78));
        let t3: Vec<F64> = t1.iter().zip(&delta).map(|(&a, &b)| a + b).collect();
        let control = run_opening(&t3, n, &point, 78);
        assert_ne!(control.scalars, first.scalars, "without ρ the opening differs");
    }

    /// Data `δ` of `T`'s layout in slots 0, 1, 2 at `a = 0` of the groups `0 .. groups`, with `δ(point) = 0`.
    fn partner_data(rng: &mut StdRng, n: usize, groups: usize, point: &[F192]) -> Vec<F64> {
        let d = in_lane(n);
        let mut delta = vec![F64::ZERO; 1 << n];
        for g in 0..groups {
            for xpp in 0..1usize << (d - 2) {
                for s in [0usize, 1, 2] {
                    delta[kidx(d, g, xpp, s)] = random_k(rng);
                }
            }
        }
        let eq = build_eq_table_ext(point);
        let (idx, kb) = k_basis(&eq[..64]);
        for (i, k) in kb.of(evaluate(&delta, point)).into_iter().enumerate() {
            delta[idx[i]] += k;
        }
        assert_eq!(evaluate(&delta, point), F192::ZERO);
        delta
    }

    /// `count` distinct positions of the first level's codeword (`2^(d+1)` rows).
    fn random_queries(rng: &mut StdRng, d: usize, count: usize) -> Vec<usize> {
        let mut queries = Vec::new();
        while queries.len() < count {
            let pi = (rng.next_u64() as usize) & ((1 << (d + 1)) - 1);
            if !queries.contains(&pi) {
                queries.push(pi);
            }
        }
        queries
    }

    /// The view cancelled by `t` at the coins `alpha` and `point`: `f_1 = 0`, every row of `rows` (the opened ones)
    /// zero, the claim's six round polynomials and its value zero.
    fn view_is_cancelled(t: &[F64], n: usize, alpha: &[F192], point: &[F192], rows: &[Vec<F64>]) {
        let d = in_lane(n);
        let c_s: Vec<F192> = (0..64).map(|s| eq_bits(alpha, s)).collect();
        for x in 0..1usize << d {
            let f1 = (0..64).fold(F192::ZERO, |acc, s| acc + c_s[s].mul_base(t[(s << d) | x]));
            assert_eq!(f1, F192::ZERO, "f_1 at {x}");
        }
        assert!(
            rows.iter().flatten().all(|&w| w == F64::ZERO),
            "every opened row is zero"
        );
        for (i, s) in level0_rounds(t, n, point, alpha).iter().enumerate() {
            assert_eq!(*s, [F192::ZERO; 3], "round {}", i + 1);
        }
        assert_eq!(evaluate(t, point), F192::ZERO, "the claim");
    }

    /// A random `τ` on the lanes `.. upto` of a leaf that `sup` does not leave zero, zero on the other lanes.
    fn block_tau(rng: &mut StdRng, sup: &Support, upto: usize) -> Vec<F64> {
        let lanes = sup.lanes();
        (0..64)
            .map(|l| {
                if l < upto && lanes.contains(&l) {
                    random_k(rng)
                } else {
                    F64::ZERO
                }
            })
            .collect()
    }

    /// The unopened row `row` (by lane) is `shift`'s: `τ` on every lane but stage 2's three basis lanes (so its
    /// blocks `.. upto` are `τ`, the zero lanes zero), and on those the words `Σ_s c_s row_s = f_1(y) = 0` gives.
    fn row_is_shifted(row: &[F64], shift: &Shift, alpha: &[F192], upto: usize) {
        assert_eq!(&row[..upto], &shift.tau[..upto], "the unopened row's blocks moved by τ");
        let off: Vec<usize> = (0..64).filter(|&u| row[u] != shift.tau[u]).collect();
        assert!(
            off.len() == 3 && off.iter().all(|u| shift.basis.contains(u)),
            "τ on every lane but three of the shift's basis: {off:?}"
        );
        let fold = (0..64).fold(F192::ZERO, |acc, u| acc + eq_bits(alpha, u).mul_base(row[u]));
        assert_eq!(fold, F192::ZERO, "the row's fold is f_1's value at its position");
    }

    /// `W`'s pruned layout of `data`: the data at [`data_index`], the masks drawn from `rng` where `W`'s pruned
    /// support has them (`h = 0` below the short run; the dense partner lanes' `h = 1`; the short ones' first
    /// [`H_RUN`]), zero elsewhere.
    fn pruned_w_table(data: &[F64], rng: &mut StdRng) -> Vec<F64> {
        let n = data.len().trailing_zeros() as usize + 2;
        let d = in_lane(n);
        let half = 1usize << (d - 1);
        let run = short_run(n).min(half);
        let mut t = vec![F64::ZERO; 1 << n];
        for lane in Support::pruned_w().lanes() {
            let words = &mut t[lane << d..(lane + 1) << d];
            words[..run].iter_mut().for_each(|w| *w = random_k(rng));
            if lane & 1 == 1 {
                let h1 = if PARTNER_DENSE.contains(&(lane >> 1)) {
                    half
                } else {
                    H_RUN
                };
                words[half..half + h1].iter_mut().for_each(|w| *w = random_k(rng));
            }
        }
        for (j, &w) in data.iter().enumerate() {
            t[data_index(n, j)] = w;
        }
        t
    }

    /// `T`'s deployed layout on leanPCS's query counts: for a position the opening does not open (one past `|Q|`, or
    /// the sibling of an opened one, whose digest the opening sends), any `τ` on the 14 masked lanes of its leaf's
    /// first sponge block (lanes `0 .. 16`), or on the 24 of its first two (`0 .. 33`), is reached by a mask
    /// difference in `M'` that leaves the view unchanged: the block is uniform given the view, and so is the digest
    /// the opening sends. The row's one relation, `Σ_s c_s row_s = f_1(y)`, is met in three of the lanes
    /// [`SHIFT_BASIS`], outside the blocks.
    #[test]
    fn an_unopened_rows_first_block_is_free_given_the_view_of_t() {
        for (n, seed, sibling, blocks) in [
            (22usize, 0xB10u64, false, 1),
            (22, 0xB12, true, 1),
            (23, 0xB11, true, 2),
        ] {
            check_shift_of_t(n, seed, sibling, blocks);
        }
    }

    /// [`an_unopened_rows_first_block_is_free_given_the_view_of_t`] for `W`'s pruned layout (the data untouched): the
    /// same 14 lanes, the same 24.
    #[test]
    fn an_unopened_rows_first_block_is_free_given_the_view_of_w() {
        for (n, seed, blocks) in [(18usize, 0xB20u64, 1), (20, 0xB21, 1), (20, 0xB22, 2)] {
            check_shift_of_w(n, seed, blocks);
        }
    }

    /// The two tests above at `W`'s and `T`'s sizes (`2^26` and `2^28` words), the first block.
    #[test]
    #[ignore = "2^26- and 2^28-word tables: cargo test --release -p pcs_claim --lib -- --ignored first_block"]
    fn an_unopened_rows_first_block_is_free_at_w_and_t_size() {
        check_shift_of_w(26, 0xB24, 1);
        check_shift_of_t(28, 0xB13, true, 1);
    }

    /// A shift `τ` of the unopened row on the masked lanes of its leaf's first `blocks` sponge blocks, in `T`'s
    /// deployed layout of `2^n` words: in `M'`, a mask of the kernel `N`, the view cancelled.
    fn check_shift_of_t(n: usize, seed: u64, sibling: bool, blocks: usize) {
        let sup = Support::pruned_t();
        let q = first_level_queries(n);
        let d = in_lane(n);
        let upto = blocks * SPONGE_BLOCK;
        let mut rng = StdRng::seed_from_u64(seed);
        let mut point = (0..n).map(|_| rng.random()).collect::<Vec<F192>>();
        point[d - 2..d + 1].copy_from_slice(&partner_constants());
        let mut queries = random_queries(&mut rng, d, q + 1);
        if sibling {
            let s = queries[0] ^ 1;
            assert!(!queries[..q].contains(&s));
            queries[q] = s;
        }
        let shift = Shift {
            tau: block_tau(&mut rng, &sup, upto),
            basis: SHIFT_BASIS.to_vec(),
        };
        assert_eq!(
            shift.tau.iter().filter(|w| **w != F64::ZERO).count(),
            [14, 24][blocks - 1]
        );
        let c = KCoins {
            alpha: (0..LANE_FOLD).map(|_| rng.random()).collect::<Vec<F192>>(),
            point,
            queries,
            moved: Some(shift.clone()),
        };
        let t = cancel_kernel(&vec![F64::ZERO; 1 << n], &c, &sup);
        let w = slot_weights(&c.point, d);
        for g in 0..32 {
            for xpp in 0..1usize << (d - 2) {
                let read = (0..8).fold(F192::ZERO, |a, s| a + w[s].mul_base(t[kidx(d, g, xpp, s)]));
                assert_eq!(read, F192::ZERO, "the mask at group {g}, x'' {xpp}");
            }
        }
        assert_in_t_masks(|i| t[i], n, &sup, short_run(n));
        let rows = lane_rows(&t, n, &c.queries, &Subspace::new(d));
        row_is_shifted(&rows[q], &shift, &c.alpha, upto);
        view_is_cancelled(&t, n, &c.alpha, &c.point, &rows[..q]);
    }

    /// [`check_shift_of_t`] for `W`'s pruned layout, the unopened row the sibling of an opened one.
    fn check_shift_of_w(n: usize, seed: u64, blocks: usize) {
        let sup = Support::pruned_w();
        let q = first_level_queries(n);
        let d = in_lane(n);
        let upto = blocks * SPONGE_BLOCK;
        let mut rng = StdRng::seed_from_u64(seed);
        let p = (0..n - 2).map(|_| rng.random()).collect::<Vec<F192>>();
        let mut queries = random_queries(&mut rng, d, q + 1);
        let s = queries[0] ^ 1;
        assert!(!queries[..q].contains(&s));
        queries[q] = s;
        let shift = Shift {
            tau: block_tau(&mut rng, &sup, upto),
            basis: SHIFT_BASIS.to_vec(),
        };
        assert_eq!(
            shift.tau.iter().filter(|w| **w != F64::ZERO).count(),
            [14, 24][blocks - 1]
        );
        let c = Coins {
            alpha: (0..LANE_FOLD).map(|_| rng.random()).collect::<Vec<F192>>(),
            point: embed_point(&p),
            queries,
            moved: Some(shift.clone()),
        };
        let t = cancel(&vec![F64::ZERO; 1 << (n - 2)], &c, &sup);
        assert_in_w_masks(&t, &vec![F64::ZERO; 1 << (n - 2)], n, &sup);
        let rows = lane_rows(&t, n, &c.queries, &Subspace::new(d));
        row_is_shifted(&rows[q], &shift, &c.alpha, upto);
        view_is_cancelled(&t, n, &c.alpha, &c.point, &rows[..q]);
    }

    /// The row's one relation: an unopened row folds to `f_1`'s value at its position, so a row that is zero outside
    /// its first block has 11 free words there, not 14. With stage 2's basis lanes in the block (lanes `0, 1, 2`, the
    /// first three that span, as the constructions take them without a [`Shift`]), `τ` is reached on the lanes
    /// `3 .. 16` and the relation gives the other three: the block is free by the masked lanes outside it.
    #[test]
    fn an_unopened_row_meets_one_relation() {
        let (n, sup) = (18usize, Support::pruned_w());
        let q = first_level_queries(n);
        let d = in_lane(n);
        let mut rng = StdRng::seed_from_u64(0xB23);
        let p = (0..n - 2).map(|_| rng.random()).collect::<Vec<F192>>();
        let queries = random_queries(&mut rng, d, q + 1);
        let tau = block_tau(&mut rng, &sup, SPONGE_BLOCK);
        let mut free = tau.clone();
        free[..3].fill(F64::ZERO);
        let c = Coins {
            alpha: (0..LANE_FOLD).map(|_| rng.random()).collect::<Vec<F192>>(),
            point: embed_point(&p),
            queries,
            moved: Some(Shift {
                tau: free.clone(),
                basis: vec![0, 1, 2],
            }),
        };
        let t = cancel(&vec![F64::ZERO; 1 << (n - 2)], &c, &sup);
        let rows = lane_rows(&t, n, &c.queries, &Subspace::new(d));
        view_is_cancelled(&t, n, &c.alpha, &c.point, &rows[..q]);
        assert_eq!(&rows[q][3..], &free[3..], "τ on the lanes 3 .. 16");
        // The three words the relation gives are not τ's: the fold of τ whole is not zero.
        let fold = |row: &[F64]| (0..64).fold(F192::ZERO, |acc, u| acc + eq_bits(&c.alpha, u).mul_base(row[u]));
        assert_eq!(fold(&rows[q]), F192::ZERO);
        assert_ne!(fold(&tau), F192::ZERO);
        assert_ne!(&rows[q][..3], &tau[..3]);
    }

    /// The coins of one opening of a real proof, as `quotient`'s `v5z_level0_coins` writes them: `n`, level 0's six
    /// fold challenges, the claim's point, the queries as drawn.
    fn read_coins(path: &str) -> (usize, Vec<F192>, Vec<F192>, Vec<usize>) {
        let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("the coins file {path}: {e}"));
        let mut lines = text.lines();
        let n: usize = lines.next().expect("n").trim().parse().expect("n");
        let mut ext = |count: usize| -> Vec<F192> {
            (0..count)
                .map(|_| {
                    let l: Vec<u64> = lines
                        .next()
                        .expect("an element")
                        .split_whitespace()
                        .map(|x| u64::from_str_radix(x, 16).expect("hex"))
                        .collect();
                    F192::new(l[0], l[1], l[2])
                })
                .collect()
        };
        let alpha = ext(LANE_FOLD);
        let point = ext(n);
        let queries = lines
            .next()
            .expect("the queries")
            .split_whitespace()
            .map(|x| x.parse().expect("a query"))
            .collect();
        (n, alpha, point, queries)
    }

    /// Lemma 6 at the coins of a real v5z proof's opening of `T` (`MASK_COINS_T`, written by `quotient`'s
    /// `v5z_level0_coins`): `ρ` in the deployed masks, the view cancelled.
    #[test]
    #[ignore = "MASK_COINS_T=<file> cargo test --release -p pcs_claim --lib -- --ignored real_coins"]
    fn lemma_6_at_the_real_coins_of_t() {
        let path = std::env::var("MASK_COINS_T").expect("MASK_COINS_T: a coins file of quotient's v5z_level0_coins");
        let (n, alpha, point, raw) = read_coins(&path);
        let d = in_lane(n);
        let q = first_level_queries(n);
        assert_eq!(raw.len(), q);
        assert_eq!(
            &point[d - 2..d + 1],
            &partner_constants(),
            "T's claim has the layout's constants"
        );
        let c = KCoins {
            alpha,
            point,
            queries: distinct(&raw),
            moved: None,
        };
        let delta = partner_data(&mut StdRng::seed_from_u64(0xC01), n, 25, &c.point);
        let t = cancel_kernel(&delta, &c, &Support::pruned_t());
        assert_in_t_masks(|i| t[i] + delta[i], n, &Support::pruned_t(), short_run(n));
        // ρ in the deployed masks: at a = 0 a multiple of κ = (1, 0, 1, 1) (slots f = 0, 2, 3), dense in groups 0..4,
        // elsewhere only at x'' < short_run(n).
        let run = short_run(n).min(1 << (d - 2));
        for g in 0..32 {
            for xpp in 0..1usize << (d - 2) {
                let rho: Vec<F64> = (0..8)
                    .map(|s| t[kidx(d, g, xpp, s)] + delta[kidx(d, g, xpp, s)])
                    .collect();
                assert_eq!(rho[1], F64::ZERO, "a = 0, slot f = 1 holds no mask");
                assert!(rho[0] == rho[3] && rho[2] == rho[3], "a = 0: a multiple of κ");
                if rho.iter().any(|&w| w != F64::ZERO) {
                    assert!(
                        g < 4 || xpp < run,
                        "ρ outside the deployed masks at group {g}, x'' {xpp}"
                    );
                }
            }
        }
        let rows = encoded_rows(&t, n, &c.queries);
        view_is_cancelled(&t, n, &c.alpha, &c.point, &rows);
        println!(
            "T at the coins of {path}: n = {n}, {} queries, {} distinct: view cancelled",
            raw.len(),
            c.queries.len()
        );
    }

    /// Lemma 3 at the coins of a real v5z proof's opening of `W` (`MASK_COINS_W`).
    #[test]
    #[ignore = "MASK_COINS_W=<file> cargo test --release -p pcs_claim --lib -- --ignored real_coins"]
    fn lemma_3_at_the_real_coins_of_w() {
        let path = std::env::var("MASK_COINS_W").expect("MASK_COINS_W: a coins file of quotient's v5z_level0_coins");
        let (n, alpha, point, raw) = read_coins(&path);
        let d = in_lane(n);
        assert_eq!(raw.len(), first_level_queries(n));
        assert_eq!(
            &point[d - 1..d + 1],
            &[F192::ONE, F192::ZERO],
            "W's claim is at h = 1, a = 0"
        );
        let p_data: Vec<F192> = [&point[..d - 1], &point[d + 1..]].concat();
        let c = Coins {
            alpha,
            point,
            queries: distinct(&raw),
            moved: None,
        };
        let delta = null_difference(&mut StdRng::seed_from_u64(0xC02), n, &p_data);
        let t = cancel(&delta, &c, &Support::pruned_w());
        assert_in_w_masks(&t, &delta, n, &Support::pruned_w());
        let rows = encoded_rows(&t, n, &c.queries);
        view_is_cancelled(&t, n, &c.alpha, &c.point, &rows);
        println!(
            "W at the coins of {path}: n = {n}, {} queries, {} distinct: view cancelled",
            raw.len(),
            c.queries.len()
        );
    }
}
