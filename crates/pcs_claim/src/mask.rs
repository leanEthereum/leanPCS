// Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
//! The masked layout of `docs/ZK_PLAIN_WHIR.md`: a table whose plain WHIR opening reveals nothing about its data
//! beyond the claim's value.
//!
//! A table of `n` variables (`d = n - 6` in-lane bits, six lane bits) holds data of `n - 2` variables at two fixed
//! coordinates: bit `d - 1` (`h`, the top in-lane bit) is `1` and bit `d` (`a`, lane bit `0`, the first variable WHIR
//! folds) is `0`. Every other word is uniform. A claim `D(p) = v` on the data is the claim `f(P) = v` at
//! [`embed_point`]`(p)`.
//!
//! The tests check the document's construction (Lemma 3) on real WHIR encodings: the rows a plain opening shows and
//! its first six round polynomials are section 1's, and for a data difference `δ` with `δ(p) = 0` the construction
//! gives a mask difference `ρ` with `V(embed(δ) + ρ) = 0`.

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
    assert!(data.len().is_power_of_two() && n >= crate::LANE_FOLD + 2, "data of at least 2^(LANE_FOLD) words");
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Codeword, LANE_FOLD, LOG_INV_RATE, PUBLIC_DIGEST, commit, evaluate, iv, ood_point, open, verify_claim,
        wire_proof};
    use pcs::whir::{build_eq_table_ext, eq_bits};
    use primitives::test_rng::Rng;

    // ---------------------------------------------------------------------------------------------------------
    // Small fields and linear algebra.

    trait Field:
        Copy + PartialEq + std::ops::Add<Output = Self> + std::ops::Mul<Output = Self> + std::ops::AddAssign + std::ops::MulAssign
    {
        const ZERO: Self;
        fn inv(self) -> Self;
    }
    impl Field for F64 {
        const ZERO: Self = F64::ZERO;
        fn inv(self) -> Self {
            F64::inv(self)
        }
    }
    impl Field for F192 {
        const ZERO: Self = F192::ZERO;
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
            let Some(p) = (row..m.len()).find(|&r| m[r][col] != T::ZERO) else { continue };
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
            let Some(p) = (row..m.len()).find(|&r| m[r][col] != F64::ZERO) else { continue };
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
        coeffs.iter().zip(&eq).fold(F192::ZERO, |acc, (&c, &e)| acc + e.mul_base(c))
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
    fn level0_rounds(table: &[F64], n: usize, weights: &[(F192, &[F192])], alpha: &[F192]) -> Vec<[F192; 3]> {
        let d = in_lane(n);
        // Per claim: eq(c^lane, ·) and φ_c over the 64 lanes, as tables folded bit 0 first.
        let mut tabs: Vec<(F192, Vec<F192>, Vec<F192>)> = weights
            .iter()
            .map(|&(g, c)| (g, build_eq_table_ext(&c[d..]), phi(table, n, &c[..d])))
            .collect();
        let fold = |t: &[F192], r: F192| -> Vec<F192> {
            (0..t.len() / 2).map(|u| t[2 * u] * (F192::ONE + r) + t[2 * u + 1] * r).collect()
        };
        let gy = F192::Y;
        let mut out = Vec::new();
        for &a in alpha.iter().take(LANE_FOLD) {
            let at = |y: F192| -> F192 {
                tabs.iter().fold(F192::ZERO, |acc, (g, e, f)| {
                    let (e, f) = (fold(e, y), fold(f, y));
                    acc + *g * e.iter().zip(&f).fold(F192::ZERO, |s, (&x, &z)| s + x * z)
                })
            };
            let (s0, s1, sg) = (at(F192::ZERO), at(F192::ONE), at(gy));
            // S(Y) = c0 + c1 Y + c2 Y^2 through (0, s0), (1, s1), (g, sg).
            let c12 = s1 + s0;
            let c2 = (sg + s0 + c12 * gy) * (gy * gy + gy).inv();
            out.push([s0, c12 + c2, c2]);
            for t in &mut tabs {
                t.1 = fold(&t.1, a);
                t.2 = fold(&t.2, a);
            }
        }
        out
    }

    fn e_of(x: verifier::E) -> F192 {
        F192::new(x.c0, x.c1, x.c2)
    }

    /// leanVM's query sampling (`verifier::whir::sample_queries`).
    fn sample_queries(tr: &mut verifier::Transcript, block_length: u64, count: usize) -> Vec<u64> {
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

    const N: usize = 18;

    fn random_k(rng: &mut Rng) -> F64 {
        F64(rng.next_u64())
    }

    // ---------------------------------------------------------------------------------------------------------
    // 1. Section 1 against a real opening.

    /// A plain opening of a masked table: the claim at `embed_point(p)` is the data's value at `p`, the opening
    /// verifies, and the verifier's replay shows section 1's rows (`L_s(y_π)`) and round polynomials.
    #[test]
    fn a_plain_opening_shows_section_1s_view() {
        let mut rng = Rng::new(1);
        let data: Vec<F64> = (0..1 << (N - 2)).map(|_| random_k(&mut rng)).collect();
        let table = embed(&data, || random_k(&mut rng));
        let p = rng.ext_vec(N - 2);
        let point = embed_point(&p);
        assert_eq!(evaluate(&table, &point), evaluate(&data, &p), "the claim reads the data alone");
        let committed = commit(table.clone(), true);
        let claim = committed.claim_at(point.clone());
        let proof = wire_proof(&open(&table, &committed, &claim, Codeword::Free));
        verify_claim(&claim, &proof).expect("the opening verifies");

        // Replay level 0 (verify_claim_paths, then verify_whir's first level).
        let mut tr = verifier::Transcript::new(
            &proof,
            verifier::Digest(iv(&claim)),
            verifier::Digest(PUBLIC_DIGEST),
            true,
        );
        tr.next_scalars(2).unwrap();
        let lambda = e_of(tr.sample());
        let target = claim.ood + lambda * claim.value;
        let to_v = |x: F192| verifier::E::new(x.c0, x.c1, x.c2);
        let mut polys = vec![tr.sumcheck_round_poly(3, to_v(target), None).unwrap()];
        let mut alpha = Vec::new();
        for _ in 0..LANE_FOLD {
            let a = tr.sample();
            alpha.push(e_of(a));
            let prev = polys.last().unwrap();
            let next_claim = prev.iter().rev().fold(verifier::E::new(0, 0, 0), |acc, &c| acc * a + c);
            polys.push(tr.sumcheck_round_poly(3, next_claim, None).unwrap());
        }
        let d = in_lane(N);
        tr.next_scalars(2).unwrap();
        tr.samples(d);
        let ood1 = tr.next_scalar().unwrap();
        tr.sumcheck_round_poly(3, ood1, None).unwrap();
        tr.grind_check(17).unwrap();
        let block = 1u64 << (d + LOG_INV_RATE);
        let config = pcs::whir::config_for_rate(N, LOG_INV_RATE).unwrap();
        let queries = sample_queries(&mut tr, block, config.queries[0]);
        tr.sample();
        let rows = tr.merkle(verifier::Digest(claim.root), block, &queries, 64, 64).unwrap();

        // The rows: lane s at row position 63 - s (the codeword leads with the last lane).
        let sub = Subspace::new(d);
        for (&pi, row) in queries.iter().zip(&rows) {
            let w = sub.at(F64(pi));
            for s in 0..64 {
                assert_eq!(F64(row[63 - s].0), novel_eval(lane(&table, N, s), &w), "row {pi}, lane {s}");
            }
        }
        // The round polynomials: S_1 .. S_6 of eq(z, ·) + λ eq(P, ·).
        let z = ood_point(N, &claim.root);
        let ours = level0_rounds(&table, N, &[(F192::ONE, &z), (lambda, &point)], &alpha);
        for (i, (mine, theirs)) in ours.iter().zip(&polys).enumerate() {
            let theirs: Vec<F192> = theirs.iter().map(|&x| e_of(x)).collect();
            assert_eq!(mine.to_vec(), theirs, "round {}", i + 1);
        }
    }

    // ---------------------------------------------------------------------------------------------------------
    // 2. Lemma 3's construction.

    /// The view's linear part at fixed coins, for the construction's checks.
    struct Coins {
        alpha: Vec<F192>,
        /// The out-of-domain points (one in `pcs_claim`, two in the EIP draft).
        z: Vec<Vec<F192>>,
        point: Vec<F192>,
        /// Distinct query positions.
        queries: Vec<usize>,
    }

    /// Lemma 3: `Δ = embed(δ) + ρ` with `V(Δ) = 0`, for `δ(p) = 0`.
    fn cancel(delta: &[F64], c: &Coins) -> Vec<F64> {
        let n = delta.len().trailing_zeros() as usize + 2;
        let d = in_lane(n);
        let half = 1usize << (d - 1);
        let (alpha, z, point) = (&c.alpha, &c.z, &c.point);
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
        let (basis_b, kb) = k_basis(&eq_b);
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
        let free_b: Vec<usize> = (0..32).filter(|u| !basis_b.contains(u)).collect();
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
        assert_eq!(ml_e(&sig, alpha_b), ml_e(&tau, alpha_b), "σ(α_B) = T(α_B), by f_1's data half");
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
        let targets: Vec<Vec<F64>> = (0..64)
            .map(|s| (0..q).map(|k| ws[k][d - 1] * b_at(&t, s, k)).collect())
            .collect();
        let vand: Vec<Vec<F64>> = (0..q)
            .map(|k| {
                (0..q)
                    .map(|j| (0..d - 1).filter(|b| (j >> b) & 1 == 1).fold(F64::ONE, |acc, b| acc * ws[k][b]))
                    .collect()
            })
            .collect();
        let c_s: Vec<F192> = (0..64).map(|s| eq_bits(alpha, s)).collect();
        let (basis_s, ks) = k_basis(&c_s);
        let mut acc = vec![F192::ZERO; half];
        for s in (0..64).filter(|s| !basis_s.contains(s)) {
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
            for k in 0..q {
                let a_val = novel_eval(&t[at(b, 0)..at(b, half)], &ws[k][..d - 1]);
                assert_eq!(a_val, targets[b][k], "basis lane {i} meets its rows");
            }
        }

        // Stage 3: (Z) at every out-of-domain point, by ν ⊗ G with ν ∈ N_α and G = U ⊗ V vanishing on the
        // queries: per point k, λ_{s,k} solves (Z) at R^{z_k}_0 .. R^{z_k}_5; then one G per lane s with
        // (1 + z_k^h) G(z_k^{x'}) = λ_{s,k} for every k.
        let nu_s = |s: usize| -> Vec<F64> {
            let mut v = vec![F64::ZERO; 64];
            v[s] = F64::ONE;
            for (i, k) in ks.of(c_s[s]).into_iter().enumerate() {
                v[basis_s[i]] += k;
            }
            v
        };
        let free_s: Vec<usize> = (0..64).filter(|s| !basis_s.contains(s)).collect();
        let lams: Vec<Vec<F192>> = z
            .iter()
            .map(|zk| {
                let rz: Vec<Vec<F192>> = (0..6).map(|j| [&alpha[..j], &zk[d + j..]].concat()).collect();
                let phi_z = phi(&t, n, &zk[..d]);
                let rhs: Vec<F192> = rz.iter().map(|r| ml_e(&phi_z, r)).collect();
                let m: Vec<Vec<F192>> = rz
                    .iter()
                    .map(|r| {
                        let eq = build_eq_table_ext(r);
                        free_s
                            .iter()
                            .map(|&s| {
                                let nu = nu_s(s);
                                (0..64).fold(F192::ZERO, |acc, v| acc + eq[v].mul_base(nu[v]))
                            })
                            .collect()
                    })
                    .collect();
                solve_any(m, rhs, free_s.len()).expect("(N5): R^z_0 .. R^z_5 independent modulo α's conjugates")
            })
            .collect();
        // U: degree < 2^r, vanishing on the queries, U(z_{k,lo}) != 0 for every k.
        let r = (q + 1).next_power_of_two().trailing_zeros() as usize;
        assert!(r < d - 1, "room for the high part");
        let umat: Vec<Vec<F64>> = (0..q)
            .map(|k| {
                (0..1usize << r)
                    .map(|j| (0..r).filter(|b| (j >> b) & 1 == 1).fold(F64::ONE, |acc, b| acc * ws[k][b]))
                    .collect()
            })
            .collect();
        let u = kernel(umat, 1 << r)
            .into_iter()
            .find(|u| z.iter().all(|zk| ml_k(u, &zk[..r]) != F192::ZERO))
            .expect("(N4): some U with U(z_lo) != 0");
        // V: its K-coordinates on the high indices, solving `V(z_{k,hi}) = target_k` for every k (3m K-equations).
        let hi = d - 1 - r;
        let eq_hi: Vec<Vec<F192>> = z.iter().map(|zk| build_eq_table_ext(&zk[r..d - 1])).collect();
        let solve_v = |targets: &[F192]| -> Vec<F64> {
            let rows: Vec<Vec<F64>> = (0..z.len())
                .flat_map(|k| (0..3).map(move |c| (k, c)))
                .map(|(k, c)| (0..1usize << hi).map(|j| coords(eq_hi[k][j])[c]).collect())
                .collect();
            let rhs: Vec<F64> = targets.iter().flat_map(|&t| coords(t)).collect();
            solve_any(rows, rhs, 1 << hi).expect("(N4): V's evaluations onto E^m")
        };
        for (fi, &s0) in free_s.iter().enumerate() {
            if lams.iter().all(|l| l[fi] == F192::ZERO) {
                continue;
            }
            let targets: Vec<F192> = z
                .iter()
                .zip(&lams)
                .map(|(zk, l)| l[fi] * ((one + zk[d - 1]) * ml_k(&u, &zk[..r])).inv())
                .collect();
            let v = solve_v(&targets);
            let nu = nu_s(s0);
            for s in 0..64 {
                if nu[s] == F64::ZERO {
                    continue;
                }
                for (jh, &vj) in v.iter().enumerate() {
                    if vj == F64::ZERO {
                        continue;
                    }
                    for (jl, &uj) in u.iter().enumerate() {
                        let x = jl + (jh << r);
                        t[at(s, x)] += nu[s] * vj * uj;
                    }
                }
            }
        }
        t
    }

    fn coins(rng: &mut Rng, n: usize, q: usize, m: usize) -> Coins {
        let d = in_lane(n);
        let p = rng.ext_vec(n - 2);
        let mut queries = Vec::new();
        while queries.len() < q {
            let pi = (rng.next_u64() as usize) & ((1 << (d + 1)) - 1);
            if !queries.contains(&pi) {
                queries.push(pi);
            }
        }
        let z = (0..m).map(|_| rng.ext_vec(n)).collect();
        Coins { alpha: rng.ext_vec(LANE_FOLD), z, point: embed_point(&p), queries }
    }

    /// Random data with `δ(p) = 0` (three words fixed to cancel its value at `p`).
    fn null_difference(rng: &mut Rng, n: usize, p_data: &[F192]) -> Vec<F64> {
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

    /// Lemma 3 on random coins and data differences, with one out-of-domain point (as `pcs_claim`) and two (as the
    /// EIP draft): `ρ` is on the random part, and `V(embed(δ) + ρ) = 0`: `f_1 = 0`, the rows at the queries are zero
    /// (by the PCS's own encoding), the six round polynomials of each claim's part (so for every combination) and
    /// the answers zero.
    #[test]
    fn the_construction_cancels_the_view() {
        check_cancellation(N, &[(100, 1), (101, 1), (102, 2), (103, 2)]);
    }

    /// [`the_construction_cancels_the_view`] at the size of the membership witness table masked (`2^26` words).
    #[test]
    #[ignore = "a 2^26-word table: cargo test --release -p pcs_claim --lib -- --ignored mask"]
    fn the_construction_cancels_the_view_at_w_size() {
        check_cancellation(26, &[(200, 1), (201, 2)]);
    }

    fn check_cancellation(n: usize, cases: &[(u64, usize)]) {
        let config = pcs::whir::config_for_rate(n, LOG_INV_RATE).unwrap();
        let q = config.queries[0];
        let d = in_lane(n);
        for &(seed, m) in cases {
            let mut rng = Rng::new(seed);
            let c = coins(&mut rng, n, q, m);
            let p_data: Vec<F192> = [&c.point[..d - 1], &c.point[d + 1..]].concat();
            let delta = null_difference(&mut rng, n, &p_data);
            let t = cancel(&delta, &c);

            // ρ is on the random part.
            for (j, &w) in delta.iter().enumerate() {
                assert_eq!(t[data_index(n, j)], w);
            }
            // f_1 = 0.
            let c_s: Vec<F192> = (0..64).map(|s| eq_bits(&c.alpha, s)).collect();
            for x in 0..1usize << d {
                let f1 = (0..64).fold(F192::ZERO, |acc, s| acc + c_s[s].mul_base(t[(s << d) | x]));
                assert_eq!(f1, F192::ZERO, "f_1 at {x}");
            }
            // The rows at the queries, by the PCS's encoding.
            let rows = pcs::whir::encoded_rows(&t, n, LANE_FOLD, LOG_INV_RATE, &c.queries);
            assert!(rows.iter().flatten().all(|&w| w == F64::ZERO), "every opened row is zero");
            // The six round polynomials of each claim's part, and the answers.
            for point in std::iter::once(&c.point).chain(&c.z) {
                for (i, s) in level0_rounds(&t, n, &[(F192::ONE, &point[..])], &c.alpha).iter().enumerate() {
                    assert_eq!(*s, [F192::ZERO; 3], "round {}", i + 1);
                }
                assert_eq!(evaluate(&t, point), F192::ZERO, "the claim and the answers");
            }
        }
    }

    /// Why the partner lanes: with the data in every lane (no `a`), round 1 at `Y = 1 + z^lane_0` is the claim's
    /// part alone (`eq(z_0, 1 + z_0) = 0`), which no `h = 0` half reaches: two data with the same claim value give
    /// different values there, whatever the masks.
    #[test]
    fn without_partner_lanes_round_1_leaks() {
        let mut rng = Rng::new(7);
        let n = N;
        let d = in_lane(n);
        let half = 1usize << (d - 1);
        let mut point = rng.ext_vec(n);
        point[d - 1] = F192::ONE;
        let z = rng.ext_vec(n);
        let alpha = rng.ext_vec(LANE_FOLD);
        let lambda = rng.ext();
        // Data (2^(n-1) words) at h = 1 of every lane; masks at h = 0.
        let place = |data: &[F64], rng: &mut Rng| -> Vec<F64> {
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
        let round1_at = |t: &[F64]| -> F192 {
            let s = level0_rounds(t, n, &[(F192::ONE, &z), (lambda, &point)], &alpha)[0];
            let y = F192::ONE + z[d];
            s[0] + s[1] * y + s[2] * y * y
        };
        let (t1, t1b, t2) = (place(&data1, &mut rng), place(&data1, &mut rng), place(&data2, &mut rng));
        assert_eq!(evaluate(&t1, &point), evaluate(&t2, &point), "the same claim value");
        assert_eq!(round1_at(&t1), round1_at(&t1b), "the masks do not reach it");
        assert_ne!(round1_at(&t1), round1_at(&t2), "the data does");
    }
}
