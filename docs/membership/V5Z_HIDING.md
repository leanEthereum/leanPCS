<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# v5c and v5z: the revealed values are uniform

## 0. v5c (2026-12-19; deployed as v5d): one stage

v5c ([`V5Z.md`](V5Z.md) §0, [`../night/mgas.md`](../night/mgas.md) §2.2) places a row's cells as `X = ũ(y)`, `Y =
ṽ(y)`, `C = ṽ(y + 1)`, `V = ũ(y + 1)` and reveals, at `s`, the three values `X = ũ(s)`, `C = ṽ(s + 1)`, `S = ũ(s + 1)
+ ṽ(s)`. A padding row `r` holds `X, C, Y` uniform and `V = Y + C (1 + X)`, at `ũ[2r] = X`, `ṽ[2r] = Y`, `ṽ[2r+1] =
C`, `ũ[2r+1] = V`. With `a, b = L_{2r}(s), L_{2r+1}(s)` and `L_j(s + 1) = L_{j⊕1}(s)`, a row's `C` word moves `(X, C,
S)` by `((1 + X_r) b, a, (1 + X_r) a + b)` (affine given the `X` and `Y` words), its `Y` word by `(b, b, 0)`. Over the
315,689 rows' `C` words the map is onto `E³` (rank 9 over `K`) for `s ∉ K`, but for `X` words in a set of probability
about `|K|^{9 − rows}`. So `(X, C, S)` is uniform on `E³` given the statement, in **one stage** (v5z's argument below
needs two: `(X, C, Y + V)` by the `C` words, then `Y` by the `Y` words). `ε_rev` has the same form, `≤ 2^-128` (the
`s ∈ K` term) plus a negligible rank term. Checked exactly at full size: `tests/v5z_hiding.rs`,
`revealed_values_are_uniform_on_membership` (rank 9 and the closed forms against the prover) and
`v5z::tests::revealed_values_are_uniform_by_the_padding_rows`. Not yet in Lean (`V5z.End.stepReveal` states v5z's).

**§1–§6 are v5z's** (2026-12-17 to 2026-12-19), with v5z's placement (`C = ũ(y + 1)`, `V = ṽ(y + 1)`).

The companion of [`V5Z.md`](V5Z.md) §4 ("Revealed values"). v5z reveals, at the random `s ∈ E`,

  `X = ũ(s)`, `C = ũ(s + 1)`, `Y = ṽ(s)`, `V = ṽ(s + 1)`,

and the public `next_u = σ_u(s)`, `next_v = σ_v(s)`; the three claims' values are functions of these and of the coins.
This note proves that `(X, C, Y, V)` is uniform on `E^4`, whatever the witness, by the padding rows alone, and
checks the maps it uses on the real circuit (`crates/membership/quotient/tests/v5z_hiding.rs`).

Notation as in [`V5Z.md`](V5Z.md) §1: `K = GF(2^64)`, `E = K[Y]/(Y^3 + Y + 1)`, `T' = span(β_0 .. β_22)` (`β_0 = 1`),
`R' = span(β_1 .. β_22)`, `Z'` vanishing on `T'`, `S(x) = x^2 + x`, `φ` the Frobenius of `E/K`. `N = 315,689` padding
rows; padding row `r` has the point `t = point(2r) ∈ R'` and three uniform words: `x` (its `X`), `c` (its `C`), `e`
(its `Y`), and `V = e + c + x c`.

## 1. Statement

**Theorem.** Let `s ∈ E \ K`. There is a set `Bad_x ⊂ K^N` of the padding rows' `x`-words, independent of `s`, of
`α` and of the witness, with `Pr[x ∈ Bad_x] ≤ |K|^{11 − N}`, such that for every witness and every `x ∉ Bad_x`,
`(X, C, Y, V)` is **exactly uniform on `E^4`** over the `c`- and `e`-words. Hence, over the padding rows, `(X, C, Y, V)`
is within `|K|^{11−N} = 2^{−64 · 315,678}` of uniform, and over a uniform `s`

  `ε_rev ≤ Pr[s ∈ K] + |K|^{11 − N} = 2^{−128} + 2^{−20,203,392}`.

`α` plays no part (`W` is committed before it), nor do the wiring, `h` or `q`: the revealed values are `W`'s
evaluations. The padding rows' cells being fixed points of `σ` matters for the identity (`h` vanishes there), not here.
The words must be true randomness for the statistical statement (ChaCha words make it computational).

**The structure.** The `e`-words move `Y` and `V` by the same amount (below), so `(Y, V)` has `K`-rank 3, not 6, over
them, and `Y + V` comes from the `c`- and `x`-words through `V = Y + C + X C`, which is quadratic in `(x, c)`. So the
split is: given `x`, the map `(c, e) ↦ (X, C, Y + V, Y)` is `K`-affine with linear part onto `E^4`: `(X, C, Y + V)` from
the `c`-words (rank 9), then `Y` from the `e`-words (rank 3).

## 2. The maps

`L_y` is the Lagrange basis of `T'`. `Z'` is linearized, so its derivative is a constant and
`L_y(s) = κ / (s + y)`, `κ = w_23(s)` (`w_0 = x`, `w_{k+1} = S(w_k)`, `w_23 = Z'` up to a scale, `w_k' = 1`);
`κ ≠ 0` for `s ∉ T'`. As `1 ∈ T'`, `L_y(s + 1) = L_{y+1}(s)`. Write `σ = S(s)`, `τ_t = S(t) ∈ K`; then
`(s + t)(s + t + 1) = σ + τ_t` and `1/(s + t) + 1/(s + t + 1) = 1/(σ + τ_t)`. `S` is injective on `R'` (its kernel
`{0, 1}` meets `R'` in 0), so the `τ_t` are distinct, and `σ ∈ K` iff `s ∈ K` (`x^2 + x = k ∈ K` has its roots in
`K` or in `GF(2^128)`, which meets `E` in `K`).

A padding row adds `x L_t + c L_{t+1}` to `ũ` and `e (L_t + L_{t+1}) + (c + x c) L_{t+1}` to `ṽ`, so it adds

| | `X` | `C` | `Y` | `V` | `Y + V` |
|---|---|---|---|---|---|
| `x`, given `c` | `κ/(s+t)` | `κ/(s+t+1)` | `c κ/(s+t+1)` | `c κ/(s+t)` | `c κ/(σ+τ_t)` |
| `c`, given `x` | `κ/(s+t+1)` | `κ/(s+t)` | `(1+x) κ/(s+t+1)` | `(1+x) κ/(s+t)` | `(1+x) κ/(σ+τ_t)` |
| `e` | 0 | 0 | `κ/(σ+τ_t)` | `κ/(σ+τ_t)` | 0 |

times the word. The rest of the witness moves only the constant terms.

**Normal form of the `c`-map.** The `E`-linear bijection `(a, b, z) ↦ (a + b, b + (s + 1)(a + b), z + a + b)/κ` takes
the `c`-word's weights `(X, C, Y + V)` to `(1, t, x_t)/(σ + τ_t)` (using `1/(s + t) = (s + t + 1)/(σ + τ_t)`). A
bijection keeps `K`-ranks.

## 3. Two lemmas

Let `τ_1, ..., τ_M ∈ K` be distinct (`M ≥ 4`), `σ ∈ E \ K` with minimal polynomial `ν(τ) = (τ + σ)(τ + σ_1)(τ + σ_2)`
(`σ_j = φ^j(σ)`), and `g : [M] → K^m`. Let `Φ(e) = Σ_i e_i g(i)/(σ + τ_i) ∈ E^m` and `Φ^+(e) = (Σ_i e_i/(σ + τ_i),
Φ(e)) ∈ E^{1+m}`, both `K`-linear in `e ∈ K^M`. For a 4-set `T` of indices let `w^T_i = Π_{j ∈ T \ i} (τ_i + τ_j)^{-1}`,
`Δ_T[f] = Σ_{i ∈ T} w^T_i f(i)` (the third divided difference: zero iff `f` on `T` is a polynomial of degree `≤ 2` in
`τ`), and `D(T) = (Δ_T[τ^k g])_{k = 0, 1, 2} ∈ (K^m)^3`. Let `𝒟 = span_K {D(T)}`.

**Lemma A.** `Φ^+` is onto `E^{1+m}` iff `𝒟 = K^{3m}`; in particular this does not depend on `σ ∉ K`.

*Proof.* (i) Any three `1/(σ + τ_i)` are `K`-independent (a relation clears to a nonzero polynomial of degree `≤ 2` over
`K` with root `σ`, of degree 3), so the first coordinate is onto `E` and its kernel `N_0` has dimension `M − 3`.
(ii) `e^T_i = w^T_i ν(τ_i)` (on `T`, zero elsewhere; `ν(τ_i) ≠ 0`) lies in `N_0`:
`Σ_{i ∈ T} w^T_i ν(τ_i)/(σ + τ_i) = Δ_T[(τ + σ_1)(τ + σ_2)] = 0`. Ordering the indices, the `M − 3` windows of four
consecutive ones give independent `e^T` (triangular), so they span `N_0`. (iii)
`Φ(e^T) = Σ_{i ∈ T} w^T_i g(i)(τ_i^2 + c_1 τ_i + c_0) = D_2(T) + c_1 D_1(T) + c_0 D_0(T)`, `c_1 = σ_1 + σ_2 = ν_2 + σ`,
`c_0 = σ_1 σ_2 = ν_0/σ`. `1, c_1, c_0` span `span(1, σ, σ^{-1}) = E` (`a + bσ + c/σ = 0` gives a quadratic for `σ`),
so `χ : (D_0, D_1, D_2) ↦ D_2 + c_1 D_1 + c_0 D_0` is a `K`-isomorphism `(K^m)^3 → E^m`. As `e ↦ D_k` is
`K`-linear (`D_k(T) = Σ_i e^T_i τ_i^k g(i)/ν(τ_i)`), `Φ(N_0) = χ(𝒟)`. So `Φ^+` is onto iff `Φ(N_0) = E^m` iff
`𝒟 = K^{3m}`. ∎

**Lemma B.** `𝒟 ≠ K^{3m}` iff there are `ℓ_1, ..., ℓ_m ∈ K[τ]_{≤ 2}`, not all zero, and `r ∈ K[τ]_{≤ 2}` with
`Σ_j ℓ_j(τ_i) g_j(i) = r(τ_i)` for every `i`.

*Proof.* A functional `λ = (λ_{k,j})` vanishes on every `D(T)` iff `f = Σ_j ℓ_j(τ) g_j` (`ℓ_j = Σ_k λ_{k,j} τ^k`) has
`Δ_T[f] = 0` for every 4-set, iff `f` agrees on all points with its quadratic interpolant through three of them. ∎

## 4. Proof of the theorem

Fix `s ∉ K` (so `κ ≠ 0`, `σ ∉ K`) and the witness.

**The `c`-words, given `x`.** By §2 the map `c ↦ (X, C, Y + V)` is affine with linear part equivalent to `Φ^+` for
`g(t) = (t, x_t)` (`m = 2`) over the padding rows. By Lemmas A and B it is onto `E^3` unless there are
`(ℓ_t, ℓ_x) ≠ 0` and `r` (each of degree `≤ 2`) with `ℓ_t(τ_t) t + ℓ_x(τ_t) x_t = r(τ_t)` at every padding row.
`Bad_x` is the set of such `x`:

- `ℓ_x = 0` is impossible: `t ℓ_t(t^2 + t) = r(t^2 + t)` at `N > 5` points `t` is an identity of polynomials of degree
  `≤ 5`; substituting `t + 1` (same `t^2 + t`) and adding gives `ℓ_t(t^2 + t) = 0`, so `ℓ_t = 0`.
- `ℓ_x ≠ 0` vanishes at two `τ`'s at most, and at the other `≥ N − 2` rows the equation fixes `x_t`. For each of the
  `|K|^9` triples `(ℓ_t, ℓ_x, r)` this has probability `|K|^{−(N−2)}` over the uniform `x`:
  `Pr[Bad_x] ≤ |K|^{11 − N}`.

`Bad_x` depends on `x` and the points `t` only: not on `s`, `α` or the witness. (For `x ∉ Bad_x` this holds for every
`s ∉ K` at once.)

**The `e`-words, given `x` and `c`.** `e ↦ Y` is affine with linear part `e ↦ κ Σ_t e_t/(σ + τ_t)`, onto `E` by
Lemma A (i); `X`, `C` and `Y + V` do not depend on `e`.

**Together.** For `x ∉ Bad_x`, `(X, C, Y + V)` is uniform on `E^3` over `c` (an onto affine map of a uniform vector),
and given `c`, `Y` is uniform on `E` over `e`. So `(X, C, Y + V, Y)`, and `(X, C, Y, V)`, is uniform on `E^4`. ∎

The weaker statement that `(X, C)` alone is uniform over the `c`-words is the case `m = 1` (`g = t`), the first item
above; over the `x`- and `c`-words together it has rank 6 (checked below).

## 5. Remark: `q̃_1` (no longer revealed)

An earlier draft revealed `q̃_1 = q_1(s)`, the high digit of `q`. It would be affine in the `e`-words given `(x, c)`:
`q` is linear in `ṽ`, and an `e`-word changes neither `h` (`S_v` vanishes at the padding points) nor `G` (it enters
`ṽ(y)` and `ṽ(y + 1)` alike), so it adds `e (L_t + L_{t+1}) S_v D_u / Z'` to `q`. Its `q_1(s)`-weight, less a
multiple of its `Y`-weight, is a nonzero public constant times `Σ_{p ∈ {t, t+1}} F_1(p)/(s + p)`, with
`F_1 = (S_v D_u) div Z' = α A_1 + A_0` and `A_0, A_1 ∈ K[x]` public. Lemma A (with `g` the four functions
`a_t + a_{t+1}`, `a_t (t + 1) + a_{t+1} t` and the same of `b`, where `a_p = A_1(p)`, `b_p = A_0(p)`) would reduce `(Y, q̃_1)`'s
uniformity, for every `s ∉ K` and every `α`, to one rank-12 condition on the public `A_0, A_1` at the padding points,
to be checked by computation. Not needed now.

## 6. The test

`crates/membership/quotient/tests/v5z_hiding.rs` computes `(X, C, Y, V)` black-box: the columns' novel-basis
coefficients (`ntt::coefficients`) evaluated at `s` and `s + 1` (`domain::evaluate`), at a random `s ∈ E`, for the
circuit's cells with the padding rows filled as above (and checks that `half::padded_sigma` fixes their cells). On
16 padding rows (the first four, the last four, eight evenly spread), moving one word by 1 at a time (`V` recomputed):

1. the closed forms of §2 hold exactly, for every row and word;
2. `(X, C)` over the `x`- and `c`-words: rank 6 (and over three rows' words);
3. over the `e`-words: `X, C` fixed, `Y` and `V` moved equally, `Y` of rank 3;
4. with `x` fixed, `(X, C, Y + V)` over the `c`-words: rank 9, the map additive and `K`-linear;
5. with `x` fixed, `(X, C, Y, V)` over the `c`- and `e`-words: **rank 12**;
6. the same columns for a second witness (another secret, the same padding), and the `e`-columns again for other
   `x`- and `c`-words.

**Result**: all hold on a small circuit (`2^10` rows, 285 padding rows; the default test) and on the membership
circuit (`2^22` rows, 315,689 padding rows; `cargo test --release -p quotient --test v5z_hiding -- --ignored`,
17 s on 32 threads of an AMD EPYC 9575F, 2026-12-17). The test checks the maps of the proof at one `s`; the theorem's bound is the
proof's, not the test's.
