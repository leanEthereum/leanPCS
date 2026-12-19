# Zero knowledge over plain WHIR, by the committed layout

**Question.** The membership proof's zero knowledge is proved over a zero-knowledge PCS (ZK-WHIR); the openings the
code makes are leanVM's WHIR, which is not zero knowledge. Can the proof stay statistically zero knowledge when the
openings are plain WHIR, by changing only what is committed?

**Answer.** Yes, for any table: commit it in a **masked layout** (below), four times its size, and plain WHIR's
opening reveals nothing about the data beyond the claim's value (Theorem 1). The layout follows
[`zk_whir_for_free.tex`](../../zk-for-free/zk_whir_for_free.tex) (random values in a half that the claim does not read,
and a random partner of the first folded variable), adapted to three things that note does not have: entries in
`K = GF(2^64)` with challenges in `E = GF(2^192)`, WHIR's first round folding six variables (the lanes) by a sumcheck,
and the commitment's out-of-domain answers. Two of the adaptations are forced, and the obvious alternatives leak
(section 5).

**Deployed: the pruned layouts** (2026-12-19, [`night/mmask.md`](night/mmask.md)). The theorems below are stated
for the full layouts (every non-data word uniform), which the Lean proves on the previous PCS. The membership prover
draws its masks from a smaller space `M'`: only the lanes the constructions of Lemmas 3 and 6 use carry masks. Ten
partner groups `G = D ∪ S` (`D = {0, 1, 2, 3}` dense, `S = {4, 8, 16, 17, 18, 19}` in short runs of `R = 2^{r+3}`
positions, `r = 9`), the other partner lanes zero; `W`'s `h = 0` halves short (uniform at `x < R`), so 42 of `W`'s 64
lanes are nonzero; `T`'s data-free `a = 0` lanes (groups 25 … 31) and the `a = 1` lanes outside `G` zero, 35 nonzero.
Theorems 1 and 5 hold with masks uniform on `M'` (Theorems 1', 5'), the same bad-coin bound up to `2^-190`-type
distinctness terms: Lemmas 3' and 6' are Lemmas 3 and 6's three stages on those lanes, and their independence
conditions (N3'), (N5') follow by **triangular separation** (Lemma 4b on a subset: multilinear products supported in
`G`, nonzero at one point and zero at the later ones; the union of their supports is exactly `G`, which is how `S` was
chosen). Five groups, or the 3-cube of eight, fail (tested). `T`'s Merkle hybrid (V5) starts at a leaf's second sponge
block, which holds masked lanes (§9.4); `layout::MASK_EMPTY_GROUPS` restores the masks of `T`'s empty groups, with
which the first-block argument holds as before. The proof format is unchanged. Not yet in Lean.

For the membership protocol: `W` (`2^24` words) becomes `2^26`; `T` (`2^28`) would become `2^30`, beyond the stacks
the previous PCS (leanVM `c445e3d5`'s WHIR) was configured and certified for (`2^15 .. 2^28`), so v5z lays `T` out in
the kernel layout of section 9 at `2^28` instead. Section 6 has the first design and its costs; `crates/pcs_claim/src/mask.rs` builds the layout and checks the proof's construction
on real WHIR encodings (section 7).

Notation: `K = GF(2^64)`, `E = K[X]/(X^3 + X + 1)`, `q = 2^64`, `φ(x) = x^q` the Frobenius of `E/K` (order 3), `Tr`
the trace `E → K`. Characteristic 2: `−x = x`. For `p ∈ E^m` and `i ∈ {0,1}^m`, `eq(p, i) = Π_b (1 + p_b + i_b)`; the
multilinear extension of `g : {0,1}^m → E` is `g(p) = Σ_i g(i) eq(p, i)`; `φ` acts on points coordinatewise, and
`φ(eq(p, i)) = eq(φ(p), i)`.

## 1. What a plain WHIR opening reveals

`pcs_claim::lean_pcs::open` proves a claim `f(P) = v` on a table `f ∈ K^{2^n}` (`n = d + 6`) with leanPCS's WHIR
(rate `1/2`; this section was written for the previous PCS, leanVM `c445e3d5`'s WHIR, whose view is the same in
form). Index `i = x + 2^d s`: `x ∈ [0, 2^d)` the **in-lane** index, `s ∈ [0, 64)` the **lane**; a
point `p ∈ E^n` is `(p^in, p^lane)`, coordinate `b` for bit `b`. Lane `s` is the polynomial
`L_s(Y) = Σ_x f(x, s) X_x(Y)` in the novel basis `X_x = Π_{b ∈ x} Ŵ_b` of the PCS's NTT (`Ŵ_b` the normalized
subspace polynomial of `span(1, Y, ..., Y^{b−1})` in `K`'s polynomial basis), encoded at the `2^{d+1}` points
`y_π ∈ K` (`π`'s bits as `K`'s). The opening (PCS claim version 1's, whose Rust is removed; leanPCS's,
`lean_pcs_verifier::verify`, takes `γ_P = 1` and `γ_z = ε`, its first challenge, with the same view) is,
with `C = {P, z_1, ..., z_m}` the claim and the out-of-domain points (`m = 1` in `pcs_claim`, `2` in the EIP draft),
`λ` the first challenge and `W = Σ_{c ∈ C} γ_c eq(c, ·)` (`γ_P = λ`, `γ_{z_k}` fixed):

- **(V1)** the commitment's answers `f(z_k)` and the claim's value `v`;
- **(V2)** level 0's sumcheck: six round polynomials `S_i(Y) = Σ_{u_{>i} ∈ {0,1}} F(α_{<i}, Y, u_{>i})` of
  `F(u) = Σ_c γ_c eq(c^lane, u) φ_c(u)`, `φ_c(u) = f(c^in, u)` (multilinear in the lane coordinates `u`), folding lane
  bits `0, ..., 5` with challenges `α_1, ..., α_6`;
- **(V3)** level 0's rows at the query positions `Q` (`q_0 = |Q|`: 287..289 on leanPCS at `n = 24 .. 28`, 222..225 on the previous PCS): row `π` is
  `(L_s(y_π))_{s < 64}`;
- **(V4)** everything else: a function of `f_1 = Σ_s eq(α, s) L_s` (a polynomial over `E`, `f`'s lanes folded) and of
  the coins (including level 0's seventh round polynomial, on `f_1`'s first variable, sent before `f_1`'s root). The next commitment encodes `f_1`; its out-of-domain answer, its sumchecks (whose weights glue the
  previous claims at `α` and the query positions), its rows, the later levels and the final polynomial are computed
  from `f_1`, the positions and the challenges (`verify_whir`'s levels `≥ 1`);
- **(V5)** level 0's Merkle data: its root and the sibling hashes of the opened rows.

(V1)–(V3) are `K`-linear in `f` for fixed coins; (V4) is a function of `f_1` (itself linear in `f`) and the coins,
with the later levels' Merkle data and the grinding nonce. Write `V(f)` for (V1)–(V3) and `f_1`; the proof makes all
of them vanish, so (V4) follows.

Unmasked, each of them leaks: (V3) is `64 · q_0` linear forms of the data, (V2) partial evaluations of the data at
public points (section 5), (V1) and (V4) more.

## 2. The masked layout

For data `D ∈ K^{2^{n−2}}` the masked table `f ∈ K^{2^n}` has two more variables:

- **`h`**, bit `d − 1`, the top in-lane bit. The data lies at `h = 1`; the half `h = 0` is random. Write each lane
  `L_s = A_s + Ŵ_{d−1} · B_s`, `A_s` its `h = 0` half and `B_s` its `h = 1` half (`X_{x + 2^{d−1}} = Ŵ_{d−1} X_x`).
- **`a`**, bit `d`, lane bit `0`: **the first variable WHIR folds**. The data lies at `a = 0`; the lanes `a = 1` are
  random (both halves).

So the data's word `j = x' + 2^{d−1} u` (`x' < 2^{d−1}`, `u < 32`) sits at in-lane index `x' + 2^{d−1}` of lane
`2u`, and every other word of `f` is uniform in `K`. A claim `D(p) = v` becomes `f(P) = v` at `P = (p_{<d−1}, 1, 0,
p_{≥ d−1})`: `eq(P, ·)` vanishes off the data. Index the lanes `u = (a, u_B)`, `u_B ∈ {0,1}^5`, and write
`α = (α_1, α_B)`.

## 3. The theorem

**Theorem 1** (one opening per commitment, the claim point and the data fixed independently of the mask). Let `D, D'`
be data with `D(p) = D'(p)`. Except for coins in a set `Bad` (below), the views
`V(embed(D) + R)` and `V(embed(D') + R)`, `R` uniform on the random part, are identically distributed. With (V5) in
the random-permutation model, the whole openings are within `ε_Bad + ε_ROM` of each other.

**Lemma 2 (coupling).** If for `δ = D' − D` there is `ρ` on the random part with `V(embed(δ) + ρ) = 0`, then
`V(embed(D') + R) = V(embed(D) + R')` with `R' = R + ρ`, and `R ↦ R + ρ` preserves the uniform distribution. ∎

So Theorem 1 is the following construction of `ρ` for every `δ` with `δ(p) = 0`. Write `Δ = embed(δ) + ρ`, `A_u`,
`B_u` its halves (`B_{(0, u_B)} = δ_{u_B}` fixed, `B_{(1, u_B)} =: S_{u_B}` free, every `A_u` free), and
`c_u = eq(α, u) = eq(α_1, a) eq(α_B, u_B)`. The conditions `V(Δ) = 0` are:

- **(f₁)** `f_1 = Σ_u c_u L_u = 0`: its `h = 1` half, `Σ_u c_u B_u = 0`, and its `h = 0` half, `Σ_u c_u A_u = 0`;
- **(rows)** `A_u(y_π) + Ŵ_{d−1}(y_π) B_u(y_π) = 0` for every lane `u` and `π ∈ Q`;
- **(sum)** `S_1 = ... = S_6 = 0` and the answers `Δ(z_k) = 0`.

A sufficient form of (sum). The sum over the remaining lane bits of `eq(c^lane, ·) φ_c` on round `i`'s line is
`Σ_{u_{>i}} eq(c^lane, (α_{<i}, Y, u_{>i})) φ_c(α_{<i}, Y, u_{>i}) = eq(c^lane_{<i}, α_{<i}) eq(c^lane_i, Y)
φ_c(α_{<i}, Y, c^lane_{>i})` (`φ_c` multilinear), so (sum) holds when

- **(P)** `φ_P(α_{<i}, Y, P^lane_{>i}) = 0` for all `Y` and `i = 1..6`, and
- **(Z)** `φ_{z_k}(α_{<i}, Y, z^lane_{k,>i}) = 0` for all `Y`, `i`, `k`: then also `Δ(z_k) = φ_{z_k}(z_k^lane) = 0`.

Line `i` meets line `i + 1` at `(α_{≤ i}, c^lane_{>i})`, and `φ_c` is linear on a line, so (P) and (Z) are conditions
at the points `R^c_j = (α_{≤ j}, c^lane_{>j})`, `j = 0..6` (`R^c_0 = c^lane`, `R^c_6 = α`), given that each line has
two distinct points (`α_i ≠ c^lane_i`).

### Lemma 3 (the construction)

**Stage 1: `f_1`'s data half, and (P).** `Σ_u c_u B_u = 0` reads
`α_1 Σ_{u_B} eq(α_B, u_B) S_{u_B} = (1 + α_1) Σ_{u_B} eq(α_B, u_B) δ_{u_B}` coefficientwise: each coefficient is an
`E`-value to write as a `K`-combination of the 32 weights `eq(α_B, u_B)`. When they span `E` over `K` (N1), take three
that form a `K`-basis and solve each coefficient in their lanes (a `3 × 3` system over `K`). The solutions form
`S^0 + N'_α ⊗ K^{2^{d−1}}`, `N'_α = {ν ∈ K^32 : Σ ν_{u_B} eq(α_B, u_B) = 0}` (dimension 29).

For (P): since `P^lane = (0, p^lane)` and `P^h = 1`, `φ_P(a, u_B) = (1 + a) δ(u_B, P^in) + a σ(u_B)` with
`σ(u_B) = S_{u_B}(P^{x'})` (the `h = 1` half read at `P`'s in-lane point). On line 1, `φ_P(Y, P_B) = Y σ(P_B)` (as
`δ(p) = 0`); on lines `i ≥ 2`, `φ_P = (1 + α_1) δ + α_1 σ` at `(α_B^{<i−1}, Y, P_B^{>i−1})`. So (P) asks
`σ = T := ((1 + α_1)/α_1) δ(·, P^in)` at `R'_j = (α_{B,≤ j}, P_{B,>j})`, `j = 0..5` — and `R'_5 = α_B` holds already:
stage 1's equation read at `P^{x'}` is `σ(α_B) = T(α_B)`. **This is why `a` is folded first**: the line that would
otherwise end at a point other than `α` (section 5) ends at `α_B` (the leak of section 5 is shown for `m = 1`).

Adding `ν ⊗ H` (`ν ∈ N'_α`, `H ∈ K^{2^{d−1}}`) moves `σ` by `ν · H(P^{x'})`. When `H ↦ H(P^{x'})` is onto `E` (N2),
these moves span `N'_α ⊗ E`, which is the annihilator of `{eq(φ^t(α_B), ·)}_{t < 3}` in `E^32` (Lemma 4c). So the five
values `σ(R'_0..R'_4)` can be set to anything when `eq(R'_0..R'_4, ·)` are independent modulo `eq(φ^t(α_B), ·)` (N3).

**Stage 2: the rows, and `f_1`'s random half.** With every `B_u` fixed, each row condition prescribes
`A_u(y_π) = t_{u,π} := Ŵ_{d−1}(y_π) B_u(y_π)` at the `|Q| ≤ 2^{d−1}` distinct points. For all lanes but three whose
weights `c_u` are a `K`-basis of `E`, take `A_u` the interpolant (degree `< |Q|`, a `K`-system the same for every
lane); for the three, solve `Σ_u c_u A_u = 0` coefficientwise. The three meet their row conditions too: `Σ_u c_u
t_{u,π} = Ŵ_{d−1}(y_π) Σ_u c_u B_u(y_π) = 0` by stage 1, evaluation at `y_π ∈ K` commuting with `K`-coordinates.
The solutions are `A^0 + N_α ⊗ G_Q`, `N_α = {ν ∈ K^64 : Σ ν_u c_u = 0}` (dimension 61), `G_Q` the polynomials of
degree `< 2^{d−1}` vanishing on `Q`. They leave `σ` alone (`P^h = 1`).

**Stage 3: (Z).** Adding `ν ⊗ G` (`ν ∈ N_α`, `G ∈ G_Q`) keeps stages 1–2 and moves `φ_{z_k}` by
`ν · (1 + z_k^h) G(z_k^{x'})`. When `G ↦ (G(z_k^{x'}))_k` is onto `E^m` from `G_Q` (N4), these moves span `(N_α ⊗
E)^m`, and `N_α ⊗ E` is the annihilator of `{eq(φ^t(α), ·)}_{t<3}`. (Z) asks `φ_{z_k}(R^{z_k}_j) = 0` for
`j = 0..5`, `R^{z_k}_6 = α` holding by (f₁) (`Σ_u c_u φ_c(u) = f_1(c^in)`). So stage 3 succeeds when, for each `k`,
`eq(R^{z_k}_0..R^{z_k}_5, ·)` are independent modulo `eq(φ^t(α), ·)` (N5). ∎

### Lemma 4 (the tools)

**(a) `K`-surjectivity.** Let `e_1, ..., e_m ∈ E^N`. The `K`-linear map `K^N → E^m`, `x ↦ (Σ_n x_n e_k(n))_k`, is
onto if the `3m` vectors `φ^t(e_k)` are linearly independent over `E`. *Proof*: otherwise some nonzero `θ ∈ E^m` has
`Σ_k Tr(θ_k e_k(n)) = Σ_{k,t} φ^t(θ_k) φ^t(e_k(n)) = 0` for all `n`. ∎ For `e_k = eq(w_k, ·)`, `φ^t(e_k) =
eq(φ^t(w_k), ·)`.

**(b) Separation.** `eq(p_1, ·), ..., eq(p_M, ·)` (points of `E^D`) are independent if for each `i` there is a
product `F_i(t) = Π_{b ∈ B_i} (t_b − κ_b)` over distinct coordinates `B_i`, one value `κ_b` each, with
`F_i(p_i) ≠ 0` and `F_i(p_j) = 0` for `j ≠ i` (each `p_j` has `p_{j,b} = κ_b` at some `b ∈ B_i`; one factor serves
several `j` only when they agree at that coordinate). *Proof*: `F_i` is multilinear, so `F_i(p) = Σ_x F_i(x) eq(p, x)`; a relation `Σ_j r_j eq(p_j, ·) = 0` paired
with `F_i` gives `r_i F_i(p_i) = 0`. ∎

**(c) Annihilators.** If `{w(u)}_u ⊂ E` spans `E` over `K` and the three vectors `φ^t(w) ∈ E^U` are independent, then
`N = {ν ∈ K^U : Σ ν_u w(u) = 0}` has `N ⊗ E = {ℓ ∈ E^U : Σ_u ℓ_u φ^t(w(u)) = 0, t < 3}`. *Proof*: `⊆` by applying
`φ^t` to `ν`'s relation; both sides have dimension `|U| − 3`. ∎

### The bad set

The construction needs (N1)–(N5). Each follows from Lemma 4 under conditions on single coordinates:

- **(N1)** the weights `eq(α_B, ·)`, and so `c_u`, span `E` over `K`: by (a) and (b), when two coordinates of `α_B`
  lie outside `K`.
- **(N3)** the eight points `R'_0, ..., R'_4, α_B, φ(α_B), φ^2(α_B)` of `E^5`: the products of (b) use, for `R'_j`,
  the coordinates `j` (killing `R'_{<j}`), `j + 1` (killing `R'_{>j}` and `α_B`) and two more for the conjugates;
  for `α_B` coordinate 5 and two others; for `φ^t(α_B)` coordinates 1, 2, 3. They need `α_{B,b} ∉ K` for each `b`
  used against a conjugate, `α_{B,b} ≠ φ^t(P_{B,b})` and `P_{B,b} ≠ φ^t(α_{B,b})`.
- **(N5)** the nine points `R^z_0..R^z_5, α, φ(α), φ^2(α)` of `E^6`, the same way: `α_b ∉ K`, `z^lane_b ∉
  {φ^t(α_b)}`.
- **(N2)** `H ↦ H(P^{x'})` onto `E`: by (a) and (b), two coordinates of `P^{x'}` outside `K`.
- **(N4)** (sizes: `|Q| + 2 ≤ 2^{d−1}`, `2^r > |Q| + 1`, and `d − 1 − r ≥ 3m − 1` high bits for the separation below:
  `n ≥ 20` at `m = 2`, `r = 8`) split `G`'s index into `r` low and `d − 1 − r` high bits, and take `G = U ⊗ V` (coefficients
  `u_{j_lo} v_{j_hi}`): `G = U · V'(Ŵ_r, ...)` (`X_{j_lo + 2^r j_hi} = X_{j_lo} X_{2^r j_hi}`), so `G ∈ G_Q` when
  `U ∈ G_Q` has degree `< 2^r`, and `G(w) = U(w_lo) V(w_hi)`. One `U` with `U(z_{k,lo}) ≠ 0` for all `k` exists
  unless `eq(z_{k,lo}, ·)` lies in the span of the `|Q|` evaluation vectors `(X_j(y_π))_j` (a proper subspace of
  `E^{2^r}`); some linear form vanishing on that span is a nonzero multilinear polynomial in `z_{k,lo}` of degree
  `≤ r`, so this has probability `≤ m r / |E|` for each fixed `Q` (`z` comes from the root, `Q` later from fresh
  random-oracle outputs, so they are independent). Then `V ↦ (V(z_{k,hi}))_k` onto `E^m` by (a) and (b): `3m`
  conjugate points pairwise distinct in `3m − 1` coordinates. Also `z_k^h ≠ 1`.

With `α` uniform (the opening's challenges, drawn after the claim and the commitment) and `z` uniform (random oracle
on the root), each condition `x ∉ K` fails with probability `2^{−128}` and each `x ≠ φ^t(y)` with `3 · 2^{−192}` for
`y` fixed before `x`. Requiring all of `α`'s and `z`'s coordinates outside `K` (`(6 + n m) · 2^{−128}`), the few hundred
distinctness conditions and (N4)'s `m r / |E|` keeps `ε_Bad` below about **`2^{−122}`** for `m ≤ 2` and `n ≤ 30`, given
the claim point's own condition (N2), which section 6 bounds for the membership points.

### (V5), Merkle in the random-permutation model

The repository's model is Keccak-f[1600] as a random permutation. A row (64 words, 512 bytes) is absorbed in four
blocks, so what must be unpredictable is each unopened row's first block (17 words, 17 of its lanes).

**The hybrid.** Replace the `2^{d+1}` leaf hashes by independent uniform strings (the rows are pairwise distinct
except with negligible probability), build the tree on them, draw `Q` from the resulting root through the transcript,
and program the permutation at the opened rows. The real and hybrid openings differ only if the distinguisher queries
the permutation on an unopened row's first block. In the hybrid the coins are fresh, and Lemma 2's coupling applies
(the prefixes agree, so the coins agree by induction).

**The first block is uniform given the view.** Fix `π ∉ Q` and a shift `τ ∈ K^{17}` of row `π`'s first block. Lemma
3's construction with the query set `Q ∪ {π}` (stage 2 prescribing `0` at `Q` and `τ` at `π` for the block's lanes,
`|Q| + 2 ≤ 2^{d−1}`; stage 3's `G` vanishing on `Q ∪ {π}`, `2^r > |Q| + 1`), with stage 2's three basis lanes chosen
among the 47 lanes outside the block (their weights span `E` over `K` except with negligible probability), and with
`δ = 0`, gives a mask difference `ρ_τ` with `V(ρ_τ) = 0` that moves the block by `τ`. The mask being uniform, the
block is uniform on `K^{17}` given the view: 1,088 bits. So the hybrid fails with probability at most
`Q_H · 2^{d+1} · 2^{−1088}`, plus the permutation's collisions.

## 4. Statistical zero knowledge of an application

Theorem 1 is for one opening per commitment (`pcs_claim::open_batch` on several claims would show `k |Q|` rows and
`k` folds `f_1`: not covered; an application must never open `W` or `T` twice), with the claim point fixed before the
opening's coins.

**Under Fiat–Shamir the claim point depends on the commitment**: on its root and on its out-of-domain answers
`A = (f(z_k))_k`, which are linear in the mask. So the theorems are used **conditioned on the answers**:

- Lemma 2's coupling `R ↦ R + ρ` keeps the answers (`V(δ + ρ) = 0` includes them), so it is a bijection between
  `{R ∈ M : embed(D) + R has answers A}` and the same set for `D'`; the views agree given `A`, for every `A`.
- `R ↦ (R(z_k))_k` is onto `E^m` on `M` (stage 3's moves, with `δ = 0`, set the answers to anything and nothing else
  of the view), so `A` is uniform and independent of `D` and, given `A`, `R` is uniform on an affine subspace of `M`.
- The root: the hybrid of (V5) replaces the leaf hashes by uniform strings, so the root is uniform and independent of
  the table.

**The simulator** for an application that commits its witness tables in these layouts and reveals, besides openings,
only scalars it proves uniform itself: for each commitment it samples a uniform root (hybrid) and uniform answers,
derives the challenges and the claim points from the transcript, samples the revealed scalars, computes each claim's
value, and runs the honest opening on any table with that value and those answers (e.g. zero data but for three
words, the mask drawn uniformly given the answers). Theorem 1 (or 5) per table, conditioned on the answers, the
tables' masks independent of the application's randomness, gives the distance `Σ_tables (ε_Bad + ε_ROM) +
ε_application`. Statistical needs true randomness for the masks (not a KDF).

## 5. What does not work

- **`a` folded last** (shown for `m = 1`; with two out-of-domain points the two `z`-terms span every quadratic, and
  the leak is not proven). Then rounds 1–5 read `φ_P` on lines inside the data lanes, where no random value reaches the
  claim (`P^a = 0`): `S_i(1 + z_i)`, a multiple of `δ(α_{<i}, 1 + z_i, P_{>i}, P^in)`, is revealed for `i ≤ 5` —
  five partial evaluations of the data per opening.
- **The limbs instead of `a` (for `T`).** `T`'s four `K`-limbs of an `E`-coefficient, read with fixed weights
  `(1, Y, Y^2, Y^3)`, have a one-dimensional kernel `(s, s, 0, s)`, invisible to every claim. As the partner of the
  first folded variable it fails: the claim reads two limb bits, so two rounds read `φ_P` on limb lines while the
  kernel adds one function `σ`; the second round's slope, or (limb bit last) the endpoint `α`, adds a condition `σ`
  cannot meet. One `E`-value of `T`'s data leaks per opening. A kernel cannot replace the half `h` either: a row shows
  the four limb lanes separately, and the kernel moves them along one direction.
- **Without `h`.** Rows show each data lane at `|Q|` points; only randomness inside the lane, invisible to the claim
  (a coordinate `0` or `1`), masks them: half the lane.
- **Without `a`.** `f_1`'s data half then has no free part (the `h` half sits in the other coefficients), and the
  claim's term in (V2) has no partner.

## 6. The membership protocol

*Superseded for `T` by §9 and [`membership/V5Z.md`](membership/V5Z.md): `T` in the kernel layout with partner lanes
is `2^28` (within WHIR's configured stacks), not `2^30`. Kept for the record.*

The tables holding witness data are `W` and `T`; the circuit's table is public.

| table | now | masked | WHIR |
|---|---|---|---|
| `W` (the cells) | `2^24` | `2^26` | configured (`n ≤ 28`) |
| `T` (`q`, `x h`) | `2^28` | `2^30` | **not**: leanVM's tables and certified lists stop at `2^28` |

- **Claims and the contract.** Each claim gains two coordinates (`1` at `h`, `0` at `a`): 48 more bytes of claim,
  which the contract builds and hashes; calldata and the PIOP are unchanged.
- **The PIOP's randomness.** The random rows stay (they make `X`, `C`, `V + Y` at `t` uniform). The answers of `W` and
  `T` are part of each opening's view, which Theorem 1 makes independent of the data given the claim's value, so the
  slack words and the blinding `b_0, b_1` are no longer needed for zero knowledge (`b_2` stays, for completeness).
- **Cost** (the superseded protocol on the previous PCS). One commitment and one opening of random words, 8 threads of h3 (version 1's `examples/open_timing.rs`, removed): `2^24`
  0.11 s, `2^26` 0.34 s, `2^28` 1.27 s (4.5 GiB). Masking `W` adds about 0.25 s. `T` today commits 40 of its 64 lanes (limb 3 and
  `x h`'s second digit are empty, `protocol.rs`), which a mask fills, so its encoding grows about 6×; at `2^30` its
  commitment and opening would take about 5 s (8 threads) and 8 GiB of words plus 16 GiB of codeword if kept, against
  1.01 s and 6.0 GiB for the whole prover then. The limits were version 1's 28 variables and the verifier's
  configured stacks (leanPCS's are `2^16 .. 2^32`, `pcs_claim::lean_pcs::MAX_VARIABLES`); WHIR's soundness at `n = 26` and `30` is not computed here.
- **Within `2^28`.** Splitting `T` into four tables of `2^26` (by kind and digit) fits WHIR, but the verifier then
  needs each table's value: `q`'s two digits `A_0(t)`, `A_1(t)` separately, one `E`-value the PIOP does not mask
  (the digit split of `q` is unique), plus three commitments and three claims (about 24,000 more gas).
- **The claim points (N2).** `W`'s and `T`'s claim points have in-lane coordinates that are rational functions of the
  uniform `t` (`domain.rs`'s univariate points) and `ρ`; each lies in `K` for at most a few `2^{64}` values of `t`
  out of `2^{192}`.

## 7. The check in code

`crates/pcs_claim/src/mask.rs` builds the layout (`embed`, `embed_point`, `data_index`); its tests:

1. `a_plain_opening_shows_section_1s_view`: a real opening of a masked table (`2^18` words) verifies, and the
   verifier's replay shows rows `(L_s(y_π))_s` at the queried positions (lane `s` at row word `63 − s`) and round
   polynomials `S_1 .. S_6` equal to section 1's formula at the replayed coins.
2. `the_construction_cancels_the_view` (`2^18`, one and two out-of-domain points) and
   `the_construction_cancels_the_view_at_w_size` (`2^26`, ignored by default, 31 s on h3): for fresh coins and a
   random data difference with `δ(p) = 0`, Lemma 3's construction (`cancel`) keeps the data and gives
   `V(embed(δ) + ρ) = 0`: `f_1 = 0`, every row at the queries zero by the PCS's own encoder (`encoded_rows`), the six
   round polynomials of the claim's and each answer's part zero, the answers and the claim zero.
3. `without_partner_lanes_round_1_leaks`: with data in every lane, round 1 at `Y = 1 + z^lane_1` differs between two
   data with the same claim value and does not move with the masks (section 5).

## 8. Remaining

Built since: the membership protocol in these layouts, v5z ([`membership/V5Z.md`](membership/V5Z.md): `W` in this
section's layout, `T` in section 9's at `2^28`, sparse masks), and its Lean zero knowledge over plain WHIR (on the
previous PCS; not yet adapted to leanPCS, [`membership/V5Z160.md`](membership/V5Z160.md) §9). Left:

- Several openings of one commitment (Lemma 3 for `k` folds).
- An end-to-end test of the inventory: a prover hook fixing the coins, and the whole streams of `embed(D) + R` and
  `embed(D') + R + ρ` compared but for level 0's Merkle data (the tests check (V2) by the document's formula, checked
  against the prover on one table).
- **A cheaper variant** (written before v5z, which took its sparse masks and the limb kernel, section 9): the random
  region need only contain the construction's corrections, so the masks can be sparse (about 256 low coefficients a lane, about ten nonzero partner lanes, all-zero lanes skipped by
  the commitment); and for `T` the limb kernel, with the limbs as in-lane bits and generic limb weights `(1, a, b,
  ab)`, can mask the rows in place of `h`. `T` split into `T_q` and `T_P` (`2^28` each) then fits WHIR, at one more
  commitment, claim and revealed value (39,848 gas with one out-of-domain answer); the prover is estimated at about
  1.5× today's.

## 9. The kernel layout (for `T`)

The masked layout of §2 spends two Boolean coordinates (`h`, `a`) on a table: four times its size. A table whose
claim reads some bits with **fixed weights** has free room already: the words a claim cannot see. `T`'s two limb bits
are such bits (a coefficient's `K`-limbs read as an element of `E`), so `T` needs only `a` (`2^27 → 2^28`).
`crates/pcs_claim/src/mask.rs` checks the construction below on real WHIR encodings (section 9.5).

### 9.1 The layout

A table of `n` variables, `d = n − 6` in-lane bits, with **three fixed bits**: the in-lane bits `d − 2`, `d − 1`
(`f = (f_0, f_1)`) and lane bit `0` (`B`, the first variable WHIR folds). Every claim point has the same constants
`p* = (p_0, p_1, p_B)` there. For a lane group `g` (lane bits `1..5`) and in-lane position `x''` (bits `0..d−3`) the
eight **slots** `(f, B)` are read with the weights `w(f, B) = e_P(f) e_B(B)`, `e_P = eq((p_0, p_1), ·) ∈ E^4`,
`e_B = eq(p_B, ·)`. The masks:

  `N = {k ∈ K^8 : Σ_{f,B} w(f, B) k(f, B) = 0}` (dimension 5 when `w` spans `E` over `K`),

and a masked table is `D + R` with `R(g, x'', ·) ∈ N` for every `g, x''`, uniform on a fixed subspace `M` of such
masks (below). Every claim with the constants `p*` reads `D` alone. Two instances:

- **`T` in v5z** (`p_B = 0`, partner lanes): the limb bits in-lane with weights `Y^2`, `Y`, data at `B = a = 0` in the
  slots `(0,0), (1,0), (0,1)`. Then `N` = (a multiple of `κ` on the `a = 0` slots) ⊕ (the `a = 1` slots, free).
  `mask::tests::the_partner_kernel_layout_cancels_the_view{,_at_t_size}` (`2^20`, `2^28`).
- **Three generic constants** (`p_B ∉ K`, no partner lanes): the same construction with `B` a data bit;
  `the_kernel_layout_cancels_the_view{,_at_t_size}` (`2^20`, `2^27`). Not usable for `T`: its third fixed bit would
  have to be the digit, and `q`'s digits must then be read apart, which one claim does not do (`V5Z.md`).

**The constants' conditions** (checked once, `the_layout_constants_meet_k3a`):

- **(C1)** `e_P`'s four entries span `E` over `K`: one `K`-relation `κ ∈ K^4`, `⟨e_P, κ⟩ = 0`.
- **(C2) = (K3a)** for each value of `X(y) = (1, Ŵ_{d−2}(y), Ŵ_{d−1}(y), Ŵ_{d−2} Ŵ_{d−1}(y))` on the encoding domain
  (eight values), `e_P, φ(e_P), φ²(e_P), X(y)` are independent over `E`; equivalently `⟨X(y), κ⟩ ≠ 0`. With `T`'s
  limb weights in the order `(Y, Y^2)` it fails; `(Y^2, Y)` meets it (`limb_basis_search`).

### 9.2 The theorem

**Theorem 5** (one opening, the claim point with the constants `p*` and fixed independently of the mask). For data
`D, D'` with `D(P) = D'(P)`, except for coins in a set `Bad'`, `V(D + R)` and `V(D' + R)` are identically distributed;
with (V5) in the random-permutation model, the openings are within `ε_Bad' + ε_ROM`.

As for Theorem 1, Lemma 2 reduces it to a mask difference `ρ ∈ M` with `V(δ + ρ) = 0` for every `δ` with
`δ(P) = 0` (`V`: (V1)–(V3) and `f_1`).

### 9.3 Lemma 6 (the construction)

Split `N = N_κ ⊕ N'`: `N_κ` is spanned by `k*_B` = `κ` on lane `B`'s four slots, zero on the other's; `N'` is any
complement (dimension 3). Write `Π(k) = Σ_B eq(α_1, B) k(·, B) ∈ E^4` (`α_1` folds `B`), `c'_g = eq(α_{2..6}, g)`,
`c_u = eq(α, u)`.

- **`N_κ` is invisible to the claim's whole sumcheck**: a point whose in-lane fixed coordinates are `p*`'s reads a
  mask through `Σ_f e_P(f) k(f, B) = κ`-multiple `· ⟨e_P, κ⟩ = 0`, whatever its lane coordinates. So `N_κ` plays
  Lemma 3's half `h = 0` (`A`), and `N'` its partner half `S`.
- `a·k*_B` in lane `(B, g)` adds `a(y) ⟨X(y), κ⟩` to the lane's row at `y` and `c_u a κ` to `f_1`.

**Stage 1 (`N'`; `f_1` modulo `E κ`, then (P)).** Writing `Π̄ = Π mod E κ`, take three groups `G_b` whose `c'_g` are a
`K`-basis of `E` (N1) and solve, at every `x''`, `Σ_{g ∈ G_b} c'_g Π̄(k_g) = −Π̄(f_1(x''))`: nine `K`-equations in nine
unknowns, invertible when `Π̄(N')` spans `E^4/Eκ` over `E` (**(K2')**: a `3 × 3` determinant over `E`, a polynomial of
degree `≤ 3` in `α_1`, nonzero at the constants: `≤ 3/|E|`). Then (P): the claim's points `R_1 .. R_5` (`R_0` is the
claim, zero as `δ(P) = 0` and masks are invisible; `R_6 = α` reads `f_1(P^in) = ⟨e_P ⊗ eq(P^{x''}), f_1⟩`, zero once
`f_1 ∈ E κ`). Moves: `N'`-masks in a group `g ∉ G_b` compensated in `G_b` modulo `E κ`, times `H` with
`H(P^{x''}) = e` arbitrary (N2). With `z^1, z^2, z^3` the images `Π̄(n'_i)` (an `E`-basis of `E^4/Eκ` by (K2')), a move
is neutral iff its coefficients `x_{·,i}` lie in `N'_α` (the `K`-relations of the `c'_g`), and its effect on the
claim's lines is `(Σ_i μ_i x_{g,i})_g`, `μ_i = ⟨e_P, z^i⟩` (well defined modulo `κ`, as `⟨e_P, κ⟩ = 0`; not all zero, as `⟨e_P, ·⟩` is a nonzero form on
`E^4/Eκ`). So the moves span `N'_α ⊗ E`, the
annihilator of `eq(φ^t(α_{2..6}), ·)` (Lemma 4c), and (P) is solvable under **(N3)** verbatim.

**Stage 2 (`N_κ`; every row, and `f_1`'s `κ`-part).** Now `f_1(x'') = φ(x'') κ`. For all lanes but three whose `c_u`
are a `K`-basis of `E`: `a_u` the interpolant (degree `< 2^r`, `2^r > |Q| + 1`) of `−row_u(y_π) / ⟨X(y_π), κ⟩`
((C2)). For the three: `Σ c_u a_u(x'') = −φ(x'') − Σ_{others} c_u a_u(x'')` coefficientwise. They meet their rows:
`Σ_u c_u row_u(y) = ⟨X(y), f_1(y)⟩ = 0` with the other rows zero and `row_u ∈ K`. `N_κ` leaves (P) alone.

**Stage 3 (`N_κ ⊗ G`; the answers).** Lemma 3's stage 3 verbatim with `ν ∈ N_α ⊂ K^64` (lanes), the mask
`ν_u G(x'') k*_{B(u)}`, `G ∈ G_Q`, the factor `⟨e_{z}, κ⟩` (`e_z = eq(z^f, ·)`) in place of `1 + z^h`: nonzero unless
`z^f` lies on a curve (`≤ 2/|E|`), and (N4), (N5) verbatim (`x''` has `d − 2` bits). It keeps `f_1` (`ν ∈ N_α`), the
rows (`G` vanishes on `Q`) and (P) (`N_κ` invisible). ∎

**The bad set** `Bad'`: Lemma 3's (N1)–(N5) (with `d − 2` in place of `d − 1`), (K2') (`≤ 3/|E|`), `⟨e_z, κ⟩ ≠ 0`
(`2m/|E|`), and for three generic constants `α_1 ∉ {φ^t(p_B)}`: about `2^{-122}` as for Theorem 1.

### 9.4 (V5) and the masks a prover draws

*The deployed layouts are pruned (the top of this note, [`night/mmask.md`](night/mmask.md) §3): ten partner groups,
the other partner lanes and `T`'s data-free `a = 0` lanes zero, `W`'s `h = 0` halves short. There `T`'s first sponge
block holds one masked lane and the Merkle hybrid starts at the second block; what follows is the full layout's
argument.*

(V5) as for Theorem 1: Lemma 6 with `δ = 0` and an extra query `π` whose first block (17 lanes) is set to `τ` (stage 2
interpolates any row values in its lanes; its three basis lanes and `G_b` lie outside the block), so each unopened
row's first block is uniform given the view.

`M` need only contain the constructions' masks, for every coin: **dense in four fixed groups** (0–3; three of them
are a `K`-basis for `c'_g` except with probability `≤ 2^{-127}`, and three of their lanes for `c_u`), and at in-lane
positions `< 2^{r+3}` elsewhere for **one** out-of-domain answer (`2^11` at `|Q| ≤ 254`, `2^12` at leanPCS's 289; as deployed: `pcs_claim`'s
commitment carries one answer, v5z's `layout::mask_run`), `< 2^{r+5}` for **two** (the EIP draft's): stage 1's `H` on
three positions `< 64`, stage 2 below `2^r`, stage 3's `U ⊗ V` with `V` on the high bits (N4) needs: three bits
suffice for `m = 1` out-of-domain point, five for `m = 2`. So a prover draws about `5 · 4 · 2^{d−2}` words plus
`5 · 28 · 2^{r+3}` (one answer): for `T` at `2^28`, about 21 M words, and `a = 1` lanes outside the four groups are
almost all zero. The test asserts `ρ ∈ M` (`check_kernel_cancellation_at`: `2^{r+3}` at one answer, `2^{r+5}` at
two).

### 9.5 The checks in code

`crates/pcs_claim/src/mask.rs`: `cancel_kernel` is Lemma 6's three stages; `check_kernel_cancellation_at` checks, for
random coins and `δ` with `δ(P) = 0`, that `ρ` lies in `N` at every `(g, x'')`, that `f_1 = 0`, every opened row is
zero by the PCS's encoder, the six round polynomials of the claim's and each answer's part are zero, and the claim
and the answers are zero; with one and two out-of-domain points, at `2^20`, `2^27` (generic) and `2^28` (`T`'s
partner layout). `the_layout_constants_meet_k3a` checks (C2) at every in-lane size leanPCS commits, `d = 10 .. 26`
(`2^16` to `2^32` words).
