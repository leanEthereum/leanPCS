<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# v5z: the pole condition on the half domain

**Status.** Written for v5z's placement of a row's cells. v5c (deployed as v5d) shifts the copy slot and gives the
copy round's terms other owners; the same condition with those owners holds on the membership circuit and
`Index::new` asserts it ([`V5Z.md`](V5Z.md) §0, [`../night/mgas.md`](../night/mgas.md) §2.1).

v5z is [`V5.md`](V5.md)'s half-domain membership proof with the gate and the pins merged into the quotient by the
fixed constant `Y^3 = Y + 1 ∈ E \ K`, as in [`V3.md`](V3.md) §2:

  `Z' q = h D_u D_v + ũ S_u D_v + ṽ S_v D_u + Y^3 [ (Z'/Z_{P'}) (ũ + v) D_v + Z_{R'+1} G ]`,  `Σ_{T'} h = 0`.

This note derives the errors' part `B(α)` of `Σ_{T'} h`, states a condition on the wiring under which `B ≡ 0`
forces every gate and pin error to zero, proves it, and checks it on the real circuit (`crates/membership/quotient/src/half.rs`).
**Result: `membership()` meets the condition in the superseded protocol's layout, in v5z's padding layout and in `V5.md` §6's
variant. No change to the circuit is needed.**

## 1. The errors' part `B(α)`

Notation: `n = 2^24` cells, `T' = span(β_0 .. β_22)`, `R' = span(β_1 .. β_22)`, `γ = β_23`, `β_0 = 1`. Cell
`c = 4r + role` (roles `X, Y, C, V`) has the **label** `ℓ(c) = point(c >> 1) + (c & 1) γ` (`half::label`). `ℓ` is a bijection of the cells onto `span(β_0 .. β_23)`. With
`y_r = point(2r) ∈ R'`:

  `ℓ(X_r) = y_r`,  `ℓ(Y_r) = y_r + γ`,  `ℓ(C_r) = y_r + 1`,  `ℓ(V_r) = y_r + 1 + γ`.

So `ũ(y)` is the value at the cell labelled `y` and `ṽ(y)` the value at the cell labelled `y + γ`, and `σ_u(y)`,
`σ_v(y)` are the labels of those cells' successors. For a cell `c` let

  `D(c) = (α + ℓ(c))(α + ℓ(σc))`,  so `D_u(y) = D(ℓ⁻¹ y)`, `D_v(y) = D(ℓ⁻¹(y + γ))`,  `S/D = 1/(α + ℓ(c)) + 1/(α + ℓ(σc))`.

The pins are the anchors' `C` cells `p_k = 4k + 2` (`k < 11`), `ũ`-positions at `ℓ(p_k) = y_k + 1 ∈ R' + 1`, and
`P' = {ℓ(p_k)}`.

**On `T'`.** `Z'` vanishes there. When `α` is not a label, `D_u D_v ≠ 0` on `T'`, and the identity forces

  `h(y) = Σ_{c ∈ {ℓ⁻¹y, ℓ⁻¹(y+γ)}} w(c) [1/(α+ℓ(c)) + 1/(α+ℓ(σc))] + Y^3 [ (Z'/Z_{P'})(y)(ũ(y)+v(y)) / D_u(y) + Z_{R'+1}(y) G(y) / (D_u D_v)(y) ]`.

Two factors are constant on `T'`:

- `Z_{R'}` is `F_2`-linear (a subspace polynomial), so `Z_{R'+1}(y) = Z_{R'}(y) + Z_{R'}(1)`. It is `0` on `R' + 1`,
  and on `R'` it equals `c_R := Z_{R'}(1)`, which is nonzero because `1 ∉ R'`.
- `(Z'/Z_{P'})(y) = Π_{t ∈ T' \ P'} (y + t)`. It is `0` on `T' \ P'`, and at `ℓ(p_k)` it equals
  `κ_k := Π_{t ∈ T' \ P'} (ℓ(p_k) + t)`, which is nonzero.

Each cell is exactly one position, so summing over `T'` gives

  `Σ_{T'} h = A(α) + Y^3 B(α)`,
  `A(α) = Σ_c (w(c) + w(σ⁻¹c)) / (α + ℓ(c))`,
  **`B(α) = Σ_r ε_r / (D(X_r) D(Y_r)) + Σ_k π_k / D(p_k)`**,
  `ε_r = c_R · G(y_r)`, `π_k = κ_k · (w(p_k) + v(ℓ(p_k)))`,

where `G(y_r) = Y + V + C + X C` is row `r`'s gate error, over all `2^22` rows. Here `ε_r = 0` iff row `r`'s gate holds,
and `π_k = 0` iff pin `k` holds.

**Merging by `Y^3`.** The witness (the extracted `ũ, ṽ`), the labels and `v` are in `K`, so `A, B ∈ K(α)`. `1` and
`Y^3` are `K`-independent, so they are `K(α)`-independent in `E(α) = E ⊗_K K(α)`. Hence `A + Y^3 B = 0` iff
`A = 0` (the copies, `V3.md` §2) and `B = 0`.

If not, `F = A + Y^3 B ≠ 0` is a proper fraction over the denominator `Π_ℓ (α + ℓ)^{k_ℓ}`. Here `k_ℓ = 2` only at
the `d` double-pole labels of §2, and `A`'s poles are simple. So `F(α) = 0` for fewer than `n + d` values of `α`.
With `α` a label (`n` values) this gives **`≤ (2n + d)/|E|`**: `d = 639,867` in v5z's layout, so about
`2^-167.0`.

## 2. Partial fractions and the residue equations

**Owned edges.** The edge of a cell `c` is `c → σc`.

- Row `r`'s term owns the edges of `X_r` and `Y_r`.
- Pin `k`'s term owns the edge of `p_k`.
- No term owns the edges of `C` and `V` cells, except the pins (`half::owner`).

A term `t`'s denominator is `Π_{x ∈ M_t} (α + ℓ(x))`, where `M_t` is the multiset of its edges' ends. At a cell
`x`, the two edges `in(x) = σ⁻¹x → x` and `out(x) = x → σx` end there; at a fixed point they are one edge. So
`t` has a pole at `ℓ(x)` of multiplicity

  `μ_t(x) = [t owns in(x)] + [t owns out(x)] ∈ {0, 1, 2}`.

At most two terms have a pole at `ℓ(x)`. If one of them has `μ = 2`, it is the only one. (A gate's four ends
`X, σX, Y, σY` never have three equal.)

**Principal parts.** Let `g_{t,x} = Π (α + ℓ(x'))⁻¹` over `M_t` with `x` removed `μ_t(x)` times. Since `ℓ` is
injective, `g_{t,x}` is regular at `ℓ(x)`, and `ρ_{t,x} := g_{t,x}(ℓ(x)) ≠ 0`. The principal part of
`1/Π_{M_t}` at `ℓ(x)` is:

- if `μ = 1`: `ρ_{t,x} / (α + ℓ(x))`;
- if `μ = 2`: `ρ_{t,x} / (α + ℓ(x))^2 + ρ_{t,x} τ_{t,x} / (α + ℓ(x))`, with `τ_{t,x} = Σ_{x'} 1/(ℓ(x) + ℓ(x'))`
  over the same reduced multiset (`g'/g = Σ 1/(α + ℓ(x'))` in characteristic 2).

For example, a gate whose four ends are distinct, with labels `a_1 .. a_4`, has `ρ_{r,x_i} = Π_{j ≠ i} (a_i + a_j)⁻¹`.
A pin has `ρ = (ℓ(p) + ℓ(σp))⁻¹` at both ends.

**The equations.** Every term is a proper fraction, and partial fractions in `K(α)` are unique. So **`B ≡ 0` iff, at
every cell `x`**, with `s` the owner of `in(x)` and `t` the owner of `out(x)` (writing `ε` for a pin's `π` too):

- (R1) if `s ≠ t` are both owned: `ε_s ρ_{s,x} + ε_t ρ_{t,x} = 0`;
- (R1′) if only `t` (or only `s`) is owned: `ε_t ρ_{t,x} = 0`;
- (R2) if `s = t` (a double pole: a fixed `X` or `Y` cell, or `σX_r = Y_r`, or `σY_r = X_r`): `ε_t ρ_{t,x} = 0`
  at order 2. The order-1 equation `ε_t ρ_{t,x} τ_{t,x} = 0` then follows.

There is no equation where neither edge is owned. `d` is the number of cells under (R2) (`half::double_poles`).

## 3. The condition and the proof

**Peeling.** Start with `Z = ∅`. Repeat: if at some cell `x` exactly one term outside `Z` owns `in(x)` or `out(x)`,
add that term to `Z`.

**(P5z):** the peeling ends with every term in `Z`.

**Theorem.** Under (P5z), `B ≡ 0` forces `ε_r = 0` for every row and `π_k = 0` for every pin. Since `c_R` and `κ_k`
are nonzero, every gate holds on `R'` and every pin holds.

*Proof.* By induction along the peeling, every `t ∈ Z` has `ε_t = 0`. Suppose `t` is added at the cell `x`. Every
other term with a pole at `ℓ(x)` is in `Z`, so the equation of order `μ_t(x)` at `x` (R1, R1′ or R2) reduces to
`ε_t ρ_{t,x} = 0`. Since `ρ_{t,x} ≠ 0`, `ε_t = 0`. ∎

**Corollary (by cycles).** Let `H` be the graph whose nodes are the cycles of `σ` and the terms, with a term joined
to the cycle of each edge it owns. Call a component **seeded** if one of its cycles has an unowned edge, or has a
cell whose in- and out-edges have the same owner. Then (P5z) holds iff every component of `H` that holds a term is
seeded.

*Proof.* (⇐) Suppose some edge `e_0` of a cycle `x_0 → x_1 → … → x_0` is unowned or owned by a term in `Z`. Then
at `x_1` only the owner of `e_1` can be outside `Z`, so it enters `Z`. By induction every owner on the cycle
enters `Z`. A seed starts this walk: an unowned edge directly, a same-owner cell through the peeling step at that
cell. A term in `Z` then starts the walk on every cycle of its edges, so connectivity reaches the whole component.
(⇒) In an unseeded component, every cell of its cycles has two owned edges with two different owners, all in the
component. The peeling step never applies there while those terms are outside `Z`, so they stay out. ∎

**Remarks.**

- The condition depends on `σ` alone. Of the labels it uses only that they are distinct, and of `α` only that it
  is not a label.
- An unseeded component need not break soundness, since its equations may still be independent. But the smallest
  one does break it. Take two rows `r, s` with `X_r ↔ X_s` and `Y_r ↔ Y_s` (two 2-cycles). Their terms have the
  same denominator, so `ε_r = ε_s` cancels in `B` for every `α` (`half::tests::a_closed_pair_of_rows_cancels`).
- Against the superseded protocol's condition (`PROTOCOL.md`, "The pole lemma"): a gate's error now sits on two edges, `X`'s and `Y`'s,
  so `Y` cells are no longer free cells. In return, a term forced to zero through one edge opens the other edge's
  cycle to the walk.

## 4. The membership circuit

**Why (P5z) holds, by the structure:**

- No term owns a `V` cell's edge, and every row's output cycle holds its `V` cell, so **every output cycle is
  seeded**.
- Every row reading a row's output at `X` or `Y` is joined to a seeded cycle:
  - χ rows `(b, a, c)` at `X`;
  - XOR rows `(0, a, b)` and packing rows `(3, b, acc)` at `Y`;
  - input rows, whose cells are all on their own output cycle.
- The **zero cycle** holds the `X` edge of every XOR row, so it is in a seeded component. So are the rows that read
  only constants at `X` and `Y`, since their `X` edges are on that cycle: the NOT rows `(0, 1, a)`, the anchors,
  and, in the superseded protocol's layout, the idle rows `(0, 0, 0)`.
- The **one** cycle holds the NOT rows' `Y` edges and the one-anchor's pin. The **three** cycle holds the packing
  rows' `X` edges and the three-anchor's pin. Word `k`'s pin is on the last packing row's output cycle, and the
  zero-anchor's pin is on the zero cycle.
- **v5z's padding rows** (every row from `used_rows = 3,878,615` on: 315,689 rows, the random rows' places
  included) have their `X` and `Y` cells as fixed points. Each is a double pole (R2), resolved at once.

The anchors of `1` and `3` read their constant twice, to give the superseded protocol's argument a free cell on those cycles.
(P5z) does not need this, and it does no harm.

**Evaluated** (`half::tests::membership_errors_have_their_own_poles_on_the_half_domain`, AMD EPYC 9575F, under 1 s; `peel` and
`seeded` agree):

| layout | terms (rows + pins) | forced to zero | double-pole labels `d` | unseeded terms |
|---|---|---|---|---|
| the superseded protocol's (idle rows on the zero cycle, 16 random rows) | 4,194,304 + 11 | all | 324,183 | 0 |
| **v5z: padding rows of four fixed points** (`half::padded_sigma`) | 4,194,304 + 11 | all | 639,867 | 0 |
| `V5.md` §6: padding rows with `Y ↔ V` swapped | 4,194,304 + 11 | all | 324,178 | 0 |

So no fix is needed: the pinned cells, the merge and the degrees stay as designed.

## 5. The check in code (`crates/membership/quotient/src/half.rs`)

| item | what it does |
|---|---|
| `label`, `label_index` | the labels |
| `owner`, `edges` | the terms' owned edges |
| `peel` | the peeling: the evaluated check (P5z), linear in the cells |
| `seeded` | the corollary by union–find, an independent computation |
| `double_poles` | `d` |
| `padded_sigma` | v5z's padding layout of a circuit |
| `errors_part` | `B(α)` over `K`, which tests the derivation numerically |

The tests:

- the labels are a bijection, with a row's cells at `y, y+γ, y+1, y+1+γ`;
- on a small circuit, in both layouts, random errors give `B(α) ≠ 0`;
- the closed pair of rows is rejected by both checks, and its equal errors give `B ≡ 0`;
- on `membership()`, all three layouts pass, and random errors give `B(α) ≠ 0`.

v5z's `Index::new` asserts it (`v5z::circuit::pole_condition_holds`, `half::peel(&sigma).complete()`).

**In Lean**: (P5z) is proved of the deployed circuit by its structure (`formal/Kc5Circuit/Kc5Circuit/Pole.lean`,
`Kc5Deployed.p5z_deployed`) and evaluated (`lake exe membership-p5z-check`).
