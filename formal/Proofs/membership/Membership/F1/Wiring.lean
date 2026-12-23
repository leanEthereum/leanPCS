-- Ported from formal/legacy/V5zCore/V5zCore/Kc5.lean: leanVM module style, namespaces `V5zCore.Kc5`, `Kc5` as `Membership.F1`, declarations unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP0; `docs/membership/V5Z_POLES.md`, `docs/membership/V5Z.md` §1, §3). The
-- cells, roles and gate follow `formal/Kc3/Protocol.lean`.
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# `Kc5`: the half domain's wiring, the terms, ownership and the pole condition (P5z)

Abstract over a field `K` (the labels and the extracted witness are `K`-valued, `V5Z_POLES.md` §1); `E` enters only
through the merge by `Y³` (`MergeY3`).

* **Cells** `Row × Fin 4`, roles `0 = X`, `1 = Y`, `2 = C`, `3 = V` (as `Kc3`); the gate `v + y + c + x c`.
  **v5c** (`docs/night/mgas.md`): `X = ũ(y)`, `Y = ṽ(y)`, `C = ṽ(y + 1)`, `V = ũ(y + 1)` (the copy slot at `y` pairs
  `ũ(y)` with `ṽ(y + 1)`: a row's `X` and `C`).
* **The wiring** (`Wiring Row`): the permutation `σ` of the cells and the eleven anchor rows, pin `k` the `V` cell of
  anchor `k` (a `ũ`-position on `R' + 1`).
* **Terms** (`Term Row = Row ⊕ Fin 11`): a row's gate error, a pin's error. **Ownership** (`Owns`): the edge of cell
  `c` is `c → σ c`; row `r` owns the edges of `(r, X)` and `(r, C)`, pin `k` the edge of its cell. A term has a
  **pole at cell `x`** (`PoleAt`) when it owns `in(x)` (the edge of `σ⁻¹ x`) or `out(x)` (the edge of `x`).
* **The peeling** (`Peeled`, `V5Z_POLES.md` §3): the least set of terms closed under "`t` has a pole at some `x`
  where every other term with a pole at `x` is peeled". **(P5z)** (`P5z`): every term is peeled. (The peeling loop
  of `half::peel` ends with exactly the peeled terms.)
* **The errors' part** `B(α) = Σ_t ε_t / Π_{owned edges c} (α + ℓ c)(α + ℓ σc)` (`errorsPart`) and **the copy part**
  `A(α) = Σ_c (w c + w (σ⁻¹ c)) / (α + ℓ c)` (`copyPart`), in `RatFunc K`.
* **The half domain** (`Params`): the rows' points `R' ⊂ K`, `γ`, the labels `ℓ(r, X) = y_r`, `ℓ(r, Y) = y_r + γ`,
  `ℓ(r, C) = y_r + 1 + γ`, `ℓ(r, V) = y_r + 1` (`half::label`), distinct; `T' = R' ∪ (R' + 1)` sums polynomials of
  degree `≤ |T'| − 2` to zero.

The statements WP-J1 and WP-J2 prove: `MergeY3`, `LinearCopyResidues`, `ErrorsZero`.
-/

open Polynomial

namespace Membership.F1

/-- **The gate** `V + Y + C + X·C` of a row's cells (`Kc3.gate`). -/
def gate {R : Type*} [CommRing R] (x y c v : R) : R := v + y + c + x * c

/-- The pins: the anchor rows `0 … 10`. -/
abbrev pinCount : ℕ := 11

/-- A cell: a row and a role (`0 = X`, `1 = Y`, `2 = C`, `3 = V`). -/
abbrev Cell (Row : Type*) : Type _ := Row × Fin 4

/-- **A term** of the errors' part: row `r`'s gate error (`Sum.inl r`) or pin `k`'s error (`Sum.inr k`). -/
abbrev Term (Row : Type*) : Type _ := Row ⊕ Fin pinCount

/-- **The wiring**: the permutation of the cells and the anchor rows. -/
structure Wiring (Row : Type*) where
  σ : Equiv.Perm (Cell Row)
  pins : Fin pinCount ↪ Row

namespace Wiring

variable {Row : Type*} (W : Wiring Row)

/-- Pin `k`'s cell: the `V` cell of anchor `k`. -/
def pinCell (k : Fin pinCount) : Cell Row := (W.pins k, 3)

/-- **Ownership** (`half::owner`): row `r` owns the edges of its `X` and `C` cells, pin `k` the edge of its cell. -/
def Owns : Term Row → Cell Row → Prop
  | .inl r, c => c = (r, 0) ∨ c = (r, 2)
  | .inr k, c => c = W.pinCell k

/-- **Term `t` has a pole at cell `x`**: it owns `in(x)`, the edge `σ⁻¹ x → x`, or `out(x)`, the edge `x → σ x`. -/
def PoleAt (t : Term Row) (x : Cell Row) : Prop := W.Owns t (W.σ.symm x) ∨ W.Owns t x

/-- **The peeling** (`V5Z_POLES.md` §3): `t` is peeled when it has a pole at a cell where every other term with a
pole there is peeled. -/
inductive Peeled : Term Row → Prop
  | step (t : Term Row) (x : Cell Row) (hx : W.PoleAt t x)
      (hothers : ∀ t', W.PoleAt t' x → t' ≠ t → Peeled t') : Peeled t

/-- **(P5z)**: the peeling reaches every term. -/
def P5z : Prop := ∀ t, W.Peeled t

variable {K : Type*} [Field K] [Fintype Row] [DecidableEq Row]

/-- `(X + ℓ c)(X + ℓ σc)`: the denominator of cell `c`'s edge. -/
noncomputable def edgeDen (ℓ : Cell Row → K) (c : Cell Row) : K[X] := (X + C (ℓ c)) * (X + C (ℓ (W.σ c)))

/-- A term's denominator: the product of its owned edges' denominators. -/
noncomputable def termDen (ℓ : Cell Row → K) : Term Row → K[X]
  | .inl r => W.edgeDen ℓ (r, 0) * W.edgeDen ℓ (r, 2)
  | .inr k => W.edgeDen ℓ (W.pinCell k)

/-- **The errors' part** `B(α) = Σ_t ε_t / termDen t` (`V5Z_POLES.md` §1, the constants `c_R`, `κ_k` folded into
`ε`). -/
noncomputable def errorsPart (ℓ : Cell Row → K) (ε : Term Row → K) : RatFunc K :=
  ∑ t, algebraMap K[X] (RatFunc K) (C (ε t)) / algebraMap K[X] (RatFunc K) (W.termDen ℓ t)

/-- **The copy part** `A(α) = Σ_c (w c + w (σ⁻¹ c)) / (α + ℓ c)` (`V3.md` §2; residues in `K`). -/
noncomputable def copyPart (ℓ : Cell Row → K) (w : Cell Row → K) : RatFunc K :=
  ∑ c, algebraMap K[X] (RatFunc K) (C (w c + w (W.σ.symm c))) / algebraMap K[X] (RatFunc K) (X + C (ℓ c))

/-- **The pole theorem** (`V5Z_POLES.md` §3; WP-J2): under (P5z), with distinct labels, `B ≡ 0` forces every error
to zero. -/
def ErrorsZero (ℓ : Cell Row → K) : Prop :=
  Function.Injective ℓ → W.P5z → ∀ ε : Term Row → K, W.errorsPart ℓ ε = 0 → ∀ t, ε t = 0

/-- **The linear copy argument's residues** (`V3.md` §2; WP-J1): with distinct labels, `A ≡ 0` iff the values are
constant on `σ`'s cycles. -/
def LinearCopyResidues (ℓ : Cell Row → K) : Prop :=
  Function.Injective ℓ → ∀ w : Cell Row → K, W.copyPart ℓ w = 0 ↔ ∀ c, w (W.σ c) = w c

end Wiring

/-- **The merge by `θ ∉ K`** (`V5Z_POLES.md` §1, "Merging by `Y³`"; WP-J1), on cleared numerators: `a + θ b = 0`
over `E` with `a, b` over `K` forces `a = b = 0`. -/
def MergeY3 (K E : Type*) [Field K] [Field E] [Algebra K E] : Prop :=
  ∀ θ : E, θ ∉ Set.range (algebraMap K E) → ∀ a b : K[X],
    a.map (algebraMap K E) + C θ * b.map (algebraMap K E) = 0 → a = 0 ∧ b = 0

/-! ## The half domain -/

/-- The label of a cell on the half domain (`half::label`, v5c): `y`, `y + γ`, `y + 1 + γ`, `y + 1` for `X, Y, C, V`
(`ũ(y)`, `ṽ(y)`, `ṽ(y + 1)`, `ũ(y + 1)`: a `ṽ`-cell carries `γ`). -/
def label {K : Type*} [Field K] {R' : Finset K} (γ : K) (c : Cell R') : K :=
  c.1.1 + (if c.2 = 2 ∨ c.2 = 3 then 1 else 0) + (if c.2 = 1 ∨ c.2 = 2 then γ else 0)

/-- **The half domain's parameters** (`V5Z.md` §1): the rows' points `R'` (`y_r = point(2r)`), `γ = β_23`, the
wiring on the cells `R' × Fin 4`, the labels distinct, and `T' = R' ∪ (R' + 1)` summing low-degree polynomials to
zero (`Cantor.sum_cells_eq_zero` on `T'`). -/
structure Params (K : Type*) [Field K] [DecidableEq K] where
  R' : Finset K
  γ : K
  wiring : Wiring R'
  hLabel : Function.Injective (label (R' := R') γ)
  hSum : ∀ p : K[X], p.natDegree + 2 ≤ 2 * R'.card → ∑ y ∈ R' ∪ R'.image (· + 1), p.eval y = 0

namespace Params

variable {K : Type*} [Field K] [DecidableEq K] (P : Params K)

/-- `T' = R' ∪ (R' + 1)`: the `ũ`-positions. -/
def T' : Finset K := P.R' ∪ P.R'.image (· + 1)

/-- The labels. -/
def ℓ : Cell P.R' → K := label P.γ

/-- The statement: the eleven pinned values. -/
abbrev Stmt (K : Type*) := Fin pinCount → K

/-- **The relation proved** (`Kc3.Params.Sat`): every gate, every copy, every pin. -/
def Sat (stmt : Stmt K) (w : Cell P.R' → K) : Prop :=
  (∀ r : P.R', gate (w (r, 0)) (w (r, 1)) (w (r, 2)) (w (r, 3)) = 0) ∧
    (∀ c, w (P.wiring.σ c) = w c) ∧ ∀ k, w (P.wiring.pinCell k) = stmt k

/-- **(P5z) of the parameters' wiring.** -/
def P5z : Prop := P.wiring.P5z

end Params

end Membership.F1

end
