-- Ported from b928045d:formal/legacy/Kc5Cantor/Kc5Cantor.lean: leanVM module style, namespaces `V5zCore.Kc5`, `Kc5` as `Membership.F1`, declarations unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-J3; `docs/membership/V5Z.md` §1): the half domain on a Cantor basis, from
-- `formal/Kc3/Cantor.lean`'s `sum_cells_eq_zero` and `formal/QuotientSecurity/Concrete.lean`'s
-- `CantorBasis.point_injective`.
module

public import Membership.F1.Rounds
public import Membership.F1.Instance
public import Base.Kc3.Cantor

@[expose] public section

/-!
# The half domain on a Cantor basis

`Params.ofCantor5 B m hm wiring`: on a Cantor basis `β₀ = 1, β₁, …` of `K` with `m + 2 ≤ N` vectors, the rows'
points `R' = span(β₁ … β_m)` (`cantorR'`), `γ = β_{m+1}`, the given wiring; `T' = R' ∪ (R' + 1) = span(β₀ … β_m)`
(`T'_eq`), so **`T'` sums low-degree polynomials to zero** (`Kc3.sum_cells_eq_zero`), and the labels are the points
of `span(β₀ … β_{m+1})` with distinct bits (`label_eq_point`), distinct (`CantorBasis.point_injective`). At the membership proof's
size (`m = 22`: `2^22` rows, `n' = 2^23`, `n = 2^24` cells) and `|E| = 2^192`, the rounds' error is at most
`2^-166` (`roundError_ofCantor5`).
-/

set_option linter.unusedSectionVars false

open Finset Polynomial
open scoped ENNReal

namespace Membership.F1

open Membership.F1 (Wiring Cell Params label pinCount)
open QuotientSecurity (CantorBasis)

variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2] {N : ℕ} (B : CantorBasis K N)

/-- The point of `(b, x)`: `b β₀ + Σ x_i β_{i+1}`. -/
theorem point_cons {m : ℕ} (b : Bool) (x : Fin m → Bool) :
    B.point (Fin.cons b x : Fin (m + 1) → Bool) =
      (if b then 1 else 0) + ∑ i : Fin m, if x i then B.β (i + 1) else 0 := by
  unfold CantorBasis.point
  rw [Fin.sum_univ_succ]
  simp [B.zero]

/-- The point of `(z, b)`: the point of `z` plus `b β_m`. -/
theorem point_snoc {m : ℕ} (z : Fin m → Bool) (b : Bool) :
    B.point (Fin.snoc z b : Fin (m + 1) → Bool) = B.point z + (if b then B.β m else 0) := by
  unfold CantorBasis.point
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem point_cons_eq {m : ℕ} (b : Bool) (x : Fin m → Bool) :
    B.point (Fin.cons b x : Fin (m + 1) → Bool) =
      B.point (Fin.cons false x : Fin (m + 1) → Bool) + (if b then 1 else 0) := by
  rw [point_cons, point_cons]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  exact add_comm _ _

theorem point_cons_true {m : ℕ} (x : Fin m → Bool) :
    B.point (Fin.cons true x : Fin (m + 1) → Bool) = B.point (Fin.cons false x : Fin (m + 1) → Bool) + 1 := by
  rw [point_cons, point_cons]
  simp [add_comm]

/-- **The rows' points** `R' = span(β₁ … β_m)`. -/
noncomputable def cantorR' (m : ℕ) : Finset K :=
  univ.image fun x : Fin m → Bool => B.point (Fin.cons false x : Fin (m + 1) → Bool)

theorem card_cantorR' {m : ℕ} (hm : m + 1 ≤ N) : (cantorR' B m).card = 2 ^ m := by
  rw [cantorR', card_image_of_injective _ fun a b h => Fin.cons_right_injective _ (B.point_injective hm h)]
  simp

/-- `T' = R' ∪ (R' + 1)` is `span(β₀ … β_m)`. -/
theorem T'_eq (m : ℕ) :
    cantorR' B m ∪ (cantorR' B m).image (· + 1) = univ.image (B.point : (Fin (m + 1) → Bool) → K) := by
  ext y
  simp only [mem_union, mem_image, mem_univ, true_and, cantorR']
  constructor
  · rintro (⟨x, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨Fin.cons true x, point_cons_true B x⟩
  · rintro ⟨z, rfl⟩
    rw [← Fin.cons_self_tail z]
    cases h : z 0
    · exact Or.inl ⟨Fin.tail z, rfl⟩
    · exact Or.inr ⟨_, ⟨Fin.tail z, rfl⟩, (point_cons_true B _).symm⟩

/-- A cell's bits: `(c ∈ {C, V}, x, c ∈ {Y, C})`. -/
def cellBits {m : ℕ} (x : Fin m → Bool) (c : Fin 4) : Fin (m + 2) → Bool :=
  Fin.snoc (Fin.cons (decide (c = 2 ∨ c = 3)) x : Fin (m + 1) → Bool) (decide (c = 1 ∨ c = 2))

/-- **A cell's label is the point of its bits.** -/
theorem label_eq_point {m : ℕ} (x : Fin m → Bool) (r : cantorR' B m)
    (hr : r.1 = B.point (Fin.cons false x : Fin (m + 1) → Bool)) (c : Fin 4) :
    label (R' := cantorR' B m) (B.β (m + 1)) (r, c) = B.point (cellBits x c) := by
  rw [cellBits, point_snoc, point_cons_eq, ← hr]
  simp only [label, decide_eq_true_eq]

theorem cellBits_injective {m : ℕ} {x x' : Fin m → Bool} {c c' : Fin 4}
    (h : cellBits x c = cellBits x' c') : x = x' ∧ c = c' := by
  have hx : x = x' := funext fun i => by
    have := congrFun h (Fin.castSucc (Fin.succ i))
    simp only [cellBits, Fin.snoc_castSucc, Fin.cons_succ] at this
    exact this
  refine ⟨hx, ?_⟩
  have h0 := congrFun h (Fin.castSucc 0)
  have hl := congrFun h (Fin.last _)
  simp only [cellBits, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero] at h0 hl
  fin_cases c <;> fin_cases c' <;> simp_all

/-- **The half domain on a Cantor basis**: rows `span(β₁ … β_m)`, `γ = β_{m+1}`, the given wiring. -/
noncomputable def Params.ofCantor5 (m : ℕ) (hm : m + 2 ≤ N) (wiring : Wiring (cantorR' B m)) : Params K where
  R' := cantorR' B m
  γ := B.β (m + 1)
  wiring := wiring
  hLabel := by
    rintro ⟨r, c⟩ ⟨r', c'⟩ h
    obtain ⟨x, -, hx⟩ := mem_image.mp r.2
    obtain ⟨x', -, hx'⟩ := mem_image.mp r'.2
    rw [label_eq_point B x r hx.symm c, label_eq_point B x' r' hx'.symm c'] at h
    obtain ⟨rfl, rfl⟩ := cellBits_injective (B.point_injective hm h)
    exact Prod.ext (Subtype.ext (hx.symm.trans hx')) rfl
  hSum := fun p hp => by
    rw [T'_eq, sum_image fun a _ b _ hab => B.point_injective (by omega) hab]
    refine Kc3.sum_cells_eq_zero B (by omega) p ?_
    rw [card_cantorR' B (by omega)] at hp
    rw [pow_succ]
    omega

theorem ofCantor5_card_R' (m : ℕ) (hm : m + 2 ≤ N) (wiring : Wiring (cantorR' B m)) :
    (Params.ofCantor5 B m hm wiring).R'.card = 2 ^ m :=
  card_cantorR' B (by omega)

variable {E : Type*} [Field E] [Algebra K E] [CharP E 2] [Fintype E] [DecidableEq E]

/-- **At the deployed size** (`2^22` rows on a Cantor basis, `|E| = 2^192`): the rounds' error is at most `2^-166`. -/
theorem roundError_ofCantor5 (hN : 24 ≤ N) (wiring : Wiring (cantorR' B 22)) (hq : Fintype.card E = 2 ^ 192) :
    roundError (Params.ofCantor5 B 22 hN wiring) E ≤ (2⁻¹ : ℝ≥0∞) ^ 166 :=
  roundError_deployed (P := Params.ofCantor5 B 22 hN wiring) (E := E) (hR := ofCantor5_card_R' B 22 hN wiring)
    (hq := hq)

end Membership.F1

/-- info: 'Membership.F1.Params.ofCantor5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Membership.F1.Params.ofCantor5

/-- info: 'Membership.F1.roundError_ofCantor5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Membership.F1.roundError_ofCantor5

end
