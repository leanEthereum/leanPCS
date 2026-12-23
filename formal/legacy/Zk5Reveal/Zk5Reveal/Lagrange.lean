-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-N; `docs/membership/V5Z_HIDING.md` §2, "The maps").
import Zk5Reveal.Reveal

/-!
# The Lagrange basis of an additive subgroup meets `LagrangeAt`

`V5Z_HIDING.md` §2: for `T' ⊂ K` an additive subgroup (characteristic 2) and `z ∉ K`, the Lagrange weight of
`y ∈ T'` at `z`,

  `L_y(z) = Π_{y' ∈ T', y' ≠ y} (z + y')/(y + y')`,

is `κ/(z + y)` with `κ = Z'(z)/c`, `Z'(z) = Π_{y ∈ T'} (z + y)` and `c = Π_{b ∈ T' \ 0} b` the same for every `y`
(`lagrangeW_mul`: `y' ↦ y + y'` maps `T' \ y` onto `T' \ 0`). As `1 ∈ T'`, `Z'(z + 1) = Z'(z)` (`vanish_add_one`), so
the same `κ` serves `s` and `s + 1`: the Lagrange basis meets `LagrangeAt` (`lagrangeAt_lagrangeW`), for any padding
points in `T'`.
-/

set_option linter.unusedSectionVars false

namespace Zk5Reveal

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [CharP K 2]

/-- A finite set of `K` closed under addition and holding `0`: an additive subgroup in characteristic 2. -/
structure AddClosed (D : Finset K) : Prop where
  zero : 0 ∈ D
  add : ∀ a ∈ D, ∀ b ∈ D, a + b ∈ D

/-- **The Lagrange weight** of `y ∈ D` at `z ∈ E`: `Π_{y' ∈ D, y' ≠ y} (z + y')/(y + y')`. -/
noncomputable def lagrangeW [DecidableEq K] (D : Finset K) (y : K) (z : E) : E :=
  ∏ y' ∈ D.erase y, (z + algebraMap K E y') / algebraMap K E (y + y')

/-- The vanishing polynomial of `D` at `z`: `Π_{y ∈ D} (z + y)`. -/
noncomputable def vanish (D : Finset K) (z : E) : E := ∏ y ∈ D, (z + algebraMap K E y)

/-- The constant `Π_{b ∈ D, b ≠ 0} b`. -/
def lagConst [DecidableEq K] (D : Finset K) : K := ∏ b ∈ D.erase 0, b

theorem add_self_K (a : K) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- **`L_y(z) (z + y) = Z(z)/c`** for `y ∈ D`. -/
theorem lagrangeW_mul [DecidableEq K] {D : Finset K} (hD : AddClosed D) {y : K} (hy : y ∈ D) (z : E) :
    lagrangeW D y z * (z + algebraMap K E y) = vanish D z / algebraMap K E (lagConst D) := by
  have hden : ∏ y' ∈ D.erase y, (y + y') = lagConst D := by
    unfold lagConst
    refine Finset.prod_nbij' (fun y' ↦ y + y') (fun b ↦ y + b) ?_ ?_ ?_ ?_ ?_
    · intro y' hy'
      rw [Finset.mem_erase] at hy' ⊢
      refine ⟨fun h ↦ hy'.1 ?_, hD.add _ hy _ hy'.2⟩
      have : y + y' + y = y := by rw [h, zero_add]
      rw [add_comm y y', add_assoc, add_self_K, add_zero] at this
      exact this
    · intro b hb
      rw [Finset.mem_erase] at hb ⊢
      refine ⟨fun h ↦ hb.1 ?_, hD.add _ hy _ hb.2⟩
      have : y + (y + b) = y + y := by rw [h]
      rwa [← add_assoc, add_self_K, zero_add] at this
    · intro y' _; rw [← add_assoc, add_self_K, zero_add]
    · intro b _; rw [← add_assoc, add_self_K, zero_add]
    · intro y' _; rfl
  unfold lagrangeW vanish
  rw [Finset.prod_div_distrib, ← map_prod, hden, div_mul_eq_mul_div, ← Finset.prod_erase_mul _ _ hy]

/-- **`Z(z + 1) = Z(z)`** when `1 ∈ D`. -/
theorem vanish_add_one {D : Finset K} (hD : AddClosed D) (h1 : (1 : K) ∈ D) (z : E) :
    vanish D (z + 1) = vanish D z := by
  unfold vanish
  refine Finset.prod_nbij' (fun y ↦ 1 + y) (fun y ↦ 1 + y) ?_ ?_ ?_ ?_ ?_
  · intro y hy; exact hD.add _ h1 _ hy
  · intro y hy; exact hD.add _ h1 _ hy
  · intro y _; rw [← add_assoc, add_self_K, zero_add]
  · intro y _; rw [← add_assoc, add_self_K, zero_add]
  · intro y _
    simp only [map_add, map_one]
    ring

theorem vanish_ne_zero {D : Finset K} {z : E} (hz : z ∉ Set.range (algebraMap K E)) : vanish D z ≠ 0 := by
  unfold vanish
  rw [Finset.prod_ne_zero_iff]
  intro y _ h0
  exact hz ⟨-y, by rw [map_neg]; linear_combination -h0⟩

theorem lagConst_ne_zero [DecidableEq K] (D : Finset K) : lagConst D ≠ 0 := by
  unfold lagConst
  rw [Finset.prod_ne_zero_iff]
  intro b hb
  exact (Finset.mem_erase.1 hb).1

/-- **The Lagrange basis of an additive subgroup `D ∋ 1` meets `LagrangeAt`** at any `s ∉ K`, for padding points in
`D`, with `κ = Z(s)/c`. -/
theorem lagrangeAt_lagrangeW [DecidableEq K] {ι : Type*} {D : Finset K} (hD : AddClosed D) (h1 : (1 : K) ∈ D)
    {t : ι → K} (htD : ∀ i, t i ∈ D) {s : E} (hs : s ∉ Set.range (algebraMap K E)) :
    LagrangeAt (lagrangeW D) (vanish D s / algebraMap K E (lagConst D)) s t := by
  refine ⟨div_ne_zero (vanish_ne_zero hs)
    ((map_ne_zero_iff _ (algebraMap K E).injective).2 (lagConst_ne_zero D)), ?_⟩
  intro i p z hp hz
  have hpD : p ∈ D := by
    rcases hp with rfl | rfl
    · exact htD i
    · exact hD.add _ (htD i) _ h1
  rw [lagrangeW_mul hD hpD]
  rcases hz with rfl | rfl
  · rfl
  · rw [vanish_add_one hD h1]

end Zk5Reveal
