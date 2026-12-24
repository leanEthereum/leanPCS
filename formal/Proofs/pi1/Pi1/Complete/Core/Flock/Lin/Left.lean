-- New here: `LinInit` from the rows' values on each block.
module

public import Pi1.Complete.Core.Flock.Lin.Sums

/-!
# `LinInit` from the rows on each block

The lincheck's sum `linSum (columnMarginal α e) (zFold z eqOuter)` is, by the marginal's rows (`sum_marginal`) and
`zFold`'s entries (`zFold_getD`), the row weights against each block's row values of `A₀`, `B₀` and the identity,
plus `α³` times the constant column's bit. When every block's rows read the words of `A`, `B` (`RowsAt`: row `s`'s
`A₀` columns' bits sum to bit `s` of the block of `A`, the same for `B₀`, and the constant column's bit is one), this
is `blockSum A + α blockSum B + α² blockSum z + α³`, the right side of `LinInit` (`lowAt_hatOf`): **`linInit_of_rows`**.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Finset UniSound

/-- Bit `c` of a block (`2^11` words) of `z`: bit `c mod 64` of word `2^11 o + c / 64`. -/
def zBit (z : Array UInt64) (o c : ℕ) : E := bitE z[2048 * o + c / 64]! (c % 64)

/-- **The rows read `A` and `B` on every block**: row `s`'s `A₀` (`B₀`) columns' bits sum to bit `s` of `A`'s
(`B`'s) block, and the constant column (`64`) is one. -/
def RowsAt (z A B : Array UInt64) (κ : ℕ) : Prop :=
  ∀ o < 2 ^ κ, (∀ s < 2 ^ 17, ((rowA s).map (zBit z o)).sum = zBit A o s ∧ ((rowB s).map (zBit z o)).sum = zBit B o s) ∧
    zBit z o 64 = 1

/-- A list's sum of a sum over the instances. -/
theorem list_sum_finset (L : List ℕ) (n : ℕ) (f : ℕ → ℕ → E) :
    (L.map fun c ↦ ∑ o ∈ range n, f o c).sum = ∑ o ∈ range n, (L.map (f o)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem powE_two (a : E) : Pi1.Sound.Code.powE a 2 = a * a := by
  simp [Pi1.Sound.Code.powE, Pi1.Sound.Code.powLoopE]

theorem powE_three (a : E) : Pi1.Sound.Code.powE a 3 = a * a * a := by
  simp [Pi1.Sound.Code.powE, Pi1.Sound.Code.powLoopE]
  ring

/-- Swapping the row weights' sum and the instances' sum. -/
theorem swap_sums (κ : ℕ) (e eqO : Array E) (a : ℕ → ℕ → E) :
    ∑ s ∈ range (2 ^ 17), e.getD s 0 * ∑ o ∈ range (2 ^ κ), eqO.getD o 0 * a o s =
      ∑ o ∈ range (2 ^ κ), eqO.getD o 0 * ∑ s ∈ range (2 ^ 17), e.getD s 0 * a o s := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **`LinInit` from the rows on each block.** -/
theorem linInit_of_rows (κ : ℕ) (z : Array UInt64) (h : RowsAt z (FlockBlock.abWords z).1 (FlockBlock.abWords z).2 κ) :
    LinInit κ z := by
  intro zSkip alpha chi hchi
  obtain ⟨A, hA⟩ : ∃ A, A = (FlockBlock.abWords z).1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (FlockBlock.abWords z).2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = rowWeights zSkip chi := ⟨_, rfl⟩
  obtain ⟨eqO, heq⟩ : ∃ q, q = eqTable (chiRest chi) := ⟨_, rfl⟩
  rw [← hA, ← hB] at h ⊢
  have hrest : (chiRest chi).length = κ := by
    unfold chiRest
    rw [List.length_drop, List.length_drop, hchi, show packing - 3 = 3 from rfl,
      show Keccak.logSize - packing = 11 from rfl]
    omega
  have heqO : eqO.size = 2 ^ κ := by rw [heq, eqTable_size, hrest]
  have hWc : ∀ c < 2 ^ 17, (zFold z eqO).getD c 0 = ∑ o ∈ range (2 ^ κ), eqO.getD o 0 * zBit z o c :=
    fun c hc ↦ by rw [zFold_getD z eqO c hc, heqO]; rfl
  rw [lowAt_hatOf κ zSkip chi hchi, lowAt_hatOf κ zSkip chi hchi, lowAt_hatOf κ zSkip chi hchi, powE_two,
    powE_three, ← he, ← heq]
  have hM : (columnMarginal alpha e).size = 2 ^ 17 := by rw [columnMarginal_eq, marginalN_size]; rfl
  unfold linSum
  rw [hM]
  have hsw : ∑ c ∈ range (2 ^ 17), (columnMarginal alpha e).getD c 0 * (zFold z eqO).getD c 0 =
      ∑ c ∈ range (2 ^ 17), (fun c ↦ (zFold z eqO).getD c 0) c * (marginalN (2 ^ 17) alpha e).getD c 0 :=
    Finset.sum_congr rfl fun c _ ↦ by rw [columnMarginal_eq, mul_comm]; rfl
  rw [hsw, sum_marginal alpha e (fun c ↦ (zFold z eqO).getD c 0)]
  have hrowA : ∀ s ∈ range (2 ^ 17), e[s]! * ((((rowA s).map fun c ↦ (zFold z eqO).getD c 0)).sum +
      alpha * (((rowB s).map fun c ↦ (zFold z eqO).getD c 0)).sum) =
      e.getD s 0 * ∑ o ∈ range (2 ^ κ), eqO.getD o 0 * zBit A o s +
        alpha * (e.getD s 0 * ∑ o ∈ range (2 ^ κ), eqO.getD o 0 * zBit B o s) := fun s hs ↦ by
    have hs' := Finset.mem_range.mp hs
    rw [List.map_congr_left fun c hc ↦ hWc c (rowA_lt s hs' c hc),
      List.map_congr_left fun c hc ↦ hWc c (rowB_lt s hs' c hc), list_sum_finset, list_sum_finset,
      Array.getElem!_eq_getD, Pi1.Flock.default_E]
    have eA : ∑ o ∈ range (2 ^ κ), ((rowA s).map fun c ↦ eqO.getD o 0 * zBit z o c).sum =
        ∑ o ∈ range (2 ^ κ), eqO.getD o 0 * zBit A o s := Finset.sum_congr rfl fun o ho ↦ by
      rw [List.sum_map_mul_left, ((h o (Finset.mem_range.mp ho)).1 s hs').1]
    have eB : ∑ o ∈ range (2 ^ κ), ((rowB s).map fun c ↦ eqO.getD o 0 * zBit z o c).sum =
        ∑ o ∈ range (2 ^ κ), eqO.getD o 0 * zBit B o s := Finset.sum_congr rfl fun o ho ↦ by
      rw [List.sum_map_mul_left, ((h o (Finset.mem_range.mp ho)).1 s hs').2]
    rw [eA, eB]
    ring
  have hz : ∑ c ∈ range (2 ^ 17), (fun c ↦ (zFold z eqO).getD c 0) c * e[c]! =
      ∑ s ∈ range (2 ^ 17), e.getD s 0 * ∑ o ∈ range (2 ^ κ), eqO.getD o 0 * zBit z o s :=
    Finset.sum_congr rfl fun c hc ↦ by
      dsimp only
      rw [hWc c (Finset.mem_range.mp hc), Array.getElem!_eq_getD, Pi1.Flock.default_E, mul_comm]
  have h64 : (zFold z eqO).getD 64 0 = 1 := by
    rw [hWc 64 (by norm_num), Finset.sum_congr rfl fun o ho ↦ by rw [(h o (Finset.mem_range.mp ho)).2, mul_one]]
    have := sum_cubeEq (chiRest chi)
    rw [hrest] at this
    rw [← this]
    refine Finset.sum_congr rfl fun o ho ↦ ?_
    rw [heq, eqTable_getD _ (by rw [hrest]; exact Finset.mem_range.mp ho), hrest]
  rw [Finset.sum_congr rfl hrowA, hz, h64, Finset.sum_add_distrib, ← Finset.mul_sum, swap_sums, swap_sums,
    swap_sums]
  unfold blockSum
  simp only [zBit]
  ring

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.linInit_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.linInit_of_rows
