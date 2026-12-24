-- New here: `Q_W` the sum of its parts (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Part

/-!
# `Q_W`, the sum of its parts

`sumParts parts count` adds the parts' coefficients (`sumParts_getD`); it holds and fits when every part holds and
has no coefficient from `count` on (**`sumParts_ok`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Membership.Completeness.Honest (getD_ofFn)

theorem parts_foldl_max_ge (parts : List Quot) : ∀ (m : ℕ), m ≤ parts.foldl (fun m q ↦ max m q.novel.size) m := by
  induction parts with
  | nil => intro m; exact le_rfl
  | cons q l ih => intro m; exact (le_max_left _ _).trans (ih _)

theorem size_le_foldl_max : ∀ (parts : List Quot) (m : ℕ), ∀ q ∈ parts,
    q.novel.size ≤ parts.foldl (fun m q ↦ max m q.novel.size) m
  | [], _, q, hq => by simp at hq
  | p :: l, m, q, hq => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact (le_max_right _ _).trans (parts_foldl_max_ge l _)
    · exact size_le_foldl_max l _ q hq'

theorem foldl_getD_zero (i : ℕ) : ∀ (parts : List Quot), (∀ q ∈ parts, q.novel.getD i 0 = 0) → ∀ acc : E,
    parts.foldl (fun acc q ↦ acc + q.novel.getD i 0) acc = acc
  | [], _, acc => rfl
  | q :: l, h, acc => by
    rw [List.foldl_cons, h q (by simp), add_zero]
    exact foldl_getD_zero i l (fun q' hq' ↦ h q' (by simp [hq'])) acc

/-- **The sum's coefficients** are the parts' sums, at every index. -/
theorem sumParts_getD (parts : List Quot) (count i : ℕ) :
    (sumParts parts count).novel.getD i 0 = parts.foldl (fun acc q ↦ acc + q.novel.getD i 0) 0 := by
  unfold sumParts
  simp only
  by_cases hi : i < parts.foldl (fun m q ↦ max m q.novel.size) 0
  · rw [getD_ofFn _ hi]
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [Array.size_ofFn]; omega), Option.getD_none,
      foldl_getD_zero i parts (fun q hq ↦ by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none
          (by have := size_le_foldl_max parts 0 q hq; omega), Option.getD_none]) 0]

/-- **`Q_W` holds and fits** when every part holds and has no coefficient from `count` on. -/
theorem sumParts_ok (parts : List Quot) (count : ℕ)
    (h : ∀ q ∈ parts, q.holds = true ∧ ∀ i, count ≤ i → q.novel.getD i 0 = 0) :
    (sumParts parts count).holds = true ∧ (sumParts parts count).fits = true := by
  have hholds : (sumParts parts count).holds = true := by
    unfold sumParts
    simp only [List.all_eq_true]
    exact fun q hq ↦ (h q hq).1
  refine ⟨hholds, ?_⟩
  unfold Quot.fits
  rw [hholds]
  simp only [↓reduceIte, List.all_eq_true, List.mem_range', beq_iff_eq]
  rintro i ⟨k, -, rfl⟩
  have hc : (sumParts parts count).count = count := rfl
  rw [hc, sumParts_getD, foldl_getD_zero _ parts (fun q hq ↦ (h q hq).2 _ (by omega)) 0]

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.sumParts_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.sumParts_ok

/-- info: 'Pi1.Complete.Core.Quot.sumParts_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.sumParts_getD
