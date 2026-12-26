/-
  LeanPcs.ToMathlib.List

  General `List` lemmas Mathlib does not state, one home for each, in Mathlib's namespace and naming.
-/

module

import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Tactic.ToDual
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Attr.Core
import Mathlib.Basic.IsEmpty.Defs

namespace List

public section

variable {α M : Type*}

/-! ## Entries -/

theorem getD_toArray (l : List α) (i : ℕ) (d : α) : l.toArray.getD i d = l.getD i d := by
  simp [Array.getD_eq_getD_getElem?, getD_eq_getElem?_getD]

theorem getD_mem {l : List α} {i : ℕ} {d : α} (h : i < l.length) : l.getD i d ∈ l := by
  rw [getD_eq_getElem _ _ h]; exact getElem_mem _

/-! ## Running maxima -/

/-- A running maximum bounds its start and every element. -/
theorem foldl_max_ge : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], _ => ⟨Nat.le_refl _, by simp⟩
  | y :: l, a => by
    obtain ⟨h1, h2⟩ := foldl_max_ge l (max a y)
    refine ⟨Nat.le_trans (Nat.le_max_left a y) h1, fun x hx ↦ ?_⟩
    rcases mem_cons.mp hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right a x) h1
    · exact h2 x hx

/-! ## Folds as sums and products -/

theorem foldl_mul_eq_mul_prod [Monoid M] (l : List M) (a : M) : l.foldl (· * ·) a = a * l.prod := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [foldl_cons, ih, prod_cons, mul_assoc]

theorem foldl_add_eq_add_sum [AddMonoid M] (l : List M) (a : M) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [foldl_cons, ih, sum_cons, add_assoc]

theorem foldl_add_eq_add_sum_map [AddMonoid M] (f : α → M) (l : List α) (a : M) :
    l.foldl (fun acc x ↦ acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [foldl_cons, ih, map_cons, sum_cons, add_assoc]

end

end List
