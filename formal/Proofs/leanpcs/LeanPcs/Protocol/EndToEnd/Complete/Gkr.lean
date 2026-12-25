/-
  LeanPcs.Protocol.EndToEnd.Complete.Gkr

  Cube points: the equality weight of two cube points, and the multilinear extension at a cube
  point.
-/

module

public import LeanPcs.Protocol.EndToEnd.Complete.Sumcheck
import LeanPcs.Protocol.Whir.Complete.Tables
import LeanPcs.ToMathlib.Finset
import LeanPcs.ToMathlib.List
public import LeanPcs.Protocol.EndToEnd.Claims
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# The equality weight and the extension at cube points

* `eqEval_boolPoint_boolPoint`: the equality weight `eq_eval` of two cube points (`boolPoint`) is
  the indicator of their equality.
* `multilinearEval_boolPoint`: the multilinear extension of a table at a cube point is the table's
  entry.
-/

namespace LeanPcs.Protocol.EndToEnd.Complete

open LeanPcs.WhirProver (Script)

open Spec.Field LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open LeanPcs.Protocol.Whir.Complete LeanPcs.Protocol.EndToEnd Finset

@[expose] public section

/-! ## Cube points and extensions -/

/-- The equality weight of two cube points is the indicator of their equality. -/
theorem eqEval_boolPoint_boolPoint : ∀ (m i j : ℕ), i < 2 ^ m → j < 2 ^ m →
    eqEval (boolPoint m i) (boolPoint m j) = if i = j then 1 else 0
  | 0, i, j, hi, hj => by
    obtain rfl : i = 0 := by simpa using hi
    obtain rfl : j = 0 := by simpa using hj
    simp
  | m + 1, i, j, hi, hj => by
    rw [pow_succ] at hi hj
    rw [Whir.Complete.boolPoint_succ, Whir.Complete.boolPoint_succ, eqEval_cons,
      eqEval_boolPoint_boolPoint m (i / 2) (j / 2) (by omega) (by omega)]
    by_cases hij : i = j
    · subst hij
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
        simp [h, Nat.testBit_zero, CharTwo.add_self_eq_zero]
    · by_cases hh : i / 2 = j / 2
      · have hb : i % 2 ≠ j % 2 := fun hb ↦ hij (by omega)
        simp only [hh, ↓reduceIte, mul_one, hij, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one i with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;>
          simp_all [CharTwo.add_self_eq_zero]
      · simp [hh, hij]

/-- The extension of a table at a cube point is the table's entry. -/
theorem multilinearEval_boolPoint {m : ℕ} {t : List E} (ht : t.length = 2 ^ m) {l : ℕ}
    (hl : l < 2 ^ m) : multilinearEval t (boolPoint m l) = t.getD l 0 := by
  rw [multilinearEval_eq_sum m t _ ht (length_boolPoint m l)]
  rw [sum_congr rfl fun i hi ↦ by
    rw [eqEval_boolPoint_boolPoint m i l (mem_range.mp hi) hl]]
  simp [mem_range.mpr hl]

end
end LeanPcs.Protocol.EndToEnd.Complete
