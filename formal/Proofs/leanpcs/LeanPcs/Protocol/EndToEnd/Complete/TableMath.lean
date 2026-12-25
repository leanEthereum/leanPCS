/-
  LeanPcs.Protocol.EndToEnd.Complete.TableMath

  The equality weight as a product over the coordinates, and the multilinear extension at a cube
  point.
-/

module

public import LeanPcs.Protocol.EndToEnd.Complete.Sumcheck
import LeanPcs.Protocol.Whir.Complete.Tables
import LeanPcs.ToMathlib.Finset
public import LeanPcs.Protocol.EndToEnd.Claims
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Multilinear facts: the equality weight and cube points

* `eqEval_eq_prod_range`: `eq_eval` of two points of `h` coordinates as a product over the
  coordinates.
* `multilinearEval_boolPoint_getD`: the extension of a table of `2^m` entries at a cube point reads
  the entry.
-/

namespace LeanPcs.Protocol.EndToEnd.Complete

open Spec.Field LeanPcs.Protocol.Verifier LeanPcs.Protocol.Whir.Complete LeanPcs.Field
open LeanPcs.Protocol.EndToEnd Finset

@[expose] public section

/-! ## The equality kernel as a product -/

/-- `eq_eval` of two points of `h` coordinates is the product over the coordinates. -/
theorem eqEval_eq_prod_range : ∀ (a p : List E) (h : ℕ), a.length = h → p.length = h →
    eqEval a p = ∏ v ∈ range h, (1 + a.getD v 0 + p.getD v 0)
  | [], [], _, ha, _ => by subst ha; simp
  | [], _ :: _, _, ha, hp => by simp at ha hp; omega
  | _ :: _, [], _, ha, hp => by simp at ha hp; omega
  | x :: a, z :: p, h, ha, hp => by
    simp only [List.length_cons] at ha hp
    subst ha
    rw [eqEval_cons, eqEval_eq_prod_range a p a.length rfl (by omega), prod_range_succ']
    simp [mul_comm]

/-! ## Cube points -/

/-- The extension of a table of `2^m` entries at a cube point reads the entry. -/
theorem multilinearEval_boolPoint_getD : ∀ (m : ℕ) (t : List E) (y : ℕ), t.length = 2 ^ m →
    y < 2 ^ m → multilinearEval t (boolPoint m y) = t.getD y 0
  | 0, t, y, ht, hy => by
    obtain rfl : y = 0 := by simpa using hy
    obtain ⟨a, rfl⟩ : ∃ a, t = [a] := by
      match t, ht with
      | [a], _ => exact ⟨a, rfl⟩
    rfl
  | m + 1, t, y, ht, hy => by
    rw [Whir.Complete.boolPoint_succ, multilinearEval_cons,
      multilinearEval_boolPoint_getD m _ (y / 2) (by rw [length_foldPairs, ht, pow_succ]; omega)
        (by rw [pow_succ] at hy; omega),
      getD_foldPairs _ _ _ (by rw [ht, pow_succ] at *; omega)]
    rcases Nat.even_or_odd' y with ⟨j, rfl | rfl⟩
    · have h1 : (2 * j).testBit 0 = false := by simp [Nat.testBit_zero]
      have h2 : 2 * j / 2 = j := by omega
      simp [h1, h2]
    · have h1 : (2 * j + 1).testBit 0 = true := by simp [Nat.testBit_zero]
      have h2 : (2 * j + 1) / 2 = j := by omega
      simp only [h1, ↓reduceIte, h2]
      rw [CharTwo.add_self_eq_zero (1 : E)]
      ring

end
end LeanPcs.Protocol.EndToEnd.Complete
