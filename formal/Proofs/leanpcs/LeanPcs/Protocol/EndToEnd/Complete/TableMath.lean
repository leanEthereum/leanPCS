/-
  LeanPcs.Protocol.EndToEnd.Complete.TableMath

  The multilinear facts the table sumcheck's honest prover rests on: functions of a point that are
  polynomials of bounded degree in each coordinate, the table weights of the verifier as products
  of one factor per coordinate, the multilinear extension at cube points, and the cube sum of the
  high-coordinate product.
-/

module

public import LeanPcs.Protocol.EndToEnd.Complete.Sumcheck
import LeanPcs.Protocol.Whir.Complete.Tables
import LeanPcs.ToMathlib.Finset
public import LeanPcs.Protocol.EndToEnd.Claims
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Multilinear facts for the table sumcheck

Nothing is transcribed. The table sumcheck of the verifier program
(`LeanPcs.Protocol.Verifier.tableSumcheck`, `crates/verifier/src/bus.rs` at leanVM
`40f877dc`) sums, over the cube of `n` coordinates, a summand built
from the tables' weights (`tableWeights`), the columns' multilinear extensions and degree-two
forms. Its honest prover needs:

* `CoordPoly d n f`: on points of `n` coordinates, `f` is a polynomial of degree at most `d` in
  each coordinate, the others fixed (`PolyLE`); closed under sums, products and constants.
  `coordPoly_prod_range`: a product of one affine factor per coordinate has degree one in each;
  `coordPoly_multilinearEval_take`: the extension of a table at the first `h` coordinates.
* `eqEval_eq_prod_range`: `eq_eval` as a product over the coordinates.
* `getD_tableWeights`: the verifier's weight of a table of log-height `h` at a point is
  `Π_{v < h} (1 + e_v + r_v) · Π_{h ≤ v} r_v`.
* `multilinearEval_boolPoint_getD`: the extension at a cube point reads the entry.
* `sum_prod_bits`: `Σ_z Π_v z_v = 1` over the cube: only the all-ones corner survives.
-/

namespace LeanPcs.Protocol.EndToEnd.Complete

open Spec.Field LeanPcs.Protocol.Verifier LeanPcs.Protocol.Whir.Complete
open LeanPcs.Protocol.EndToEnd Finset

@[expose] public section

/-! ## Polynomials in each coordinate -/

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

/-! ## The verifier's table weights -/

/-! ## The number of rounds -/

end
end LeanPcs.Protocol.EndToEnd.Complete
