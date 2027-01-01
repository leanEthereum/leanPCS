/-
  LeanPcs.Protocol.EndToEnd.Front.LayoutArith

  The verifier's `selector_point` is the cube point of an index, and the cube point's coordinates
  are the index's bits.
-/

module

public import LeanPcs.Protocol.EndToEnd.Claims
public import LeanPcs.Protocol.ToCompPoly.Multilinear
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# The verifier's selector point is a cube point

* `eOfNat_zero`, `eOfNat_one`, `eOfNat_bit`: `eOfNat` of a bit is the bit as `0` or `1`;
* `selectorPoint_eq_boolPoint`: `selector_point(n, len)` (`crates/verifier/src/multilinear.rs`) is
  the cube point of `n` on `len` coordinates (`boolPoint`);
* `length_boolPoint`, `getElem_boolPoint`: the cube point of `n` has `len` coordinates, coordinate
  `i` bit `i` of `n`.
-/

open LeanPCS

namespace LeanPcs.Protocol.EndToEnd.Front

open Spec.Field Spec.Verifier CompPoly CMlPolynomialEval

@[expose] public section

/-! ## Integers -/

/-- `eOfNat 0` is zero. -/
theorem eOfNat_zero : eOfNat 0 = 0 := by
  unfold eOfNat
  rw [show K.ofBits 0 = 0 by decide +kernel]
  simp

/-- `eOfNat 1` is one. -/
theorem eOfNat_one : eOfNat 1 = 1 := by
  unfold eOfNat
  rw [show K.ofBits 1 = 1 by decide +kernel]
  simp

/-- `eOfNat b` of a bit is the bit as `0`/`1`. -/
theorem eOfNat_bit (n i : ℕ) : eOfNat ((n >>> i) % 2) = if n.testBit i then 1 else 0 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;>
    simp [h, eOfNat_zero, eOfNat_one]

/-- `selector_point(n, len)` is the cube point of `n` on `len` coordinates. -/
theorem selectorPoint_eq_boolPoint (n len : ℕ) : selectorPoint n len = boolPoint len n := by
  simp only [selectorPoint, boolPoint, eOfNat_bit]

/-- The cube point of `n` has `len` coordinates. -/
@[simp] theorem length_boolPoint (len n : ℕ) : (boolPoint len n).length = len := by
  simp [boolPoint]

/-- Coordinate `i` of the cube point of `n` is bit `i` of `n`. -/
theorem getElem_boolPoint (len n i : ℕ) (h : i < (boolPoint len n).length) :
    (boolPoint len n)[i] = if n.testBit i then 1 else 0 := by
  simp [boolPoint]

end
end LeanPcs.Protocol.EndToEnd.Front
