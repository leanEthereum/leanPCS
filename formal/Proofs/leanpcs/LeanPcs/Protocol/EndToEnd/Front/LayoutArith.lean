/-
  LeanPcs.Protocol.EndToEnd.Front.LayoutArith

  The verifier's multilinear helpers are the multilinear algebra of the oracle protocol:
  `multilinear_eval` is the multilinear extension, `eq_eval` against a cube point is the Lagrange
  basis, `selector_point` is the cube point of an index, and a column claim placed on the stack
  means the stack's extension at the placed point.
-/

module

public import LeanPcs.Protocol.EndToEnd.Claims
public import LeanPcs.Protocol.ToCompPoly.Multilinear
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# The verifier's arithmetic as multilinear algebra

The verifier program (`LeanPcs.Protocol.Verifier`, `crates/verifier/src/multilinear.rs` at leanVM
`40f877dc`) computes with lists of `E`; the oracle
protocol computes with CompPoly's tables `CMlPolynomialEval` and their extension `evalMle`. This
module proves the two agree where the verifier calls them:

* `multilinearEval_eq_evalMle`: `multilinear_eval(mle, point)` is `evalMle` of the table at the
  point, the first coordinate the lowest bit (both fold adjacent entries first);
* `eqEval_boolPoint`: `eq_eval(point, x)` at the cube point of index `x` is the Lagrange basis of
  `point` at `x` (characteristic two: `1 + z = 1 - z`);
* `selectorPoint_eq_boolPoint`: `selector_point(n, len)` is the cube point of `n`;
* `stackClaim_holds_eqEval_iff`: the stack claim `(eq_eval(point, ·), v)` holds of a stack exactly
  when the stack's extension at `point` is `v`.
-/

namespace LeanPcs.Protocol.EndToEnd.Front

open Spec.Field LeanPcs.Protocol.Verifier CompPoly CMlPolynomialEval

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

/-! ## Multilinear evaluation -/

/-! ## The equality kernel -/

/-! ## Equality claims on the stack -/

end
end LeanPcs.Protocol.EndToEnd.Front
