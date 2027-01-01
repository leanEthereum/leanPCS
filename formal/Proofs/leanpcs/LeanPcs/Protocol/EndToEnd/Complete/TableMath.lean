/-
  LeanPcs.Protocol.EndToEnd.Complete.TableMath

  The equality weight as a product over the coordinates.
-/

module

public import LeanPcs.Protocol.EndToEnd.Complete.Sumcheck
import LeanPcs.Protocol.Whir.Complete.Tables
import LeanVM.ToMathlib.Finset
public import LeanPcs.Protocol.EndToEnd.Claims
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Multilinear facts: the equality weight

`eqEval_eq_prod_range`: `eq_eval` of two points of `h` coordinates as a product over the coordinates.
-/

open LeanPCS

namespace LeanPcs.Protocol.EndToEnd.Complete

open Spec.Field Spec.Verifier LeanPcs.Protocol.Whir.Complete LeanPcs.Field
open Finset

@[expose] public section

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

end
end LeanPcs.Protocol.EndToEnd.Complete
