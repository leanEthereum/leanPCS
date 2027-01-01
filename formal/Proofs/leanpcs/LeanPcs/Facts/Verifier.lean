/-
  LeanPcs.Facts.Verifier

  Facts about the verifier's selector points (`LeanPCS/Spec/Verifier/Multilinear.lean`, `Layout.lean`), proved:
  `selectorPoint_drop`, the low coordinates of a selector point dropped, and
  `Placement.stackPoint_eq_drop`, a placed point as the claim's point then the selector point's
  coordinates above the window.
-/

module

public import LeanPCS.Spec.Field
import LeanPCS.Fast.Keccak
public import LeanPcs.Common.FieldLaws
public import LeanPCS.Spec.Verifier.Lib

open LeanPCS

open Spec.Verifier

namespace LeanPcs.Facts

open Spec.Field

@[expose] public section

/-- Dropping the low `v` coordinates of a selector point leaves the selector point of the
selector shifted by `v`. -/
theorem selectorPoint_drop (selector length v : ℕ) :
    (selectorPoint selector length).drop v = selectorPoint (selector >>> v) (length - v) := by
  apply List.ext_getElem (by simp [selectorPoint])
  intro i _ _
  simp [selectorPoint, Nat.shiftRight_add]

end
end LeanPcs.Facts

namespace LeanPCS.Spec.Verifier

@[expose] public section

open LeanPcs.Facts
open Spec.Field

/-- `stack_point` as the point, then the selector point's coordinates above the window. -/
theorem Placement.stackPoint_eq_drop (p : Placement) (point : List E) (stackLog : ℕ) :
    p.stackPoint point stackLog =
      point ++ (selectorPoint p.index stackLog).drop p.variableCount := by
  rw [selectorPoint_drop, Placement.stackPoint]

end
end LeanPCS.Spec.Verifier
