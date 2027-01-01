/-
  LeanPcs.Protocol.Keccak.Linear

  A bit as a `0/1` element of `E`.
-/

module

public import LeanPcs.Protocol.Keccak.Bits
import LeanPcs.Field
public import LeanPcs.Common.FieldLaws
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
import LeanVM.ToMathlib.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Bits in `E`

`bitE`: a bit as `0` or `1` of `E` (`bitE_true`, `bitE_false`).
-/

open LeanPCS

namespace LeanPcs.Protocol.KeccakGkr

open Spec.Field Finset

@[expose] public section

/-! ## Bits in `E` -/

/-- A bit as a field element. -/
def bitE (b : Bool) : E := if b then 1 else 0

@[simp] theorem bitE_true : bitE true = 1 := rfl
@[simp] theorem bitE_false : bitE false = 0 := rfl

end
end LeanPcs.Protocol.KeccakGkr
