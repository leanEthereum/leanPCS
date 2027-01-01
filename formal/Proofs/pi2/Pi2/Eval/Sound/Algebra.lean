module

public import Pi2.Eval.Piop.Pushes
public import LeanPCS.Spec.Pi2.Verifier
public import LeanPCS.Spec.Pi2.VerifierSpec

/-!
# `Pi2.Sound.Algebra`: the definitions of the evaluated checks

The definitions of `Pi2.Sound.Algebra` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Sound.Algebra`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Sound

open Spec

/-- The row width's log of a fold (D8t's rows of 8, S32's of 32). -/
def foldLogRow : Spec.Pi2.Fold → Nat
  | .values => 3
  | .block => 5

/-- The positions' log of a fold (D8t's `2^23`, S32's `2^22`). -/
def foldLogN : Spec.Pi2.Fold → Nat
  | .values => 23
  | .block => 22

end Pi2.Sound

end
