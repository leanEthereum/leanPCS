module

public import Pi2.Eval.Piop.Pushes
public import Spec.Pi2.Verifier
public import Spec.Pi2.VerifierSpec

/-!
# `Pi2.Sound.Algebra`: the definitions of the evaluated checks

The definitions of `Pi2.Sound.Algebra` that `pi2-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Sound.Algebra`), so that the runner compiles no proof module.
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Pi2.Piop LeanVM.Protocol.Verifier

/-- The row width's log of a fold (D8t's rows of 8, S32's of 32). -/
def foldLogRow : Spec.Pi2.Fold → Nat
  | .values => 3
  | .block => 5

/-- The positions' log of a fold (D8t's `2^24`, S32's `2^23`). -/
def foldLogN : Spec.Pi2.Fold → Nat
  | .values => 24
  | .block => 23

end Pi2.Sound

end
