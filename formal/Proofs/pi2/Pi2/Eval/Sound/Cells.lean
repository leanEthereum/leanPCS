module

public import Pi2.Eval.Circuit.Accepts
public import LeanPCS.Spec.Pi2.Compile.Builder
public import LeanPCS.Spec.Pi2.Compile.Keccak
public import LeanPCS.Spec.Pi2.Verifier

/-!
# `Pi2.Sound.Cells`: the definitions of the evaluated checks

The definitions of `Pi2.Sound.Cells` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Sound.Cells`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Sound

open Pi2.Circuit

open LeanPCS.Spec.Pi2.Compile (Trace)

/-- **Where a value sits**: its producer, or a free value's anchor. -/
def placeOf (F : Flow) (u : Nat) : Nat :=
  if F.producerOf u == Spec.Pi2.Compile.noneV then F.anchor.getD u Spec.Pi2.Compile.noneV else F.producerOf u

end Pi2.Sound

end
