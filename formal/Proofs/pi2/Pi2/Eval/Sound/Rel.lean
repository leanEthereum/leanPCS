module

public import Pi2.Eval.Piop.Pushes
public import LeanPCS.Spec.Pi2.Verifier

/-!
# `Pi2.Sound.Rel`: the definitions of the evaluated checks

The definitions of `Pi2.Sound.Rel` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Sound.Rel`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Sound

open Spec.Pi2

variable (c : Circuit)

/-- The public terms' count. -/
def pubJ : Nat := c.publicTerms.length


end Pi2.Sound

end
