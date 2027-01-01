module

public import Spec.Field

/-!
# `Pi2.Circuit.Bits`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.Bits` that `pi2-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.Bits`), so that the runner compiles no proof module.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters

/-- A bit as a word of `K`. -/
def ofBool (b : Bool) : K := if b then 1 else 0

end Pi2.Circuit

end
