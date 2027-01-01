module

public import LeanPCS.Spec.Field

/-!
# `Pi2.Circuit.Bits`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.Bits` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.Bits`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Circuit

open Spec.Field

/-- A bit as a word of `K`. -/
def ofBool (b : Bool) : K := if b then 1 else 0

end Pi2.Circuit

end
