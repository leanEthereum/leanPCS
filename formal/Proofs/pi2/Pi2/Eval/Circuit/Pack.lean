module

public import Pi2.Eval.Circuit.SpongeMath
public import LeanPCS.Spec.Record
public import LeanPCS.Spec.Pi2.Compile.Keccak

/-!
# `Pi2.Circuit.Pack`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.Pack` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.Pack`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Circuit

open Spec.Field

/-- `x^e`, a monomial of `K` (`1 << e`). -/
def mono (e : Nat) : K := K.ofLane ((1 : UInt64) <<< e.toUInt64)

end Pi2.Circuit

end
