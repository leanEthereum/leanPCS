module

public import Pi2.Eval.Circuit.Rounds
public import Spec.Pi2.Compile.Builder
public import Spec.Pi2.Compile.Keccak

/-!
# `Pi2.Circuit.S32`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.S32` that `pi2-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.S32`), so that the runner compiles no proof module.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Spec.Pi2.Compile

/-- Where the last round puts the (plane `y`, slice `z`) row: a χ row and its `k` (`planeRow`). -/
def planeRow (y z : Nat) : Nat × Nat := ((64 * y + z) / 5, (64 * y + z) % 5)

end Pi2.Circuit

end
