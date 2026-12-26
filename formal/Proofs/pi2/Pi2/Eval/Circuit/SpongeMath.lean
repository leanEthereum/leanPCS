module

public import Pi2.Eval.Circuit.Rounds
public import Spec.Bytes

/-!
# `Pi2.Circuit.SpongeMath`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.SpongeMath` that `pi2-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.SpongeMath`), so that the runner compiles no proof module.
-/

@[expose] public section

namespace Pi2.Circuit

/-- Bit `i` of a byte string: bit `i mod 8` of byte `i / 8` (zero past its end). -/
def msgBit (data : Spec.Bytes) (i : Nat) : Bool := (data.getD (i / 8) 0).toNat.testBit (i % 8)

end Pi2.Circuit

end
