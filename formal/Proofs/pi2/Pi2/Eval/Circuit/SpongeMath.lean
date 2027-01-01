module

public import Pi2.Eval.Circuit.Rounds
public import LeanPCS.Spec.Bytes

/-!
# `Pi2.Circuit.SpongeMath`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.SpongeMath` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.SpongeMath`), so that the runner compiles no proof module.
-/

@[expose] public section

namespace Pi2.Circuit

-- Bit `i` of a byte string, as the circuit's messages hold them: `Spec.bitOf`.
export LeanPCS.Spec (bitOf)

end Pi2.Circuit

end
