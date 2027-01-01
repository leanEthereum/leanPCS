module

public import Pi2.Eval.Circuit.Bits
public import LeanPCS.Spec.Keccak
public import LeanPCS.Spec.Field

/-!
# `Pi2.Circuit.Rounds`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.Rounds` that `middle-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.Rounds`), so that the runner compiles no proof module.
-/

open LeanPCS

@[expose] public section

namespace Pi2.Circuit

open Spec.Field Spec.Keccak

/-- `ρ_l`. -/
def rho (l : Nat) : Nat := keccakRho.getD l 0

/-- Bit `z` of round `j`'s constant, as a word. -/
def rcBit (j z : Nat) : K := ofBool ((keccakRC.getD j 0).toBitVec.getLsbD z)

end Pi2.Circuit

end
