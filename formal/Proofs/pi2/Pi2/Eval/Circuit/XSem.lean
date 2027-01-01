module

public import Spec.Record

/-!
# `Pi2.Circuit.XSem`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.XSem` that `pi1-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.XSem`), so that the runner compiles no proof module.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi1 Spec.Record
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Parameters Spec.Pi1

/-- The indices a node's value reads: its operands, a ring weight's kernel. -/
def nodeReads (g : Graph) : Node → List Nat
  | .add a b | .mul a b => [a, b]
  | .hash s _ _ => [s]
  | .low h | .wide h _ => [h]
  | .bits v _ _ => [v]
  | .ringWeight k _ => g.kernels[k]!
  | _ => []

end Pi2.Circuit

end
