module

public import VerifierCircuit.Proof.ComposeRowLayout
public import VerifierCircuit.Proof.BusBalanceWalk

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Layout tables busBlocks)

theorem built_bus_blocks {l : Layout} {code : List K} {mem : Nat} {ns : List Nat}
    (built : Spec.Verifier.buildLayout code mem ns = some l) :
    (l.push,l.pull,l.count) = busBlocks l.tableLogHeights ns := by
  unfold Spec.Verifier.buildLayout at built
  split at built <;> try contradiction
  split at built <;> try contradiction
  cases built
  rfl

end VerifierCircuit.Proof
