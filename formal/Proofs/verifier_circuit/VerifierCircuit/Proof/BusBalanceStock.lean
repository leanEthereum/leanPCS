module

public import VerifierCircuit.Proof.ComposeRowLayout
public import VerifierCircuit.Proof.BusBalanceWalk

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout tables busBlocks)

theorem built_bus_blocks {l : Layout} {code : List K} {mem : Nat} {ns : List Nat}
    (built : LeanVM.Protocol.Verifier.buildLayout code mem ns = some l) :
    (l.push,l.pull,l.count) = busBlocks l.tableLogHeights ns := by
  unfold LeanVM.Protocol.Verifier.buildLayout at built
  split at built <;> try contradiction
  split at built <;> try contradiction
  cases built
  rfl

end VerifierCircuit.Proof
