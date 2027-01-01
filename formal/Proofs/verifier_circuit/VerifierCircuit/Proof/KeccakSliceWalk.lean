module

public import VerifierCircuit.Proof.KeccakSliceBounds
public import VerifierCircuit.Proof.KeccakLayerCheck

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (qkeccakSlotBits)

def SliceBound (n : Nat) (q : List Val × List Val) (b : Builder) :=
  ListBound q.1 b ∧ ListBound q.2 b ∧ q.1.length=n+qkeccakSlotBits ∧ q.2.length=64

def stockSlotRound (n : Nat) (c first : LeanVM.Protocol.Verifier.KeccakClaim) (inst ins : List E) (g value : E) :
    VerifierProgram (List E × List E) := do
  let (pt,target) ← LeanVM.Protocol.Verifier.sumcheck value 3 (List.replicate (n+qkeccakSlotBits) none)
  let slices ← VerifierProgram.readScalars 64
  VerifierProgram.require (stockSliceTerminal n c first inst ins g pt slices=target)
  pure (pt,slices)

def stockSlot (n : Nat) (c first : LeanVM.Protocol.Verifier.KeccakClaim) (inst ins : List E) (committed iv : E) :=
  VerifierProgram.sampleChallenge >>= fun g => stockSlotRound n c first inst ins g (c.value+g*(committed+g*iv))

end VerifierCircuit.Proof
