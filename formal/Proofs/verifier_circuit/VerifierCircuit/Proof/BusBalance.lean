module

public import VerifierCircuit.Proof.BusSides
public import VerifierCircuit.Proof.BusFront

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout tables busBlocks)

def stockBusBody (l : Layout) (v : BusFront E) : LeanVM.Protocol.Verifier.BusResult :=
  let m := v.point.take l.logMemory
  let b := v.point.take l.logBytecode
  let claims := List.zipWith (fun i x => (⟨i,m,x⟩ : LeanVM.Protocol.Verifier.ColumnClaim))
    [LeanVM.Protocol.Verifier.memory0,LeanVM.Protocol.Verifier.memory1,LeanVM.Protocol.Verifier.memory2] v.memory ++
    [⟨LeanVM.Protocol.Verifier.memoryFinalCounters,m,v.mf⟩,⟨LeanVM.Protocol.Verifier.bytecodeFinalCounters,b,v.bf⟩]
  let fp := fingerprintsValue v.weights v.memory v.inputs v.mi v.bi v.ii v.value
  let (g,ys) := stockThree l v.point v.weights v.beta v.trees (fp 1 (LeanVM.Protocol.Verifier.gpow 1) 1 1)
    (fp (LeanVM.Protocol.Verifier.gpow (2^l.logBytecode-1)) 1 v.mf v.bf)
  ⟨claims,b ++ v.slotPoint,v.value,v.point,g,ys⟩

end VerifierCircuit.Proof
