module

public import VerifierCircuit.Proof.BusSides
public import VerifierCircuit.Proof.BusFront

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Layout tables busBlocks)

def stockBusBody (l : Layout) (v : BusFront E) : Spec.Verifier.BusResult :=
  let m := v.point.take l.logMemory
  let b := v.point.take l.logBytecode
  let claims := List.zipWith (fun i x => (⟨i,m,x⟩ : Spec.Verifier.ColumnClaim))
    [Spec.Verifier.memory0,Spec.Verifier.memory1,Spec.Verifier.memory2] v.memory ++
    [⟨Spec.Verifier.memoryFinalCounters,m,v.mf⟩,⟨Spec.Verifier.bytecodeFinalCounters,b,v.bf⟩]
  let fp := fingerprintsValue v.weights v.memory v.mi v.bi v.share
  let (g,ys) := stockThree l v.point v.weights v.beta v.trees (fp 1 1 1)
    (fp (Spec.Verifier.gpow (2^l.logBytecode-1)) v.mf v.bf)
  ⟨claims,v.bytecodePoint,v.bytecodeValue,v.point,g,ys⟩

end VerifierCircuit.Proof
