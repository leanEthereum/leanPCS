module

public import VerifierCircuit.Proof.BusSideAllocation

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

structure BusFront (α : Type) where
  slotPoint : List α
  weights : List α
  beta : α
  point : List α
  trees : List α
  memory : List α
  mf : α
  bf : α
  mi : α
  bi : α
  value : α
  ii : α
  inputs : List α

/-- The values of a circuit front. The circuit has two input terms, the stock front three limbs, of which the last is
zero by `digestHalves`. -/
def BusFront.values (v : BusFront Val) (w : Word → UInt64) : BusFront E :=
  let ev := eval w
  ⟨v.slotPoint.map ev,v.weights.map ev,ev v.beta,v.point.map ev,v.trees.map ev,v.memory.map ev,ev v.mf,ev v.bf,
    ev v.mi,ev v.bi,ev v.value,ev v.ii,v.inputs.map ev ++ [0]⟩

structure FrontBound (p : BusFront Val) (s : Builder) : Prop where
  slotPoint : ListBound p.slotPoint s
  weights : ListBound p.weights s
  beta : ValBound p.beta s
  point : ListBound p.point s
  trees : ListBound p.trees s
  memory : ListBound p.memory s
  three : p.memory.length = 3
  mf : ValBound p.mf s
  bf : ValBound p.bf s
  mi : ValBound p.mi s
  bi : ValBound p.bi s
  value : ValBound p.value s
  ii : ValBound p.ii s
  inputs : ListBound p.inputs s
  two : p.inputs.length = 2

def stockBusFront (l : LeanVM.Protocol.Verifier.Layout) (input : LeanVM.Protocol.Digest256) :
    VerifierProgram (BusFront E) := do
  let depth := (LeanVM.Protocol.Verifier.busLayout [0,1,l.logMemory,l.logBytecode] l.push).depth
  let slotPoint ← VerifierProgram.sampleChallenges LeanVM.Protocol.Verifier.busBits
  let beta ← VerifierProgram.sampleChallenge
  let (count,point,trees) ← LeanVM.Protocol.Verifier.verifyGkrGrandProducts depth
  VerifierProgram.require (count ≠ 0)
  let mem ← VerifierProgram.readScalars 3
  let mf ← VerifierProgram.readScalar
  let bf ← VerifierProgram.readScalar
  let value ← VerifierProgram.readScalar
  let halves := digestHalves input
  let z := point.headD 0
  let inputs := ([0,1,2] : List (Fin 3)).map fun limb =>
    (1 + z) * ofK (halves.1.limb limb) + z * ofK (halves.2.limb limb)
  return ⟨slotPoint,LeanVM.Protocol.Verifier.eqKernel slotPoint,beta,point,trees,mem,mf,bf,
    LeanVM.Protocol.Verifier.indexMle (point.take l.logMemory),LeanVM.Protocol.Verifier.indexMle
      (point.take l.logBytecode),value,LeanVM.Protocol.Verifier.indexMle (point.take 1),inputs⟩

end VerifierCircuit.Proof
