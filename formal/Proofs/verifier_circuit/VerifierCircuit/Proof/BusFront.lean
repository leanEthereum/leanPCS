module

public import VerifierCircuit.Proof.BusSideAllocation

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

structure BusFront (α : Type) where
  weights : List α
  beta : α
  point : List α
  trees : List α
  memory : List α
  mf : α
  bf : α
  mi : α
  bi : α
  share : α
  bytecodePoint : List α
  bytecodeValue : α

def BusFront.values (v : BusFront Val) (w : Word → UInt64) : BusFront E :=
  let ev := eval w
  ⟨v.weights.map ev,ev v.beta,v.point.map ev,v.trees.map ev,v.memory.map ev,ev v.mf,ev v.bf,ev v.mi,
    ev v.bi,ev v.share,v.bytecodePoint.map ev,ev v.bytecodeValue⟩

structure FrontBound (p : BusFront Val) (s : Builder) : Prop where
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
  share : ValBound p.share s
  bytecodePoint : ListBound p.bytecodePoint s
  bytecodeValue : ValBound p.bytecodeValue s

def stockBusFront (l : LeanVM.Protocol.Verifier.Layout) : VerifierProgram (BusFront E) := do
  let depth := (LeanVM.Protocol.Verifier.busLayout [0,l.logMemory,l.logBytecode] l.push).depth
  let ws ← VerifierProgram.sampleChallenges (2^LeanVM.Protocol.Verifier.busBits)
  let beta ← VerifierProgram.sampleChallenge
  let (count,point,trees) ← LeanVM.Protocol.Verifier.verifyGkrGrandProducts depth
  VerifierProgram.require (count ≠ 0)
  let m := point.take l.logMemory
  let b := point.take l.logBytecode
  let mem ← VerifierProgram.readScalars 3
  let mf ← VerifierProgram.readScalar
  let bf ← VerifierProgram.readScalar
  let (share,pt,v) ← LeanVM.Protocol.Verifier.bytecodeShare ws b
  return ⟨ws,beta,point,trees,mem,mf,bf,LeanVM.Protocol.Verifier.indexMle m,LeanVM.Protocol.Verifier.indexMle
           b,share,pt,v⟩

end VerifierCircuit.Proof
