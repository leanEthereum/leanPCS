module

public import VerifierCircuit.Proof.WalkStock
public import VerifierCircuit.Proof.FinishReachable
public import VerifierCircuit.Proof.FinishFrontPorts
public import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishWhirPorts
public import VerifierCircuit.Proof.FinishPinClasses
public import VerifierCircuit.Proof.ComposeBytecode

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Security.Pi1 (Input digest)

def inputWords (i : Input) :=
  (List.range 4).map fun k => LeanVM.Protocol.KeccakHash.littleEndianLane ((i.toList.drop (8*k)).take 8).reverse 0

theorem initial_prefix {i code u ps ws s t a} (buf : (publicWords i).run {} = some (ws,s))
    (seed : (Transcript.new u (LeanVM.Protocol.Verifier.fiatShamirIv code) ws).run s = some (t,a))
    (eq : s.circuit.ports.toList = ps) :
    Allocated a ∧ Ready t a ∧ Bounded ws a ∧ t.front.toList = [] ∧
      ∀ w, BaseWords w → Holds w a → ∀ pub : Input, ps.map w = inputWords pub →
        ws.map w = digest pub ∧
        readSponge w t.sponge = (initialStock code (digest pub) []).sponge := by
  obtain ⟨ports,ds,b,read,alloc,bound,pubPorts,back,_⟩ := publicWords_spec i initial_allocated
  rw [buf] at read; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
  change ((Sponge.new _ ws).run s).bind _ = _ at seed
  obtain ⟨⟨sp,d⟩,spRun,finish⟩ := Option.bind_eq_some_iff.mp seed
  cases finish
  obtain ⟨_,_,seeded,ha,ext,hsp⟩ := seed_replay alloc (LeanVM.Protocol.Verifier.fiatShamirIv code) ws bound
  rw [spRun] at seeded; cases seeded
  refine ⟨ha,hsp,bound.lift ext,rfl,?_⟩
  intro w base holds pub assigned
  obtain ⟨raw,state,pending,ground⟩ := (seed_reads w base.zero _ ws).read spRun holds.1
  have p : ports = ps := by rw [← eq,pubPorts]; simp
  have words := (back w ⟨base.zero,base.one⟩ ⟨raw,(ext.copies w).mp holds.2⟩).2 pub (p ▸ assigned)
  refine ⟨words,?_⟩
  simp only [readSponge,initialStock,state,pending,ground,List.map_nil,Option.map_none]
  rw [words]; rfl

end VerifierCircuit.Proof
