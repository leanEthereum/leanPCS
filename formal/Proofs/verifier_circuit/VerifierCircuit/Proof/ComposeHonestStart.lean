module

public import VerifierCircuit.Proof.ComposeCorrect
public import VerifierCircuit.Proof.WalkForward

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)
open Security.Pi1 (Input digest)

/-- The real public-input and seed operations construct a synchronized initial stock state. -/
theorem honest_front_start (code : List K) (i : Input) (u : Bytes) :
    ∃ (ws : Digest) (b : Builder) (t : Transcript) (a : Builder),
      (publicWords i).run {} = some (ws,b) ∧ (Transcript.new u (LeanVM.Protocol.Verifier.fiatShamirIv code) ws).run b =
          some
      (t,a) ∧
      Synchronized a t (initialStock code (digest i) u) ∧ Bounded ws a ∧ t.front.toList = [] ∧
      a.circuit.ports.size = 4 ∧ ∀ w, Agrees w a → a.circuit.ports.toList.map w = inputWords i ∧
      ws.map w = digest i := by
  obtain ⟨ps,ws,b,pub,alloc,ids,ports,back,forward⟩ := publicWords_spec i initial_allocated
  obtain ⟨sp,a,seed,ready,ext,spBound,ground⟩ := seed_replay alloc (LeanVM.Protocol.Verifier.fiatShamirIv code) ws ids
  let t : Transcript := { cursor := ⟨u,false⟩, sponge := sp }
  have tr : (Transcript.new u (LeanVM.Protocol.Verifier.fiatShamirIv code) ws).run b = some (t,a) := by
    simp [Transcript.new,t,seed]
  have data {w : Word → UInt64} (ha : Agrees w a) : Holds w b ∧ ps.map w = inputWords i ∧ ws.map w = digest i := by
    have hb := ext.agrees ha
    have base : Base w := ⟨(hb 0 (Nat.zero_lt_of_lt alloc.base)).trans alloc.zero,(hb 1 alloc.base).trans alloc.one⟩
    have agrees0 : Agrees w ({} : Builder) := by
      intro j hj; change j < 2 at hj
      have v : j = 0 ∨ j = 1 := by omega
      rcases v with rfl | rfl <;> first | exact base.1 | exact base.2
    obtain ⟨ok,inputs⟩ := forward w hb (initial_honest w agrees0)
    exact ⟨ok,inputs,(back w base ok).2 i inputs⟩
  have honest : Honest a := by
    intro w agree
    have before := (data agree).1
    exact ⟨ext.raw w agree before.1,(ext.copies w).mpr before.2⟩
  have portStep : PortsKept (Transcript.new u (LeanVM.Protocol.Verifier.fiatShamirIv code) ws) := by
    unfold Transcript.new Sponge.new; repeat port_step
  have portList : a.circuit.ports.toList = ps := by
    rw [(show KeepsPorts _ from portStep).eq tr,ports]; simp
  have four : ps.length = 4 := by
    simpa [inputWords] using congrArg List.length ((data (w := hints a) (fun _ _ => rfl)).2.1)
  refine ⟨ws,b,t,a,pub,tr,⟨ready,⟨spBound,ground⟩,honest,rfl,rfl,?_⟩,ids.lift ext,rfl,?_,?_⟩
  · intro w hw
    have hz := (hw 0 (Nat.zero_lt_of_lt ready.base)).trans ready.zero
    obtain ⟨_,state,pending,gr⟩ := (seed_reads w hz _ ws).read seed (honest w hw).1
    change _ = readSponge w sp
    simp [initialStock,readSponge,state,pending,gr,(data hw).2.2]
  · simpa using (congrArg List.length portList).trans four
  · intro w hw; rw [portList]; exact (data hw).2

end VerifierCircuit.Proof
