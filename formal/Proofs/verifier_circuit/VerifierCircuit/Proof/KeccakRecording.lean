module

public import VerifierCircuit.Proof.WalkRoundWires
public import VerifierCircuit.Proof.KeccakUMask
public import VerifierCircuit.Proof.KeccakReplay

/-! # Transcript actions and wire bounds needed by the Keccak reduction

A recording keeps the chosen builder invariant, including across copy constraints. The switched sumcheck
is supplied separately at the point where layers are composed. -/

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.KeccakGkr (activeRounds)

private theorem firstWord {s b : Builder} {t u : Transcript} {a : Word}
    (raw : (Transcript.word.run t).run s=some ((a,u),b)) : a=s.values.size := by
  simp only [Transcript.word,Transcript.read,StateT.run_bind,StateT.run_get,StateT.run_pure,StateT.run_set,
    StateT.run_modify,StateT.run_monadLift,bind_assoc,pure_bind] at raw
  cases raw
  rfl

theorem nextScalar_first {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) :
    Stage s t Transcript.nextScalar (fun v b => ValBound v b ∧ ∃ x, v.cells=some x ∧ x[0]=s.values.size) := by
  obtain ⟨⟨v,u⟩,b,raw,hb,sb,hu,hv⟩ := nextScalar_stage hs ht
  refine ⟨(v,u),b,raw,hb,sb,hu,hv,?_⟩
  simp only [Transcript.nextScalar,Transcript.next,bind_assoc,pure_bind] at raw
  obtain ⟨i,_,_,first,raw⟩ := splitRecordedWalk Transcript.word _ raw
  obtain ⟨j,_,_,_,raw⟩ := splitRecordedWalk Transcript.word _ raw
  obtain ⟨k,_,_,_,raw⟩ := splitRecordedWalk Transcript.word _ raw
  obtain ⟨_,_,_,_,last⟩ := splitRecordedWalk (Transcript.observe _) _ raw
  cases last
  exact ⟨_,rfl,firstWord first⟩

/-- Multiplication at a fresh challenge preserves the separation of the wires. -/
theorem ReplayFor.mulAfter {I : Builder → Prop} [KeccakSteps I] {s : Builder}
    (hs : I s) (a b : Val) (ha : ValBound a s) (hb : ValBound b s)
    (k : Nat) (le : k≤s.values.size) (left : a.cells=none → WiresAfter k b ∨ a.offset=0)
    (right : b.cells=none → WiresAfter k a ∨ b.offset=0) :
    ReplayFor I s (a.mul b) (fun v t => ValBound v t ∧ WiresAfter k v) :=
  (KeccakSteps.mul hs a b ha hb).post (mul_after (KeccakSteps.allocated hs) a b ha hb k le left right)

/-- Return a value at a ready transcript. -/
theorem RecordingFor.pure {I : Builder → Prop} {α : Type} {s : Builder} {t : Transcript} (hs : I s) (ht : Ready t s)
    {a : α} {P : α → Builder → Prop} (ha : P a s) : RecordingFor I s t (pure a) P :=
  ⟨a,t,s,rfl,hs,le_rfl,ht,ha⟩

/-- A builder replay leaves the transcript unchanged. -/
theorem RecordingFor.liftBuild {I : Builder → Prop} {α : Type} {s : Builder} {t : Transcript} {f : Build α}
    {P : α → Builder → Prop} (ht : Ready t s) (hf : ReplayFor I s f P) : RecordingFor I s t (liftM f) P := by
  obtain ⟨a,b,run,hb,e,hp⟩ := hf
  exact ⟨a,t,b,Option.bind_eq_some_iff.mpr ⟨_,run,rfl⟩,hb,e.size,ht.lift e,hp⟩

/-- Add a fact of the walk to its recording. -/
theorem RecordingFor.withResult {I : Builder → Prop} {α : Type} {s : Builder} {t : Transcript}
    {f : Walk α} {P : α → Builder → Prop} {Q : α → Prop} (h : RecordingFor I s t f P) (q : WalkReturns f Q) :
    RecordingFor I s t f (fun a b => P a b ∧ Q a) :=
  h.strengthen fun _ _ _ run hp => ⟨hp,q.run run⟩

/-- The transcript and selector actions used to record the Keccak reduction. -/
class KeccakRecords (I : Builder → Prop) : Prop extends KeccakSteps I where
  sample {s t} : I s → Ready t s → RecordingFor I s t Transcript.sample ValBound
  sampleAfter {s t} : I s → Ready t s → RecordingFor I s t Transcript.sample
    (fun v b => ValBound v b ∧ WiresAfter s.values.size v ∧ v.offset = 0)
  first {s t} : I s → Ready t s → RecordingFor I s t Transcript.nextScalar
    (fun v b => ValBound v b ∧ ∃ x, v.cells = some x ∧ x[0] = s.values.size)
  scalars {s t} : I s → Ready t s → ∀ n, RecordingFor I s t (Transcript.nextScalars n) ListBound
  samples {s t} : I s → Ready t s → ∀ n, RecordingFor I s t (Transcript.samples n) ListBound
  sumcheck {s t} : I s → Ready t s → ∀ n m, 0 < m → ∀ a, ValBound a s →
    RecordingFor I s t (sumcheck a n (List.replicate m none))
      (fun (pt,v) b => ListBound pt b ∧ ValBound v b ∧ v.cells.isSome)
  assertEq {s t} {a b : Val} : I s → Ready t s → ValBound a s → ValBound b s → a.cells.isSome ∨ b.cells.isSome →
    RecordingFor I s t (liftM (a.assertEq b)) (fun _ _ => True)
  activeRounds {s} : I s → ∀ (o : OneHot) start tail, (∀ x ∈ o.entries, ValBound x s) →
    ReplayFor I s (activeRounds o start tail) ListBound

instance : KeccakRecords Allocated where
  sample hs ht := (sample_stage hs ht.1).recording
  sampleAfter hs ht := (sample_after_stage hs ht).recording
  first hs ht := (nextScalar_first hs ht).recording
  scalars hs ht n := (nextScalars_stage hs ht n).recording
  samples hs ht n := (samples_stage hs ht n).recording
  sumcheck hs ht n m pos a ha := (plainSumcheck_wire_stage hs ht n m pos a ha).recording
  assertEq := assertEq_cells_records
  activeRounds := activeRounds_replay

end VerifierCircuit.Proof
