module

public import VerifierCircuit.Proof.KeccakURecordsLayers
public import VerifierCircuit.Proof.WalkOodU
public import VerifierCircuit.Proof.StackUClaimsCount
public import VerifierCircuit.Proof.WhirRunsMerkle
public import VerifierCircuit.Proof.WhirRunsLevel

/-! # Steps of the records of the walk of a range

`RecordingRun` is a recording of a walk with a fact of its result, its end transcript and its end builder. Its
sequencing lemmas take a recording stage, a recorded build step, a sample or a guard first. The out-of-domain sample
records with its point (`readOodU_point`), and the exposures of the limbs of the bytecode claim record in the walk
(`exposeWalk_records`, `exposeWalkAll_records`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- A recording of a walk that succeeds, keeps the allocation and gives `P` of its result, its transcript and its
builder. -/
def RecordingRun {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (P : α → Transcript → Builder → Prop) :
    Prop :=
  ∃ a u b, (f.run t).run s = some ((a,u),b) ∧ Allocated b ∧ s.values.size ≤ b.values.size ∧ Ready u b ∧ P a u b

/-- A recording stage, then a recording run from its end. -/
theorem RecordingRun.bind {α β : Type} {s : Builder} {t : Transcript} {f : Walk α} {g : α → Walk β}
    {P : α → Builder → Prop} {Q : β → Transcript → Builder → Prop} (h : RecordingStage s t f P)
    (k : ∀ a u b, (f.run t).run s = some ((a,u),b) → Allocated b → s.values.size ≤ b.values.size → Ready u b →
      P a b → RecordingRun b u (g a) Q) :
    RecordingRun s t (f >>= g) Q := by
  obtain ⟨a,u,b,run,hb,sb,hu,hp⟩ := h
  obtain ⟨z,v,d,last,hd,bd,hv,hq⟩ := k a u b run hb sb hu hp
  exact ⟨z,v,d,Option.bind_eq_some_iff.mpr ⟨_,run,last⟩,hd,sb.trans bd,hv,hq⟩

/-- A recorded build step, then a recording run from the same transcript. -/
theorem RecordingRun.lift {α β : Type} {s : Builder} {t : Transcript} {f : Build α} {g : α → Walk β}
    {P : α → Builder → Prop} {Q : β → Transcript → Builder → Prop} (hf : Records s f P)
    (k : ∀ a b, Allocated b → s.values.size ≤ b.values.size → P a b → RecordingRun b t (g a) Q) :
    RecordingRun s t (liftM f >>= g) Q := by
  obtain ⟨a,b,run,hb,sb,hp⟩ := hf
  obtain ⟨z,v,d,last,hd,bd,hv,hq⟩ := k a b hb sb hp
  exact ⟨z,v,d,Option.bind_eq_some_iff.mpr ⟨_,Option.bind_eq_some_iff.mpr ⟨_,run,rfl⟩,last⟩,hd,sb.trans bd,hv,hq⟩

/-- A sample, then a recording run from a sponge with no pending value. -/
theorem RecordingRun.sample {β : Type} {s : Builder} {t : Transcript} {g : Val → Walk β}
    {Q : β → Transcript → Builder → Prop} (hs : Allocated s) (ht : Ready t s)
    (k : ∀ x u b, Allocated b → s.values.size ≤ b.values.size → Ready u b → u.sponge.pending = [] →
      ValBound x b → RecordingRun b u (g x) Q) :
    RecordingRun s t (Transcript.sample >>= g) Q := by
  obtain ⟨⟨x,u⟩,b,run,hb,e,hu,hx⟩ := sample_stage hs ht.1
  obtain ⟨z,v,d,last,hd,bd,hv,hq⟩ := k x u b hb e.size hu (sample_pending.run run ht.2).1 hx
  exact ⟨z,v,d,Option.bind_eq_some_iff.mpr ⟨_,run,last⟩,hd,e.size.trans bd,hv,hq⟩

/-- A replayed step with a fact of each of its results. -/
theorem Replay.withReturns {α : Type} {s : Builder} {f : Build α} {P : α → Builder → Prop}
    {Q : α → Prop} (h : Replay s f P) (q : BuildReturns f Q) : Replay s f (fun a b => P a b ∧ Q a) :=
  let ⟨a,b,hrun,hb,e,p⟩ := h
  ⟨a,b,hrun,hb,e,p,q.run hrun⟩

/-- The value of an allocated word is bounded. -/
theorem valBound_ofWord {s : Builder} {i : Word} (hi : i < s.values.size) : ValBound (Val.ofWord i) s := by
  rintro x hx
  simp only [Val.ofWord, Val.fromLimbs, Option.some.injEq] at hx
  subst hx
  intro j hj
  simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact hi
  all_goals exact Nat.lt_of_le_of_lt (Nat.zero_le _) hi

/-- The point and the values of each table row are bounded. -/
theorem RowsBound.index {rows : List TableEvaluations} {s : Builder} (h : RowsBound rows s) (i : Nat) :
    ListBound rows[i]!.1 s ∧ ListBound rows[i]!.2 s := by
  by_cases hi : i < rows.length
  · rw [getElem!_pos rows i hi]
    exact h _ (List.getElem_mem hi)
  · rw [getElem!_neg rows i hi]
    exact ⟨(fun _ m => nomatch m), (fun _ m => nomatch m)⟩

/-- Exposing a list of words in a walk appends them to the ports. -/
theorem exposeList_run (xs : List Word) (b : Builder) (t : Transcript) :
    (((forIn xs PUnit.unit fun w _ => do
        liftM w.expose
        pure (ForInStep.yield PUnit.unit) : Walk PUnit).run t).run b) =
      some (((), t), {b with circuit.ports := b.circuit.ports ++ xs.toArray}) := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind]
    change (((forIn xs PUnit.unit fun w _ => do
        liftM w.expose
        pure (ForInStep.yield PUnit.unit) : Walk PUnit).run t).run
      {b with circuit.ports := b.circuit.ports.push x}) = _
    rw [ih]
    have eq : b.circuit.ports.push x ++ xs.toArray = b.circuit.ports ++ (x::xs).toArray :=
      Array.toList_inj.mp (by simp)
    exact congrArg (fun ps => some (((), t), {b with circuit.ports := ps})) eq

/-- The exposure of the limbs of a bounded value records in a walk. -/
theorem exposeWalk_records {s : Builder} {t : Transcript} (hs : Allocated s) (v : Val)
    (hv : ValBound v s) {β : Type} {g : Ext → Walk β} {Q : β → Transcript → Builder → Prop}
    (k : ∀ e b, Allocated b → s.values.size ≤ b.values.size → Bounded e b → RecordingRun b t (g e) Q) :
    RecordingRun s t ((do
      let limbs ← liftM v.limbs
      forIn limbs PUnit.unit fun w _ => do
        liftM w.expose
        pure (ForInStep.yield PUnit.unit)
      pure limbs : Walk Ext) >>= g) Q := by
  rw [bind_assoc]
  refine RecordingRun.lift (limbs_replay hs v hv).records fun e b hb sb he => ?_
  obtain ⟨z,y,d,last,hd,bd,hy,hq⟩ := k e {b with circuit.ports := b.circuit.ports ++ e.toArray.toList.toArray}
    {hb with} sb he
  refine ⟨z,y,d,?_,hd,bd,hy,hq⟩
  have loop := exposeList_run e.toArray.toList b t
  rw [Array.forIn_toList] at loop
  simp only [bind_assoc, pure_bind, StateT.run_bind]
  change (((forIn e.toArray PUnit.unit fun w _ => do
        liftM w.expose
        pure (ForInStep.yield PUnit.unit) : Walk PUnit).run t).run b >>= _) = _
  rw [loop]
  exact last

/-- A guard that holds, then a recording run. -/
theorem RecordingRun.guard {β : Type} {s : Builder} {t : Transcript} {p : Prop} [Decidable p]
    {g : Unit → Walk β} {Q : β → Transcript → Builder → Prop} (hp : p) (h : RecordingRun s t (g ()) Q) :
    RecordingRun s t (guard p >>= g) Q := by
  simpa [hp] using h

/-- The words that the walk reads from the Keccak columns are the output and the input words. -/
theorem keccakWords {vs : List Val} (h : vs.length = LeanVM.Protocol.Verifier.keccakColumns.length) : ((vs.drop
                                                                                                         LeanVM.Protocol.Verifier.keccakOut).take LeanVM.Protocol.Verifier.keccakOutputWords).length = LeanVM.Protocol.Verifier.keccakOutputWords ∧ ((vs.drop LeanVM.Protocol.Verifier.keccakInw).take LeanVM.Protocol.Verifier.keccakInputWords).length = LeanVM.Protocol.Verifier.keccakInputWords := by
  simp only [LeanVM.Protocol.Verifier.keccakColumns, LeanVM.Protocol.Verifier.laneNames, List.length_append,
              List.length_map,
    List.length_range] at h
  simp only [List.length_take, List.length_drop, h]
  unfold LeanVM.Protocol.Verifier.keccakInw LeanVM.Protocol.Verifier.keccakOut LeanVM.Protocol.Verifier.keccakIn
  omega

/-- The exposures of the limbs of bounded values record in a walk. -/
theorem exposeWalkAll_records {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s)
    (vs : List Val) (hv : ListBound vs s) {β : Type} {g : List Ext → Walk β} {Q : β → Transcript → Builder → Prop}
    (k : ∀ es b, Allocated b → s.values.size ≤ b.values.size → RecordingRun b t (g es) Q) :
    RecordingRun s t (vs.mapM (fun v => (do
      let limbs ← liftM v.limbs
      forIn limbs PUnit.unit fun w _ => do
        liftM w.expose
        pure (ForInStep.yield PUnit.unit)
      pure limbs : Walk Ext)) >>= g) Q := by
  induction vs generalizing s g with
  | nil => simpa using k [] s hs le_rfl
  | cons v vs ih =>
    rw [List.mapM_cons, bind_assoc]
    refine exposeWalk_records hs v (hv v (by simp)) fun e b hb sb _ => ?_
    rw [bind_assoc]
    exact ih (g := fun es => pure (e :: es) >>= g) hb (ht.grow sb)
      (fun x m => valBound_grow (hv x (by simp [m])) sb) fun es d hd bd => by
        rw [pure_bind]
        exact k (e :: es) d hd (sb.trans bd)

/-- The out-of-domain sample records with its point. -/
theorem readOodU_point {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (stack : OneHot)
    (bound : OneHotBound stack s) (low : 1 ≤ stack.low) (nonempty : stack.entries ≠ []) :
    RecordingStage s t (Universal.readOod stack) (fun q b => ∃ z, q.1 = eqEval z ∧ ListBound z b ∧
      z.length = stack.high ∧ ValBound q.2 b) := by
  have point : Stage s t (oodPoint stack) (fun q b => ListBound q.1 b ∧ ValBound q.2 b) := by
    rw [show oodPoint stack = (do
      let m ← liftM stack.mask
      let z ← switchedSamples m
      let v ← Transcript.nextScalar
      pure (z, v)) from rfl]
    refine (Stage.liftBuild ht (maskPrefix_replay hs stack bound)).bind ?_
    rintro m u b hb sb hu ⟨hm, above, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, stack.low = j + 1 := ⟨stack.low - 1, by omega⟩
    rw [hj, List.replicate_succ, List.cons_append] at hm ⊢
    refine (firstSamples_stage hb hu _ fun y hy => hm y (by simp [hy])).stage.bind
      fun z v d hd bd hv ⟨hz, _⟩ => ?_
    exact (nextScalar_stage hd hv).bind fun x v' e he ed hv' hx => Stage.pure he hv' ⟨hz.lift ed, hx⟩
  rw [readOod_point]
  refine (point.recording.withRun fun a u b run => (oodPoint_length stack nonempty).run run).bind
    fun q u b hb sb hu ⟨⟨hz, hv⟩, len⟩ => (Stage.pure hb hu ⟨q.1, rfl, hz, len, hv⟩).recording

end VerifierCircuit.Proof
