module

public import VerifierCircuit.Proof.FinishUForms
public import VerifierCircuit.Proof.SwitchFront
import Batteries.Control.Lemmas

/-! # The front words over the transcript steps of the walk of a range

Each transcript step of the walk of a range keeps the front words allocated (`allocatedRulesU`) and backed
(`backedRulesU`). The scalar read with padding pushes three new front words on both branches and observes them. A
switched step keeps the front words backed where its step flushes the sponge, since the selection of the sponge needs
the same pending tags on both sides, so the queue at its start is empty.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

attribute [local instance] growthInvariant

/-- Each front word of the transcript is a cell of the builder. -/
def AllocatedFront (b : Builder) (t : Transcript) : Prop := ∀ j ∈ t.front, j < b.values.size

private theorem observe_run {s b : Builder} {t u : Transcript} {v : Val}
    (run : ((Transcript.observe v).run t).run s = some (((),u),b)) :
    ∃ p, (t.sponge.absorb v 1).run s = some (p,b) ∧ u = {t with sponge := p} := by
  simp only [Transcript.observe,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,StateT.run_monadLift,
      pure_bind,bind_assoc] at run
  obtain ⟨⟨p,c⟩,absorb,h⟩ := Option.bind_eq_some_iff.mp run
  cases h
  exact ⟨p,absorb,rfl⟩

/-- The read of `nextScalarOr` inside a switched step that is off. -/
private def pad (padding : E) : Walk Val := do
  let ws ← (words padding).mapM fun limb => do
    let w ← Word.free limb
    modify fun t => { t with front := t.front.push w }
    return w
  pure (Val.fromLimbs ws)

private theorem pad_run (padding : E) (t : Transcript) (s : Builder) :
    ((pad padding).run t).run s = (((words padding).mapM Word.free).run s).map fun (ws, b) =>
      ((Val.fromLimbs ws, { t with front := t.front ++ ws.toArray }), b) := by
  simp [pad, words, mapM_vector_three, Word.free, StateT.run_bind, ← Array.append_singleton, Array.append_assoc]

private theorem nextScalarOr_eq (padding : E) : Transcript.nextScalarOr padding = do
    let t ← get
    let v ← (if t.reads then Transcript.next else pad padding)
    Transcript.observe v
    return v := by
  unfold Transcript.nextScalarOr pad
  congr 1
  funext t
  split <;> simp only [bind_assoc, pure_bind]

/-- The first read of `nextScalarOr` pushes three new cells to the front words and keeps the sponge. -/
private theorem scalarOr_first (padding : E) {reads : Bool} {s b : Builder} {t u : Transcript} {v : Val}
    (run : ((if reads then Transcript.next else pad padding).run t).run s = some ((v,u),b)) :
    ∃ d : Ext, v = .fromLimbs d ∧ u.sponge = t.sponge ∧ u.front.toList = t.front.toList ++ d.toList ∧
      RecordingGrowth s b ∧ ∀ i ∈ d.toList, i < b.values.size := by
  split at run
  · have g := (next_ports t).eq run
    cases run
    exact ⟨_,rfl,rfl,by simp [List.append_assoc],g,by simp +arith⟩
  · rw [pad_run] at run
    obtain ⟨⟨ws,e⟩,frees,eq⟩ := Option.map_eq_some_iff.mp run
    cases eq
    exact ⟨ws,rfl,rfl,by rw [Array.toList_append]; rfl,(keepPorts_vec _ KeepsPorts.free).eq frees,
      fun i hi => (free_vector_range frees i hi).2⟩

/-- Both branches of `nextScalarOr` push three new cells to the front words and observe them. -/
theorem scalarOr_parts (padding : E) {s b : Builder} {t u : Transcript} {v : Val}
    (run : ((Transcript.nextScalarOr padding).run t).run s = some ((v,u),b)) :
    ∃ d c p, v = .fromLimbs d ∧ RecordingGrowth s c ∧ (∀ i ∈ d.toList, i < c.values.size) ∧
      (t.sponge.absorb v 1).run c = some (p,b) ∧ u.sponge = p ∧ u.front.toList = t.front.toList ++ d.toList := by
  rw [nextScalarOr_eq] at run
  obtain ⟨t',q,s',read,run⟩ := splitRecordedWalk _ _ run
  cases read
  obtain ⟨y,q,c,first,rest⟩ := splitRecordedWalk _ _ run
  obtain ⟨⟨⟩,q',c',seen,last⟩ := splitRecordedWalk _ _ rest
  cases last
  obtain ⟨p,absorb,rfl⟩ := observe_run seen
  obtain ⟨d,rfl,sponge,front,g,fresh⟩ := scalarOr_first padding first
  exact ⟨d,c,p,rfl,g,fresh,sponge ▸ absorb,rfl,front⟩

theorem reject_kept {P : Builder → Transcript → Prop} (h : ∀ {s t c}, P s t → P s {t with cursor := c}) :
    WalkPost P P Transcript.reject :=
  ⟨fun hp run => by cases run; exact h hp⟩

section Allocated

private local instance : PortActions Walk := preserving AllocatedFront

private theorem word_alloc : PortsKept Transcript.word := by
  constructor; rintro s b t u v h run
  cases run
  intro j hj
  rcases Array.mem_push.mp hj with old | rfl
  · exact (h j old).trans_le (by simp)
  · simp

private theorem next_alloc : PortsKept Transcript.next :=
  PortActions.bind word_alloc fun _ => PortActions.bind word_alloc fun _ => PortActions.bind word_alloc fun _ =>
    PortActions.pure _

private theorem observe_alloc (v : Val) : PortsKept (Transcript.observe v) := by
  constructor; intro s b t u x ht run
  obtain ⟨p,absorb,rfl⟩ := observe_run run
  exact fun j hj => (ht j hj).trans_le ((absorb_ports t.sponge v 1).eq absorb).size

private theorem scalar_alloc : PortsKept Transcript.nextScalar :=
  PortActions.bind next_alloc fun v => PortActions.bind (observe_alloc v) fun _ => PortActions.pure v

private theorem digest_alloc : PortsKept Transcript.nextDigest :=
  PortActions.bind word_alloc fun _ => PortActions.bind word_alloc fun _ => PortActions.bind word_alloc fun _ =>
    PortActions.bind word_alloc fun _ => PortActions.bind (observe_alloc _) fun _ =>
      PortActions.bind (observe_alloc _) fun _ => PortActions.pure _

private theorem sample_alloc : PortsKept Transcript.sample := by
  constructor; intro s b t u x ht run
  have g := ((sample_ports t).eq run).size
  simp only [Transcript.sample,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
    StateT.run_monadLift,pure_bind,bind_assoc] at run
  obtain ⟨⟨⟨_,_⟩,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp run
  cases h; exact fun j hj => (ht j hj).trans_le g

private theorem grind_alloc (n : Nat) : PortsKept (Transcript.grindCheck n) := by
  unfold Transcript.grindCheck
  split
  · exact PortActions.pure _
  · apply PortActions.bind next_alloc; intro v
    constructor; intro s b t u x ht run
    simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_monadLift,pure_bind,bind_assoc] at run
    obtain ⟨⟨⟨j,sp⟩,c⟩,hr,done⟩ := Option.bind_eq_some_iff.mp run
    change ((((fun _ : List Val => ()) <$> (liftM (bits j n) : Walk _)).run {t with sponge := sp}).run c) = _ at done
    simp only [StateT.run_map,StateT.run_monadLift,StateT.run_bind,StateT.run_pure] at done
    cases read : (bits j n).run c with
    | none => simp [read] at done
    | some pair =>
      obtain ⟨ys,e⟩ := pair; simp [read] at done; obtain ⟨rfl,rfl⟩ := done
      exact fun k hk => (ht k hk).trans_le (((nonce_ports _ _).eq hr).size.trans ((bits_ports j n).eq read).size)

private theorem scalarOr_alloc (padding : E) : PortsKept (Transcript.nextScalarOr padding) := by
  constructor; intro s b t u x ht run
  obtain ⟨d,c,p,rfl,g,fresh,absorb,-,front⟩ := scalarOr_parts padding run
  have last := ((absorb_ports _ _ 1).eq absorb).size
  intro j hj
  rcases List.mem_append.mp (front ▸ Array.mem_toList_iff.mpr hj) with old | new
  · exact (ht j (Array.mem_toList_iff.mp old)).trans_le (g.size.trans last)
  · exact (fresh j new).trans_le last

/-- Each transcript step of the walk of a range keeps the front words allocated. -/
instance allocatedRulesU : TranscriptRulesU growthInvariant (preserving AllocatedFront) where
  liftBuild h := WalkPost.liftBuild fun ht r j hj => (ht j hj).trans_le (h.eq r).size
  scalar := scalar_alloc
  digest := digest_alloc
  sample := sample_alloc
  grind := grind_alloc
  fail := ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩
  guardWalk := post_guard AllocatedFront
  switched sel keep := fun _ h each => switched_allocated sel keep h each
  nextScalarOr := scalarOr_alloc
  reject := reject_kept (P := AllocatedFront) fun h => h

end Allocated

/-- Each transcript step of the walk of a range keeps the front words backed. A switched step starts from an empty
queue, since its step flushes the sponge and the selection of the sponge keeps the pending tags. -/
instance backedRulesU : TranscriptRulesU growthInvariant (preserving FrontBacked) where
  toTranscriptRules := backedRules
  switched sel keep := fun flush h each => by
    constructor; intro s b tr u x hq run
    by_cases one : sel = .constant 1
    · subst one; rw [switched_one] at run; exact h.run hq run
    by_cases zero : sel = .constant 0
    · subst zero; rw [switched_zero] at run; cases run; exact hq
    have empty : tr.sponge.pending = [] := by
      obtain ⟨y,v,c,sp,d,hr,hs,-,-⟩ := switched_run one zero run
      obtain ⟨tr',v',r,sponge,-,sponge',-⟩ := readIf_step hr
      have done : v'.sponge.pending = [] := flush.run (sponge ▸ ⟨hq.queue.rate,hq.queue.ground⟩) r
      have tags := (Mux.sponge_run hs).1
      rw [sponge',done] at tags
      simpa using tags.symm
    exact (switched_backed sel keep h each).run ⟨hq,empty⟩ run
  nextScalarOr padding := ⟨fun ht run => by
    obtain ⟨d,c,p,rfl,g,-,absorb,sponge,front⟩ := scalarOr_parts padding run
    obtain ⟨queue,keep⟩ := absorb_backs ht.queue absorb
    refine ⟨sponge ▸ queue,fun i hi => sponge ▸ keep i ?_⟩
    rcases List.mem_append.mp (front ▸ Array.mem_toList_iff.mpr hi) with old | new
    · exact .inl (Or.imp_left g.covered (ht.words i (Array.mem_toList_iff.mp old)))
    · exact .inr new⟩
  reject := reject_kept (P := FrontBacked) fun h => ⟨h.queue,h.words⟩

end VerifierCircuit.Proof
