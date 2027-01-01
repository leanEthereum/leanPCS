module

public import VerifierCircuit.Proof.FinishUForms
public import VerifierCircuit.Proof.Switch
public import Spec.VerifierCircuit.Universal.Bus
import Batteries.Control.Lemmas

/-! # The switched steps of the front flush the sponge

Each transcript step of the walk of a range keeps a ready queue (`queueRules`). Each switched step body of the front
ends with a sample, so it ends with no pending value (`Flushes`): the sample of the out-of-domain point
(`flushes_sample`), the round of the switched sumcheck (`flushes_round`), the children of a bus GKR step
(`flushes_children`) and a bus GKR layer (`flushes_layer`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A walk keeps a ready queue. -/
abbrev QueueKept {α : Type} (f : Walk α) : Prop := SpongePost QueueOk QueueOk f

/-- The walks that keep a ready queue, as port actions, for the list and loop rules of `FinishPortActions`. -/
@[instance_reducible] def queueActions : PortActions Walk where
  keeps := QueueKept
  pure := SpongePost.pure
  bind := SpongePost.bind

theorem duplex_pending {p q : Sponge} {b c : Builder} (run : p.duplex.run b = some (q,c)) :
    q.pending = [] ∧ q.ground = p.ground := by
  simp only [Sponge.duplex,StateT.run_bind] at run
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp h
  cases done; exact ⟨rfl,rfl⟩

private theorem empty_ok {p : Sponge} (h : p.pending = []) : QueueOk p := ⟨by simp [h],fun _ => h⟩

private theorem absorb_ok {p q : Sponge} {b c : Builder} {v : Val} {k : UInt64} (hp : QueueOk p)
    (run : (p.absorb v k).run b = some (q,c)) : QueueOk q := by
  cases ground : p.ground with
  | some _ => simp [Sponge.absorb,ground,Option.failure_eq_none] at run
  | none =>
    by_cases full : p.pending.length = 4
    · simp only [Sponge.absorb,ground,Option.isNone_none,guard_true,pure_bind,full,ite_true,StateT.run_bind] at run
      obtain ⟨⟨sp,t⟩,duplex,done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      obtain ⟨flushed,same⟩ := duplex_pending duplex
      exact ⟨by simp [flushed],by simp [same,ground]⟩
    · simp [Sponge.absorb,ground,full] at run
      obtain ⟨rfl,rfl⟩ := run
      refine ⟨?_,by simp⟩
      simp only [List.length_append,List.length_singleton]; have := hp.1; omega

/-- A walk that keeps the sponge keeps each predicate of it. -/
private theorem sponge_kept {P : Sponge → Prop} {α : Type} {f : Walk α}
    (h : ∀ {s b t u a}, (f.run t).run s = some ((a,u),b) → u.sponge = t.sponge) : SpongePost P P f :=
  ⟨fun hp run => by rw [h run]; exact hp⟩

private theorem word_queue : QueueKept Transcript.word := sponge_kept fun run => by cases run; rfl

private theorem next_queue : QueueKept Transcript.next := sponge_kept fun run => by cases run; rfl

private theorem observe_queue (v : Val) : QueueKept (Transcript.observe v) := by
  constructor; intro s b t u x ht run
  simp only [Transcript.observe,StateT.run_bind,StateT.run_get,StateT.run_monadLift,StateT.run_set,
    pure_bind,bind_assoc] at run
  obtain ⟨⟨_,_⟩,absorb,h⟩ := Option.bind_eq_some_iff.mp run
  cases h; exact absorb_ok ht absorb

private theorem scalar_queue : QueueKept Transcript.nextScalar :=
  SpongePost.bind next_queue fun v => SpongePost.bind (observe_queue v) fun _ => SpongePost.pure v

private theorem digest_queue : QueueKept Transcript.nextDigest := by
  unfold Transcript.nextDigest
  exact SpongePost.bind word_queue fun _ => SpongePost.bind word_queue fun _ => SpongePost.bind word_queue fun _ =>
    SpongePost.bind word_queue fun _ => SpongePost.bind (observe_queue _) fun _ =>
      SpongePost.bind (observe_queue _) fun _ => SpongePost.pure _

private theorem sample_run {s b : Builder} {t u : Transcript} {v : Val}
    (run : (Transcript.sample.run t).run s = some ((v,u),b)) :
    ∃ q, t.sponge.sample.run s = some ((v,q),b) ∧ u = { t with sponge := q } := by
  simp only [Transcript.sample,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
    StateT.run_monadLift,pure_bind,bind_assoc] at run
  obtain ⟨⟨⟨c,p⟩,a⟩,sample,h⟩ := Option.bind_eq_some_iff.mp run
  cases h; exact ⟨p,sample,rfl⟩

/-- A sample from a ready queue ends with no pending value. -/
theorem flushes_sample : Flushes Transcript.sample := by
  constructor; intro s b t u v ht run
  obtain ⟨q,sample,rfl⟩ := sample_run run
  cases grd : t.sponge.ground with
  | some a =>
    simp only [Sponge.sample,grd] at sample
    cases sample; exact ht.2 (by simp [grd])
  | none =>
    simp only [Sponge.sample,grd,StateT.run_bind] at sample
    obtain ⟨⟨sp,c⟩,flushed,h⟩ := Option.bind_eq_some_iff.mp sample
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact (duplex_pending flushed).1

private theorem sample_queue : QueueKept Transcript.sample := ⟨fun ht run => empty_ok (flushes_sample.run ht run)⟩

private theorem grind_queue (n : Nat) : QueueKept (Transcript.grindCheck n) := by
  unfold Transcript.grindCheck
  split
  · exact SpongePost.pure ()
  · refine SpongePost.bind next_queue fun v => ?_
    constructor; intro s b t u x ht run
    simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_monadLift,pure_bind,bind_assoc] at run
    obtain ⟨⟨⟨j,sp⟩,c⟩,nonce,done⟩ := Option.bind_eq_some_iff.mp run
    have flushed : sp.pending = [] := by
      simp only [Sponge.absorbNonce] at nonce
      obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp nonce
      obtain ⟨⟨q,_⟩,duplex,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h; exact (duplex_pending duplex).1
    change ((((fun _ : List Val => ()) <$> (liftM (bits j n) : Walk _)).run {t with sponge := sp}).run c) = _ at done
    simp only [StateT.run_map,StateT.run_monadLift,StateT.run_bind,StateT.run_pure] at done
    cases read : (bits j n).run c with
    | none => simp [read] at done
    | some pair =>
      obtain ⟨ys,e⟩ := pair; simp [read] at done; obtain ⟨rfl,rfl⟩ := done
      exact empty_ok flushed

private theorem get_queue : QueueKept (get : Walk Transcript) := ⟨fun hq run => by cases run; exact hq⟩

private theorem nextScalarOr_queue (padding : E) : QueueKept (Transcript.nextScalarOr padding) := by
  unfold Transcript.nextScalarOr
  simp only [words, mapM_vector_three]
  refine SpongePost.bind get_queue fun t => ?_
  split
  · exact SpongePost.bind next_queue fun v => SpongePost.bind (observe_queue v) fun _ => SpongePost.pure v
  · refine SpongePost.bind (sponge_kept fun run => by cases run; rfl) fun ws => ?_
    exact SpongePost.bind (SpongePost.pure _) fun v => SpongePost.bind (observe_queue v) fun _ => SpongePost.pure v

private theorem switched_queue {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α} (flush : Flushes step)
    (h : QueueKept step) : QueueKept (Transcript.switched sel keep step) := by
  constructor; intro s b t u x ht run
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact h.run ht run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact ht
  obtain ⟨y,v,c,sp,d,hr,hs,-,rfl⟩ := switched_run one zero run
  obtain ⟨tr',v',r,sponge,-,sponge',-⟩ := readIf_step hr
  have empty : v.sponge.pending = [] := by rw [sponge']; exact flush.run (sponge ▸ ht) r
  obtain ⟨tags,keepEmpty,-⟩ := Mux.sponge_run hs
  rw [empty,List.map_nil] at tags
  exact empty_ok (keepEmpty (List.map_eq_nil_iff.mp tags.symm))

/-- Each transcript step of the walk of a range keeps a ready queue. -/
instance queueRules {inv : BuilderInvariant} : TranscriptRulesU inv queueActions where
  liftBuild {_ f} _ := SpongePost.lift f
  scalar := scalar_queue
  digest := digest_queue
  sample := sample_queue
  grind := grind_queue
  fail := ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩
  guardWalk p _ := by
    show QueueKept _
    by_cases hp : p
    · simpa [hp] using SpongePost.pure (P := QueueOk) ()
    · exact ⟨fun _ run => by simp [hp,Option.failure_eq_none] at run⟩
  switched sel keep := fun flush h _ => switched_queue sel keep flush h
  nextScalarOr := nextScalarOr_queue
  reject := ⟨fun hq run => by cases run; exact hq⟩

private theorem nextScalars_queue (n : Nat) : QueueKept (Transcript.nextScalars n) :=
  @keepPorts_list Walk _ _ queueActions _ _ (List.range n) _ fun _ => scalar_queue

private theorem round_queue (count : Nat) (claim : Val) (eq : Option Val) :
    QueueKept (Transcript.sumcheckRoundPoly count claim eq) := by
  unfold Transcript.sumcheckRoundPoly
  split
  · exact SpongePost.bind scalar_queue fun _ => SpongePost.bind (nextScalars_queue _) fun _ =>
      SpongePost.bind (SpongePost.lift _) fun _ => SpongePost.bind (SpongePost.lift _) fun _ => SpongePost.pure _
  · exact SpongePost.bind (nextScalars_queue _) fun _ => SpongePost.bind (SpongePost.lift _) fun _ =>
      SpongePost.bind (SpongePost.lift _) fun _ => SpongePost.bind (SpongePost.lift _) fun _ => SpongePost.pure _

/-- A round of the switched sumcheck ends with its sample, so with no pending value. -/
theorem flushes_round (count : Nat) (claim : Val) (eq : Option Val) : Flushes (do
    let cs ← Transcript.sumcheckRoundPoly count claim eq
    let r ← Transcript.sample
    return (r, ← polyEval cs r)) :=
  SpongePost.bind (round_queue count claim eq) fun _ => SpongePost.bind flushes_sample fun _ =>
    SpongePost.bind (SpongePost.lift _) fun _ => SpongePost.pure _

/-- At least one sample ends with no pending value. -/
theorem flushes_samples {n : Nat} (pos : 0 < n) : Flushes (Transcript.samples n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold Transcript.samples
  simp only [List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil]
  exact SpongePost.bind (@keepPorts_list Walk _ _ queueActions _ _ (List.range k) _ fun _ => sample_queue)
    fun _ => SpongePost.bind (SpongePost.bind flushes_sample fun _ => SpongePost.bind (SpongePost.pure _) fun _ =>
      SpongePost.pure _) fun _ => SpongePost.pure _

/-- The children of a bus GKR step end with the samples of their point, so with no pending value. -/
theorem flushes_children (values : List Val) (claim combiner : Val) {step : Nat} (pos : 0 < step) :
    Flushes (Universal.children values claim combiner step) := by
  unfold Universal.children
  have reads : QueueKept (values.mapM fun value => do
      let v ← liftM value.value
      have padding : Nat → E := fun k => if k = 0 then v else 1
      (List.range (2 ^ step)).mapM fun k => Transcript.nextScalarOr (padding k)) :=
    @keepPorts_list Walk _ _ queueActions _ _ values _ fun _ => SpongePost.bind (SpongePost.lift _) fun _ =>
      @keepPorts_list Walk _ _ queueActions _ _ _ _ fun _ => nextScalarOr_queue _
  exact SpongePost.bind reads fun _ => SpongePost.bind (SpongePost.lift _) fun _ =>
    SpongePost.bind (SpongePost.lift _) fun _ => SpongePost.bind (SpongePost.lift _) fun _ =>
      SpongePost.bind (flushes_samples pos) fun _ => SpongePost.bind (SpongePost.lift _) fun _ => SpongePost.pure _

/-- The switched sumcheck keeps a ready queue. -/
theorem switchedSumcheck_queue (claim : Val) (count : Nat) (rounds : List (Val × Option Val)) :
    QueueKept (switchedSumcheck claim count rounds) := by
  unfold switchedSumcheck
  refine SpongePost.bind (@keepPorts_for Walk _ queueActions _ _ rounds _ _ fun ⟨sel, eq⟩ acc => ?_)
    fun _ => SpongePost.pure _
  exact SpongePost.bind (switched_queue sel _ (flushes_round count acc.1 eq) (SpongePost.bind (round_queue _ _ _)
    fun _ => SpongePost.bind sample_queue fun _ => SpongePost.bind (SpongePost.lift _) fun _ => SpongePost.pure _))
    fun ⟨_, _⟩ => SpongePost.pure _

/-- A bus GKR layer ends with the children of its step, so with no pending value. -/
theorem flushes_layer (even : Val) (values point : List Val) : Flushes (layer even values point) := by
  unfold layer
  refine SpongePost.bind sample_queue fun combiner => SpongePost.bind (SpongePost.lift _) fun claim => ?_
  split
  · exact SpongePost.bind (switchedSumcheck_queue _ _ _) fun ⟨_, _⟩ =>
      SpongePost.bind (flushes_children _ _ _ (by decide)) fun ⟨_, _⟩ => SpongePost.pure _
  · exact ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩

end VerifierCircuit.Proof
