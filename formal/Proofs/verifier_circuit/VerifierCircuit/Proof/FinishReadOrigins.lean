module

import VerifierCircuit.Proof.FinishFrontCoverage
public import VerifierCircuit.Proof.FinishQueue

@[expose] public section
namespace VerifierCircuit.Proof
open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
attribute [local instance] growthInvariant

/-- All previously buffered words are still recorded or buffered at the new transcript. -/
structure BufferedStep (s : Builder) (tr : Transcript) (b : Builder) (u : Transcript) : Prop where
  queue : QueueReady u.sponge
  keep : ∀ w, Backed s tr.sponge w → Backed b u.sponge w

theorem BufferedStep.trans {s tr b u e v} (first : BufferedStep s tr b u) (last : BufferedStep b u e v) :
    BufferedStep s tr e v := ⟨last.queue,fun w old => last.keep w (first.keep w old)⟩

theorem BufferedStep.lift {s tr b u e} (h : BufferedStep s tr b u) (g : RecordingGrowth b e) :
    BufferedStep s tr e u := ⟨h.queue,fun w old => backed_lift g (h.keep w old)⟩

def BufferedVal (s : Builder) (tr : Transcript) (v : Val) : Prop :=
  ∃ d, v = Val.fromLimbs d ∧ ∀ w ∈ d.toList, Backed s tr.sponge w

theorem BufferedVal.step {s tr v b u} (h : BufferedVal s tr v) (g : BufferedStep s tr b u) : BufferedVal b u v :=
  let ⟨d,eq,ws⟩ := h; ⟨d,eq,fun w m => g.keep w (ws w m)⟩

theorem observeClear {s b : Builder} {tr u : Transcript} {d : Ext}
    (re : ((Transcript.observe (.fromLimbs d)).run tr).run s = some (((),u),b)) : u.sponge.ground = none := by
  simp only [Transcript.observe,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,StateT.run_monadLift,
      pure_bind,bind_assoc] at re
  obtain ⟨⟨p,c⟩,obs,last⟩ := Option.bind_eq_some_iff.mp re
  cases last
  cases h : tr.sponge.ground with
  | some v => simp [Sponge.absorb,h,StateT.run_failure,Option.failure_eq_none] at obs
  | none =>
    by_cases full : tr.sponge.pending.length = 4
    · simp only [Sponge.absorb,h,Option.isNone_none,guard_true,pure_bind,full,ite_true] at obs
      obtain ⟨⟨sp,e⟩,rd,last⟩ := Option.bind_eq_some_iff.mp obs
      cases last; exact (duplex_pending rd).2.trans h
    · simp [Sponge.absorb,h,full] at obs
      obtain ⟨rfl,rfl⟩ := obs; rfl

/-- A successful scalar read has three buffered limbs, preserves earlier buffered words and clears any held
challenge. -/
theorem buffered_scalar {s b : Builder} {tr u : Transcript} {v : Val} (queue : QueueReady tr.sponge)
    (run : (Transcript.nextScalar.run tr).run s = some ((v,u),b)) :
    BufferedStep s tr b u ∧ BufferedVal b u v ∧ u.sponge.ground = none := by
  obtain ⟨x,p,c,read,rest⟩ := seqWalk (f := Transcript.next) run
  obtain ⟨d,rfl,sp,_⟩ := next_cells read
  obtain ⟨⟨⟩,p',c',obs,done⟩ := seqWalk (f := Transcript.observe _) rest
  cases done
  obtain ⟨qu,_,keep⟩ := observe_words (sp ▸ queue) obs
  exact ⟨⟨qu,fun w h => keep w (.inl (sp ▸ backed_lift ((next_ports tr).eq read) h))⟩,
    ⟨d,rfl,fun w m => keep w (.inr m)⟩,observeClear obs⟩

private theorem scalarList (xs : List Nat) {s b : Builder} {tr u : Transcript} {vs : List Val}
    (q : QueueReady tr.sponge)
    (run : (((xs.mapM fun _ => Transcript.nextScalar).run tr).run s) = some ((vs,u),b)) :
    BufferedStep s tr b u ∧ (∀ v ∈ vs, BufferedVal b u v) ∧ (tr.sponge.ground = none → u.sponge.ground = none) := by
  induction xs generalizing s tr vs with
  | nil => cases run; exact ⟨⟨q,fun _ => id⟩,by simp,id⟩
  | cons k ks ih =>
    rw [List.mapM_cons] at run
    obtain ⟨a,x,c,head,rest⟩ := seqWalk run
    obtain ⟨as,y,e,tail,last⟩ := seqWalk rest
    cases last
    obtain ⟨before,first,clear⟩ := buffered_scalar q head
    obtain ⟨after,words,empty⟩ := ih before.queue tail
    exact ⟨before.trans after,by simpa only [List.forall_mem_cons] using And.intro (first.step after) words,
        fun _ => empty clear⟩

theorem buffered_scalars (n : Nat) {s b : Builder} {tr u : Transcript} {vs : List Val} (q : QueueReady tr.sponge)
    (run : ((Transcript.nextScalars n).run tr).run s = some ((vs,u),b)) :
    BufferedStep s tr b u ∧ (∀ v ∈ vs, BufferedVal b u v) ∧ (tr.sponge.ground = none → u.sponge.ground = none) :=
  scalarList _ q run

theorem buffered_digest {s b : Builder} {tr u : Transcript} {d : Digest} (q : QueueReady tr.sponge)
    (run : (Transcript.nextDigest.run tr).run s = some ((d,u),b)) :
    BufferedStep s tr b u ∧ ∀ w ∈ d.toList, Backed b u.sponge w := by
  let lo (r : Digest) : Ext := #v[r[0],r[1],0]
  let hi (r : Digest) : Ext := #v[r[2],r[3],0]
  have form : Transcript.nextDigest =
      (do let r ← readFour; Transcript.observe (.fromLimbs (lo r)); Transcript.observe (.fromLimbs (hi r)); pure r) :=
      by
    simp only [readFour,Transcript.nextDigest,bind_assoc,pure_bind,lo,hi]
  rw [form] at run
  obtain ⟨r,p,c,read,more⟩ := seqWalk (f := readFour) run
  obtain ⟨⟨⟩,x,a,obs,more⟩ := seqWalk (f := Transcript.observe _) more
  obtain ⟨⟨⟩,y,e,obs',last⟩ := seqWalk (f := Transcript.observe _) more
  cases last
  obtain ⟨sp,_⟩ := four_cells read
  obtain ⟨qu,_,keep⟩ := observe_words (sp ▸ q) obs
  obtain ⟨qu',_,keep'⟩ := observe_words qu obs'
  refine ⟨⟨qu',fun w h => keep' w (.inl (keep w (.inl (sp ▸ backed_lift (four_growth read) h))))⟩,?_⟩
  intro w m
  exact (digest_parts d w m).elim (fun h => keep' w (.inl (keep w (.inr h)))) (fun h => keep' w (.inr h))

theorem sample_covers_inputs {s b : Builder} {tr u : Transcript} {v : Val} (q : QueueReady tr.sponge)
    (run : (Transcript.sample.run tr).run s = some ((v,u),b)) :
    BufferedStep s tr b u ∧ ∀ w, Backed s tr.sponge w → CoveredWord b w := by
  simp only [Transcript.sample,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,StateT.run_monadLift,
      pure_bind,bind_assoc] at run
  obtain ⟨⟨⟨c,p⟩,a⟩,pick,last⟩ := Option.bind_eq_some_iff.mp run
  cases last
  obtain ⟨empty,covered⟩ := sample_flushes q pick
  exact ⟨⟨⟨by simp [empty],fun _ => empty⟩,fun w h => .inl (covered w h)⟩,covered⟩

end VerifierCircuit.Proof
