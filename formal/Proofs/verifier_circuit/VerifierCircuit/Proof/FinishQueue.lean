module

public import VerifierCircuit.Proof.FinishSpongeWires
public import VerifierCircuit.Proof.FinishRecording
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishUFlushes

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

attribute [local instance] growthInvariant

/-- A front limb is either already in the circuit or waiting in the duplex input queue. -/
def Backed (b : Builder) (p : Sponge) (i : Word) : Prop :=
  CoveredWord b i ∨ ∃ d k, (Val.fromLimbs d,k) ∈ p.pending ∧ i ∈ d.toList

structure QueueReady (p : Sponge) : Prop where
  rate : p.pending.length ≤ 4
  ground : p.ground ≠ none → p.pending = []

structure FrontBacked (b : Builder) (t : Transcript) : Prop where
  queue : QueueReady t.sponge
  words : ∀ i ∈ t.front, Backed b t.sponge i

theorem duplex_flush {p q : Sponge} {b c : Builder} (rate : p.pending.length ≤ 4)
    (run : p.duplex.run b = some (q,c)) {i : Word} (h : Backed b p i) : CoveredWord c i := by
  rcases h with old | ⟨d,k,mem,hi⟩
  · exact ((show KeepsPorts _ from duplex_ports p).eq run).covered old
  · exact (duplex_pending_covered rate run).1 d k mem i hi

private theorem append_pending {p : Sponge} {b : Builder} {d : Ext} {k : UInt64} {i : Word}
    (h : Backed b p i ∨ i ∈ d.toList) : Backed b {p with pending := p.pending ++ [(Val.fromLimbs d,k)]} i := by
  rcases h with (covered | ⟨e,t,found,inside⟩) | new
  · exact .inl covered
  · exact .inr ⟨e,t,List.mem_append_left _ found,inside⟩
  · exact .inr ⟨d,k,List.mem_append_right _ (by simp),new⟩

theorem absorb_backs {p q : Sponge} {b c : Builder} {d : Ext} {k : UInt64} (hp : QueueReady p)
    (run : (p.absorb (.fromLimbs d) k).run b = some (q,c)) :
    QueueReady q ∧ ∀ i, Backed b p i ∨ i ∈ d.toList → Backed c q i := by
  cases ground : p.ground with
  | some v => simp [Sponge.absorb,ground,Option.failure_eq_none] at run
  | none =>
    by_cases full : p.pending.length = 4
    · simp only [Sponge.absorb,ground,Option.isNone_none,guard_true,pure_bind,full,ite_true,StateT.run_bind] at run
      obtain ⟨⟨sp,t⟩,duplex,done⟩ := Option.bind_eq_some_iff.mp run
      cases done
      obtain ⟨flushed,same⟩ := duplex_pending duplex
      exact ⟨⟨by simp [flushed],by simp [same,ground]⟩,fun i h =>
        append_pending (h.imp_left (fun hi => Or.inl (duplex_flush hp.rate duplex hi)))⟩
    · simp [Sponge.absorb,ground,full] at run
      obtain ⟨rfl,rfl⟩ := run
      refine ⟨⟨?_,by simp⟩,fun _ => append_pending⟩
      simp only [List.length_append,List.length_singleton]; have := hp.rate; omega

theorem sample_flushes {p q : Sponge} {b c : Builder} {v : Val} (hp : QueueReady p)
    (run : p.sample.run b = some ((v,q),c)) :
    q.pending = [] ∧ ∀ i, Backed b p i → CoveredWord c i := by
  cases grd : p.ground with
  | some a =>
    simp [Sponge.sample,grd] at run
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := run
    have empty := hp.ground (by simp [grd])
    refine ⟨empty,?_⟩
    rintro i (old | ⟨_,_,h,_⟩)
    · exact old
    · simp [empty] at h
  | none =>
    simp only [Sponge.sample,grd,StateT.run_bind] at run
    obtain ⟨⟨sp,t⟩,flushed,h⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨v',b'⟩,challenge,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨(duplex_pending flushed).1,fun _ old =>
      ((show KeepsPorts _ from challenge_ports sp).eq challenge).covered (duplex_flush hp.rate flushed old)⟩

theorem nonce_flushes {p q : Sponge} {b c : Builder} {d : Ext} {j : Word} (hp : QueueReady p)
    (run : (p.absorbNonce (.fromLimbs d)).run b = some ((j,q),c)) :
    q.pending = [] ∧ ∀ i, Backed b p i ∨ i ∈ d.toList → CoveredWord c i := by
  simp only [Sponge.absorbNonce,StateT.run_bind] at run
  obtain ⟨⟨sp,t⟩,absorb,h⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨sp',u⟩,flush,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨v,c'⟩,challenge,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  obtain ⟨ready,back⟩ := absorb_backs hp absorb
  exact ⟨(duplex_pending flush).1,fun i h =>
    ((show KeepsPorts _ from challenge_ports sp').eq challenge).covered (duplex_flush ready.rate flush (back i h))⟩

end VerifierCircuit.Proof
