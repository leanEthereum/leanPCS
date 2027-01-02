module

public import VerifierCircuit.Proof.FinishTracePrefixReady
import VerifierCircuit.Proof.FinishRowCheck
import Batteries.Control.Lemmas

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem valueStep {I : Builder → Prop} (v : Val) (s : Builder) : StateStep I s v.value (fun _ _ => True) :=
  ⟨fun hs run => by cases run; exact ⟨hs, le_rfl, trivial⟩⟩

theorem freeValStep (v : E) (s : Builder) : ReadyStep s (Val.free v) ValBound := by
  unfold Val.free; rw [← bind_pure_comp]
  apply (StateStep.mapVector _ (P := fun i b => i < b.values.size) (fun h sz => h.trans_le sz)
    (fun x _ t _ => readyFree x t)).bind
  intro d _ _ _ hd; exact .pure (fun _ e => by cases e; exact hd)

/-- Readiness of a walk also covers the sponge state handed to its continuation. -/
structure ReadyWalk {α : Type} (s : Builder) (t : Transcript) (f : Walk α) (post : α → Builder → Prop) : Prop where
  run : ∀ {x u b}, FinishReady s → SpongeBound t.sponge s → (f.run t).run s = some ((x,u),b) →
    FinishReady b ∧ s.values.size ≤ b.values.size ∧ SpongeBound u.sponge b ∧ post x b

theorem ReadyWalk.pure {α : Type} {s t} {a : α} {P : α → Builder → Prop} (ha : P a s) :
    ReadyWalk s t (pure a) P := ⟨fun hs ht run => by cases run; exact ⟨hs,le_rfl,ht,ha⟩⟩

theorem ReadyWalk.liftBuild {α : Type} {s t} {f : Build α} {P : α → Builder → Prop} (h : ReadyStep s f P) :
    ReadyWalk s t (liftM f) P := by
  constructor; intro a u b hs ht run
  change (f.run s).bind _ = _ at run
  obtain ⟨⟨v,c⟩,r,done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  obtain ⟨good,sz,post⟩ := h.run hs r
  exact ⟨good,sz,spongeBound_grow ht sz,post⟩

theorem ReadyWalk.bind {α β : Type} {s t} {f : Walk α} {g : α → Walk β} {P : α → Builder → Prop}
    {Q : β → Builder → Prop} (a : ReadyWalk s t f P)
    (b : ∀ x u c, s.values.size ≤ c.values.size → P x c → ReadyWalk c u (g x) Q) :
    ReadyWalk s t (f >>= g) Q := by
  constructor; intro _ _ _ hs ht run
  change ((f.run t).run s).bind _ = _ at run
  obtain ⟨⟨⟨x,u⟩,c⟩,one,two⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨hc,sz,hu,hx⟩ := a.run hs ht one
  obtain ⟨hd,more,hv,hy⟩ := (b x u c sz hx).run hc hu two
  exact ⟨hd,sz.trans more,hv,hy⟩

theorem nextRaw (s t) : ReadyWalk s t Transcript.next ValBound := by
  constructor; intro v u b hs ht run
  have growth := KeepsPorts.eq (inv := growthInvariant) (next_ports (inv := growthInvariant) t) run
  have before : AllocationForest s := ⟨{hs.allocated with},hs.downward,by simp [Circuit.slots],hs.zero,hs.one⟩
  have after := growth.allocationForest before
  have same : b.circuit = s.circuit := by cases run; rfl
  refine ⟨⟨{after.allocated with},after.downward,fun j hj => ?_,after.zero,after.one⟩,growth.size,?_,?_⟩
  · have old := hs.slots j (same ▸ hj)
    rw [after.allocated.size]; exact (hs.allocated.size ▸ old).trans_le growth.size
  · cases run; exact spongeBound_grow ht growth.size
  · cases run; rintro _ ⟨⟩ j hj
    simp at hj
    rcases hj with rfl|rfl|rfl <;> simp
    exact (show ∀ k : Nat, k < k+1+1+1 by omega) _

theorem absorbForWalk {s : Builder} {p : Sponge} (hp : SpongeBound p s) {v : Val}
    (hv : ValBound v s) (tag : UInt64) : ReadyStep s (p.absorb v tag) (fun q b => SpongeBound q b) := by
  cases hg : p.ground with
  | some x => constructor; intro _ _ _ run; simp [Sponge.absorb,hg,StateT.run_failure,Option.failure_eq_none] at run
  | none =>
    simp only [Sponge.absorb,hg,Option.isNone_none,guard_true,pure_bind]
    split
    · apply (duplex_inputs (I := FinishReady) hp).bind; intro q _ _ sz hq
      exact .pure ⟨hq.state,fun x hx => (List.mem_append.mp hx).elim (hq.pending x)
        (fun m => (List.mem_singleton.mp m) ▸ valBound_grow hv sz),hq.ground⟩
    · exact .pure ⟨hp.state,fun x hx => (List.mem_append.mp hx).elim (hp.pending x)
        (fun m => (List.mem_singleton.mp m) ▸ hv),by simp⟩

theorem observe (t : Transcript) {s : Builder} (v : Val) (hv : ValBound v s) :
    ReadyWalk s t (Transcript.observe v) (fun _ _ => True) := by
  constructor; rintro ⟨⟩ u b hs ht run
  simp only [Transcript.observe,StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
    StateT.run_monadLift,pure_bind,bind_assoc] at run
  obtain ⟨⟨p,c⟩,r,done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  obtain ⟨good,sz,hp⟩ := (absorbForWalk ht hv 1).run hs r
  exact ⟨good,sz,hp,trivial⟩

theorem nextScalar_ready (s t) : ReadyWalk s t Transcript.nextScalar ValBound := by
  apply (nextRaw s t).bind; intro v u b _ hv
  apply (observe u v hv).bind; intro _ _ _ sz _; exact .pure (valBound_grow hv sz)

theorem ReadyWalk.mapList {α β : Type} {s t} (xs : List α) {f : α → Walk β} {P : β → Builder → Prop}
    (grow : ∀ {x b c}, P x b → b.values.size ≤ c.values.size → P x c)
    (each : ∀ a ∈ xs, ∀ b u, s.values.size ≤ b.values.size → ReadyWalk b u (f a) P) :
    ReadyWalk s t (xs.mapM f) (fun ys c => ∀ y ∈ ys, P y c) := by
  induction xs generalizing s t with
  | nil => exact .pure (by simp)
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply (each x (by simp) s t le_rfl).bind; intro y _ b sz hy
    apply (ih (fun a ha c u bc => each a (.tail _ ha) c u (sz.trans bc))).bind
    intro ys _ _ more hys
    exact .pure (fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ grow hy more) (hys v))

end VerifierCircuit.Proof
