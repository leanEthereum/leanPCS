module

public import VerifierCircuit.Proof.ComposePinsWhirMerkle
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Whir

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- Each value in the ground slot of the sponge is new since word `n`. -/
def Ground (n : Nat) (tr : Transcript) : Prop := ∀ c, tr.sponge.ground = some c → NewVal n c

section
variable {s t : Builder} {tr u : Transcript}

theorem word_frame (st : PinState s) : WEnds s tr Transcript.word (fun w u t => w = s.parent.size ∧ Quiet s t ∧
    t.parent.size = s.parent.size + 1 ∧ Alone t w ∧ u.sponge = tr.sponge) := by
  refine ⟨fun {w u t} run => ?_⟩
  have q := Transcript.word_quiet tr run st.size
  simp [Transcript.word,Transcript.read,Word.free] at run
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := run
  have e := st.size
  refine ⟨e.symm,q,by simp [e],alone_new q st (by omega) (by simp [e]) fun k h => ?_,rfl⟩
  have := st.cached k _ h
  word_omega

theorem next_frame (st : PinState s) : WEnds s tr Transcript.next (fun v u t => Quiet s t ∧
    v = Val.fromLimbs #v[s.parent.size,s.parent.size + 1,s.parent.size + 2] ∧ t.parent.size = s.parent.size + 3 ∧
    (∀ j < 3, Alone t (s.parent.size + j)) ∧ u.sponge = tr.sponge) := by
  unfold Transcript.next
  refine WEnds.bind (word_frame st) fun a u1 t1 ⟨ea,q1,z1,a1,e1⟩ => ?_
  refine WEnds.bind (word_frame (q1.state st)) fun b u2 t2 ⟨eb,q2,z2,a2,e2⟩ => ?_
  refine WEnds.bind (word_frame ((q1.trans q2).state st)) fun c u3 t3 ⟨ec,q3,z3,a3,e3⟩ => ?_
  refine WEnds.pure ⟨q1.trans (q2.trans q3),by rw [ea,eb,ec,z2,z1],by rw [z3,z2,z1],fun j hj => ?_,by rw [e3,e2,e1]⟩
  match j, hj with
  | 0, _ => exact ea ▸ (a1.quiet (q2.trans q3))
  | 1, _ => exact (by rw [eb,z1] at a2; exact a2.quiet q3)
  | 2, _ => exact (by rw [ec,z2,z1] at a3; exact a3)

theorem Ends.guard {p : Prop} [Decidable p] : Ends s (guard p : Build Unit) (fun _ t => p ∧ t = s) := by
  unfold _root_.guard; split
  · exact Ends.pure ⟨by assumption,rfl⟩
  · exact Ends.fail

/-- A duplex keeps the ground slot. Each new state word is cached at the start or new. -/
theorem duplex_frame (sp : Sponge) (st : PinState s) : Ends s sp.duplex (fun sp' t => Quiet s t ∧
    sp'.ground = sp.ground ∧ ∀ w ∈ sp'.state.toList, Made s w) := by
  unfold Sponge.duplex
  refine Ends.bind (Ends.quiet (by repeat quiet_step) st.size fun _ _ q => q) fun groups b1 q1 => ?_
  refine Ends.bind (P := fun out b2 => Quiet b1 b2 ∧ ∀ w ∈ out.toList, Made b1 w)
    ⟨fun h => ⟨keccak_f_quiet _ h (q1.values st.size),keccak_words h (q1.values st.size)⟩⟩ fun out b2 ⟨q2,hw⟩ => ?_
  exact Ends.pure ⟨q1.trans q2,rfl,fun w m => (hw w m).quiet q1⟩

theorem absorb_frame (sp : Sponge) (v : Val) (tag : UInt64) (st : PinState s) :
    Ends s (sp.absorb v tag) (fun sp' t => Quiet s t ∧ sp'.ground = none) := by
  unfold Sponge.absorb
  refine Ends.bind Ends.guard fun _ b1 ⟨hg,e⟩ => ?_
  subst e
  have hn : sp.ground = none := by simpa using hg
  extract_lets jp
  split
  · exact Ends.bind (duplex_frame sp st) fun _ _ ⟨q,g,_⟩ => Ends.pure ⟨q,g.trans hn⟩
  · exact Ends.bind (P := fun sp' t => sp' = sp ∧ t = b1) (Ends.pure ⟨rfl,rfl⟩) fun _ _ ⟨e,f⟩ => by
      subst e f; exact Ends.pure ⟨Quiet.refl _,hn⟩

/-- A challenge has offset zero and new cells or no cells. -/
theorem challenge_frame (sp : Sponge) (st : PinState s) :
    Ends s sp.challenge (fun x t => Quiet s t ∧ NewVal s.parent.size x ∧ x.offset = 0) := by
  refine ⟨fun {x t} run => ?_⟩
  have q := Val.add_quiet _ _ run st.size
  obtain ⟨o,h⟩ := add_cells run st rfl rfl
  refine ⟨q,?_,by rw [o]; simp [Val.fromLimbs]⟩
  rcases h with ⟨n,-⟩ | ⟨-,nw⟩
  · intro c hc; rw [n] at hc; cases hc
  · exact nw

theorem WEnds.liftE {α : Type} {P : α → Builder → Prop} {f : Build α} (h : Ends s f P) :
    WEnds s tr (liftM f) (fun x u t => u = tr ∧ P x t) :=
  WEnds.lift (h.imp fun _ _ p => ⟨rfl,p⟩)

theorem WEnds.get : WEnds s tr (get : Walk Transcript) (fun x u t => x = tr ∧ u = tr ∧ t = s) :=
  ⟨by rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl,rfl⟩⟩

theorem WEnds.set (tr' : Transcript) : WEnds s tr (set tr' : Walk Unit) (fun _ u t => u = tr' ∧ t = s) :=
  ⟨by rintro _ _ _ ⟨⟩; exact ⟨rfl,rfl⟩⟩

theorem observe_frame (v : Val) (st : PinState s) :
    WEnds s tr (Transcript.observe v) (fun _ u t => Quiet s t ∧ u.sponge.ground = none) := by
  unfold Transcript.observe
  refine WEnds.bind WEnds.get fun x u t ⟨e1,e2,e3⟩ => ?_
  subst x u t
  refine WEnds.bind (WEnds.liftE (absorb_frame tr.sponge v 1 st)) fun sp u1 b1 ⟨_,q1,gn⟩ => ?_
  exact (WEnds.set _).imp fun _ _ _ ⟨e1,e2⟩ => by subst e1 e2; exact ⟨q1,gn⟩

theorem nextScalar_frame (st : PinState s) : WEnds s tr Transcript.nextScalar (fun v u t => Quiet s t ∧
    v = Val.fromLimbs #v[s.parent.size,s.parent.size + 1,s.parent.size + 2] ∧ s.parent.size + 3 ≤ t.parent.size ∧
    (∀ j < 3, Alone t (s.parent.size + j)) ∧ u.sponge.ground = none) := by
  unfold Transcript.nextScalar
  refine WEnds.bind (next_frame st) fun v u1 b1 ⟨q1,ev,z1,a1,_⟩ => ?_
  refine WEnds.bind (observe_frame v (q1.state st)) fun _ u2 b2 ⟨q2,gn⟩ => ?_
  exact WEnds.pure ⟨q1.trans q2,ev,by have := q2.size; omega,fun j hj => (a1 j hj).quiet q2,gn⟩

theorem scalars_frame (xs : List Nat) (st : PinState s) : WEnds s tr (xs.mapM fun _ => Transcript.nextScalar)
    (fun vs u t => Quiet s t ∧ vs.length = xs.length ∧ (∀ v ∈ vs, ∃ m, v = Val.fromLimbs #v[m,m + 1,m + 2] ∧
      s.parent.size ≤ m ∧ m + 3 ≤ t.parent.size) ∧ (xs ≠ [] ∨ tr.sponge.ground = none → u.sponge.ground = none)) := by
  induction xs generalizing s tr with
  | nil => exact WEnds.pure ⟨Quiet.refl _,rfl,by simp,fun h => h.resolve_left (by simp)⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine WEnds.bind (nextScalar_frame st) fun v u1 b1 ⟨q1,ev,z1,_,g1⟩ => ?_
    refine WEnds.bind (ih (q1.state st)) fun vs u2 b2 ⟨q2,len,hv,g2⟩ => ?_
    refine WEnds.pure ⟨q1.trans q2,by simp [len],fun w m => ?_,fun _ => g2 (.inr g1)⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,ev,Nat.le_refl _,Nat.le_trans z1 q2.size⟩
    · obtain ⟨k,e,lo,hi⟩ := hv w m; exact ⟨k,e,by have := q1.size; omega,hi⟩

theorem nextDigest_frame (st : PinState s) : WEnds s tr Transcript.nextDigest (fun d u t => Quiet s t ∧
    (∀ w ∈ d.toList, s.parent.size ≤ w ∧ Alone t w) ∧ u.sponge.ground = none) := by
  unfold Transcript.nextDigest
  refine WEnds.bind (word_frame st) fun a u1 t1 ⟨ea,q1,z1,a1,_⟩ => ?_
  refine WEnds.bind (word_frame (q1.state st)) fun b u2 t2 ⟨eb,q2,z2,a2,_⟩ => ?_
  have st2 := (q1.trans q2).state st
  refine WEnds.bind (word_frame st2) fun c u3 t3 ⟨ec,q3,z3,a3,_⟩ => ?_
  have st3 := q3.state st2
  refine WEnds.bind (word_frame st3) fun d u4 t4 ⟨ed,q4,z4,a4,_⟩ => ?_
  have st4 := q4.state st3
  refine WEnds.bind (observe_frame _ st4) fun _ u5 t5 ⟨q5,_⟩ => ?_
  refine WEnds.bind (observe_frame _ (q5.state st4)) fun _ u6 t6 ⟨q6,g6⟩ => ?_
  have q46 := q5.trans q6
  refine WEnds.pure ⟨q1.trans (q2.trans (q3.trans (q4.trans q46))),fun w m => ?_,g6⟩
  simp only [Vector.toList_mk,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact ⟨by rw [ea],a1.quiet (q2.trans (q3.trans (q4.trans q46)))⟩
  · exact ⟨by rw [eb,z1]; omega,a2.quiet (q3.trans (q4.trans q46))⟩
  · exact ⟨by rw [ec,z2,z1]; omega,a3.quiet (q4.trans q46)⟩
  · exact ⟨by rw [ed,z3,z2,z1]; omega,a4.quiet q46⟩

theorem absorbNonce_frame (sp : Sponge) (v : Val) (st : PinState s) : Ends s (sp.absorbNonce v) (fun r t =>
    Quiet s t ∧ Made s r.1 ∧ ∀ c, r.2.ground = some c → NewVal s.parent.size c) := by
  unfold Sponge.absorbNonce
  refine Ends.bind (absorb_frame sp v 4 st) fun sp1 b1 ⟨q1,_⟩ => ?_
  refine Ends.bind (duplex_frame sp1 (q1.state st)) fun sp2 b2 ⟨q2,_,hw⟩ => ?_
  refine Ends.bind (challenge_frame sp2 ((q1.trans q2).state st)) fun c b3 ⟨q3,nw,_⟩ => ?_
  refine Ends.pure ⟨q1.trans (q2.trans q3),(hw _ (by simp)).quiet q1,fun c' h => ?_⟩
  cases h
  exact nw.mono (q1.trans q2).size

theorem WEnds.discard {α : Type} {P : Transcript → Builder → Prop} {f : Walk α} (h : WEnds s tr f fun _ u t => P u t) :
    WEnds s tr (Functor.discard f) fun _ u t => P u t := by
  have e : Functor.discard f = f >>= fun _ => Pure.pure PUnit.unit := by rw [bind_pure_comp]; rfl
  rw [e]
  exact WEnds.bind h fun _ _ _ p => WEnds.pure p

theorem grindCheck_frame {s₁ : Builder} (n : Nat) (r : Reach [] s₁ s) (g : Ground s₁.parent.size tr) :
    WEnds s tr (Transcript.grindCheck n) (fun _ u t => Reach [] s₁ t ∧ Ground s₁.parent.size u) := by
  unfold Transcript.grindCheck
  split
  · exact WEnds.pure ⟨r,g⟩
  refine WEnds.bind (next_frame r.state) fun nonce u1 b1 ⟨q1,_,_,_,_⟩ => ?_
  have r1 := reach_quiet r q1
  refine WEnds.bind WEnds.get fun x u t ⟨e1,e2,e3⟩ => ?_
  subst x u t
  refine WEnds.bind (WEnds.liftE (absorbNonce_frame _ nonce r1.state)) fun ⟨w,sp⟩ u2 b2 ⟨_,q2,mw,gw⟩ => ?_
  have r2 := reach_quiet r1 q2
  refine WEnds.bind (WEnds.set _) fun _ u3 b3 ⟨e1,e2⟩ => ?_
  subst u3 b3
  refine WEnds.discard (P := fun u t => Reach [] s₁ t ∧ Ground s₁.parent.size u)
    (WEnds.lift ⟨fun {bs t} h => ⟨?_,fun c hc => (gw c hc).mono r1.size⟩⟩)
  refine reach_chain r2 (bits_reach h r2.state (List.mem_singleton.mpr rfl)).1 fun w' m => ?_
  rw [List.mem_singleton.mp m]
  exact mw.fine r1

theorem WEnds.fail {α : Type} {P : α → Transcript → Builder → Prop} : WEnds s tr (failure : Walk α) P :=
  ⟨fun h => by simp at h⟩

theorem WEnds.guard {p : Prop} [Decidable p] : WEnds s tr (guard p : Walk Unit) (fun _ u t => p ∧ u = tr ∧ t = s) := by
  unfold _root_.guard; split
  · exact WEnds.pure ⟨by assumption,rfl,rfl⟩
  · exact WEnds.fail

theorem fine_grows {old : List Word} : Grows (Fine old s) s :=
  ⟨fun a => absurd rfl a.ne_zero,fun _ h a => absurd a.bound (Nat.not_lt_of_le h)⟩

/-- A query value has offset zero and its words are word 0 or new since `s₁` and allocated at `t`. -/
def QueryVal (s₁ t : Builder) (v : Val) : Prop :=
  v.offset = 0 ∧ ∀ w ∈ cellWords v, w = 0 ∨ s₁.parent.size ≤ w ∧ w < t.parent.size

theorem QueryVal.grow {s₁ : Builder} {v : Val} (h : QueryVal s₁ s v) (le : s.parent.size ≤ t.parent.size) :
    QueryVal s₁ t v :=
  ⟨h.1,fun w m => (h.2 w m).imp_right fun ⟨lo,hi⟩ => ⟨lo,Nat.lt_of_lt_of_le hi le⟩⟩

end

end VerifierCircuit.Proof.Pins.Whir
