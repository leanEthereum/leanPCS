module

public import VerifierCircuit.Proof.FinishTopology
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- A transcript step returns the same symbolic result with any proof bytes and the same incoming geometry. -/
structure FixedWalk {α : Type} (f : Walk α) : Prop where
  run {x y : Transcript} (start : SameTranscript x y) : Mirrors (f.run x) (f.run y)
    (fun a b => a.1 = b.1 ∧ SameTranscript a.2 b.2)

theorem FixedWalk.pure {α : Type} (v : α) : FixedWalk (pure v) := ⟨fun st => .pure ⟨rfl,st⟩⟩

theorem FixedWalk.bind {α β : Type} {f : Walk α} {k : α → Walk β} (h : FixedWalk f) (step : ∀ x, FixedWalk (k x)) :
    FixedWalk (f >>= k) := by
  constructor; intro x y start
  simp only [StateT.run_bind]
  apply (h.run start).bind
  rintro ⟨a,t⟩ ⟨_,u⟩ ⟨rfl,tu⟩
  exact (step a).run tu

theorem FixedWalk.lift {α : Type} {f : Build α} (h : Mirrors f f Eq) : FixedWalk (liftM f) := by
  constructor; intro x y st
  change Mirrors (f >>= fun a => Pure.pure (a,x)) (f >>= fun a => Pure.pure (a,y)) _
  apply h.bind
  rintro a _ rfl; exact .pure ⟨rfl,st⟩

theorem FixedWalk.mapList {α β : Type} {f : α → Walk β} (xs : List α) (step : ∀ x, FixedWalk (f x)) :
    FixedWalk (xs.mapM f) := by
  induction xs with
  | nil => exact .pure _
  | cons x xs ih => rw [List.mapM_cons]; exact (step x).bind (fun _ => ih.bind (fun _ => .pure _))

theorem FixedWalk.forIn {α β : Type} (xs : List α) (acc : β) {f : α → β → Walk (ForInStep β)}
    (step : ∀ x b, FixedWalk (f x b)) : FixedWalk (forIn xs acc f) := by
  induction xs generalizing acc with
  | nil => exact .pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact (step x _).bind (fun k => by cases k <;> first | exact .pure _ | apply ih)

theorem Mirrors.foldEq {α β : Type} (xs : List α) (acc : β) {f : β → α → Build β}
    (step : ∀ x a, Mirrors (f a x) (f a x) Eq) : Mirrors (xs.foldlM f acc) (xs.foldlM f acc) Eq := by
  induction xs generalizing acc with
  | nil => exact .pure rfl
  | cons x xs ih => rw [List.foldlM_cons]; exact (step x acc).bindEq ih

private theorem duplex_geometry (s : Sponge) : Mirrors s.duplex s.duplex Eq := by
  unfold Sponge.duplex
  apply Mirrors.bindEq
  · apply Mirrors.mapListEq
    rintro ⟨v,tag⟩
    exact (limbs_topology v).bindEq (fun d => (constant_topology tag).bindEq (fun _ => .pure rfl))
  · intro groups; exact (keccak_topology _).bindEq (fun _ => .pure rfl)

private theorem absorb_geometry (s : Sponge) (v : Val) (tag : UInt64) : Mirrors (s.absorb v tag)
    (s.absorb v tag) Eq := by
  unfold Sponge.absorb
  repeat first | apply Mirrors.guard | apply duplex_geometry | exact .pure rfl | apply Mirrors.bindEq | intro x | split

private theorem sample_geometry (s : Sponge) : Mirrors s.sample s.sample Eq := by
  unfold Sponge.sample Sponge.challenge
  repeat first | apply add_topology | apply duplex_geometry | exact .pure rfl | apply Mirrors.bindEq | intro x | split

theorem nonce_geometry (s : Sponge) (v : Val) : Mirrors (s.absorbNonce v) (s.absorbNonce v) Eq := by
  unfold Sponge.absorbNonce Sponge.challenge
  repeat first | apply absorb_geometry | apply add_topology | apply duplex_geometry | exact .pure rfl
               | apply Mirrors.bindEq | intro x

theorem word_topology : FixedWalk Transcript.word := by
  constructor; intro x y st
  let hint (t : Transcript) := LeanVM.Protocol.KeccakHash.littleEndianLane (t.cursor.read .front 8).1 0
  let update (t : Transcript) (i : Word) := {t with cursor := (t.cursor.read .front 8).2,front := t.front.push i}
  have form (t : Transcript) : Transcript.word.run t = (do let i ← Word.free (hint t); pure (i,update t i)) := by
    simp [Transcript.word,Transcript.read,hint,update,StateT.run_monadLift,bind_assoc]
  rw [form,form]
  apply (free_topology _ _).bind
  rintro a _ rfl; exact .pure ⟨rfl,st.1,congrArg (·.push a) st.2⟩

theorem next_topology : FixedWalk Transcript.next := by
  unfold Transcript.next
  repeat first | apply word_topology | apply FixedWalk.pure | apply FixedWalk.bind | intro x

theorem observe_topology (v : Val) : FixedWalk (Transcript.observe v) := by
  constructor; intro x y st
  have form (t : Transcript) : (Transcript.observe v).run t = (do
    let p ← t.sponge.absorb v 1
    pure ((),{t with sponge := p})) := by simp [Transcript.observe,StateT.run_monadLift]
  rw [form,form,st.1]
  apply (absorb_geometry _ _ _).bind
  rintro p _ rfl; exact .pure ⟨rfl,rfl,st.2⟩

theorem scalar_topology : FixedWalk Transcript.nextScalar := by
  unfold Transcript.nextScalar
  exact next_topology.bind fun x => (observe_topology x).bind fun _ => .pure _

theorem digest_topology : FixedWalk Transcript.nextDigest := by
  unfold Transcript.nextDigest
  repeat first | apply observe_topology | apply word_topology | apply FixedWalk.pure | apply FixedWalk.bind | intro x

theorem sample_topology : FixedWalk Transcript.sample := by
  constructor; intro x y st
  have form (t : Transcript) : Transcript.sample.run t = (do
    let (v,p) ← t.sponge.sample; pure (v,{t with sponge := p})) := by
    simp [Transcript.sample,StateT.run_monadLift]
  rw [form,form,st.1]
  apply (sample_geometry _).bind
  rintro ⟨v,p⟩ _ rfl; exact .pure ⟨rfl,rfl,st.2⟩

theorem grind_topology (n : Nat) : FixedWalk (Transcript.grindCheck n) := by
  unfold Transcript.grindCheck
  by_cases zero : n = 0
  · simp [zero]; exact .pure _
  · rw [ite_eq_right zero]
    apply next_topology.bind
    intro nonce
    constructor; intro x y st
    simp only [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_monadLift,StateT.run_set,
      bind_assoc,st.1,discard]
    apply (nonce_geometry _ _).bind
    rintro ⟨w,p⟩ _ rfl
    let f : Walk Unit := (fun _ => ()) <$> (liftM (bits w n) : Walk _)
    have fixed : FixedWalk f := by
      unfold f; rw [← bind_pure_comp]
      exact (FixedWalk.lift (bits_topology ..)).bind fun _ => .pure _
    constructor; intro b c result endState bc left
    obtain ⟨otherResult,otherState,right,eq,_,transcript⟩ := (fixed.run (x := {x with sponge := p})
      (y := {y with sponge := p}) ⟨rfl,st.2⟩).run bc left
    exact ⟨otherResult,otherState,right,eq,trivial,transcript⟩

theorem sumcheck_topology (claim : Val) (n : Nat) (es : List (Option Val)) : FixedWalk (sumcheck claim n es) := by
  have step (k : Nat) (c : Val) (e : Option Val) : FixedWalk (Transcript.sumcheckRoundPoly k c e) := by
    unfold Transcript.sumcheckRoundPoly Transcript.nextScalars
    cases e <;> repeat first | apply scalar_topology | apply FixedWalk.lift (add_topology ..) |
      apply FixedWalk.lift (mul_topology ..) | apply FixedWalk.lift (Mirrors.foldEq _ _ (fun _ _ => add_topology ..)) |
      apply FixedWalk.mapList | apply FixedWalk.pure | apply FixedWalk.bind | intro x
  have poly (cs : List Val) (r : Val) : Mirrors (polyEval cs r) (polyEval cs r) Eq := by
    unfold polyEval
    repeat first | apply mul_topology | apply add_topology | apply Mirrors.foldEq | apply Mirrors.bindEq | intro x
  unfold sumcheck
  repeat first | apply step | apply sample_topology | apply FixedWalk.lift (poly ..) | apply FixedWalk.forIn |
    apply FixedWalk.pure | apply FixedWalk.bind | intro x

end VerifierCircuit.Proof
