module

public import Recursion.Complete.Needs.ChainV
public import Recursion.Complete.Needs.Bound
public import Membership.Completeness.Hits

/-!
# The staged experiment's chain events in its record

On every recorded path of π2's prover staged and the frame check (`after0`), the chain's degenerate events (`ChainEv`)
leave in the record the prover's verifier refusing its own stream (`HitV`) or a degenerate `α` drawn by the frame
check (`HitA`): `alwaysR_after0`.
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open PcsUse (Always)
open Security.Frame (recorded)
open Security.Recursion
open LeanVM (PermutationTranscript)
open LeanPcs (Digest320)
open Membership.Soundness (KRun stateOf chalOf length_stateOf)
open Membership.Completeness (AlwaysR alwaysR_bind alwaysR_lift_bind alwaysR_pure alwaysR_throw someOr mergeE)

/-- **A value or a stop, then a staged computation, recorded.** -/
theorem alwaysR_someOr_bind {ε α β : Type} (x : Rpm.Comp (Option α)) (e : ε) {f : α → ExceptT ε Rpm.Comp β}
    {R : Option α → PermutationTranscript → Prop} {Q : Except ε β → PermutationTranscript → Prop}
    (h : Always (recorded x) fun p ↦ R p.1 (LeanPcs.commitQueries p.2))
    (herr : ∀ T, R none T → Q (.error e) T)
    (hf : ∀ a T, R (some a) T → AlwaysR (f a) fun r T' ↦ Q r (T ++ T')) :
    AlwaysR (someOr x e >>= f) Q := by
  have e' : someOr x e >>= f = (monadLift x : ExceptT ε Rpm.Comp (Option α)) >>= fun o ↦ match o with
      | none => throw e
      | some a => f a := by
    unfold someOr
    simp only [bind_assoc]
    refine bind_congr fun o ↦ ?_
    rcases o with _ | a
    · simp
    · simp
  rw [e']
  refine alwaysR_lift_bind x h fun o T hR ↦ ?_
  rcases o with _ | a
  · exact alwaysR_throw e (by rw [List.append_nil]; exact herr T hR)
  · exact hf a T hR

/-- **A value or a stop, recorded with nothing known.** -/
theorem alwaysR_someOr_bind' {ε α β : Type} (x : Rpm.Comp (Option α)) (e : ε) {f : α → ExceptT ε Rpm.Comp β}
    {Q : Except ε β → PermutationTranscript → Prop} (herr : ∀ T, Q (.error e) T)
    (hf : ∀ a T, AlwaysR (f a) fun r T' ↦ Q r (T ++ T')) : AlwaysR (someOr x e >>= f) Q :=
  alwaysR_someOr_bind (R := fun _ _ ↦ True) x e ((Pi2.Sound.always_true _).mono fun _ _ ↦ trivial)
    (fun T _ ↦ herr T) fun a T _ ↦ hf a T

/-- **The frame check's degenerate `α` is a hit.** -/
theorem frame_hitA {T : PermutationTranscript} {c : Circuit} {lab stream : Bytes} {statement : List E} {d0 : Digest320}
    {sts : List Bytes} {h : Head} (hlen : 248 ≤ stream.length) (h0 : KRun T lab d0)
    (hk : KChain T (stateOf d0) (Pi2.Sound.segs stream 0 0 Pi2.Sound.headBlocks) sts)
    (hh : headOfRs statement (Pi2.Sound.results stream 0 Pi2.Sound.headBlocks sts) = some h)
    (hb : h.alpha ∈ Pi2.Complete.alphaBad c) : HitA T c := by
  have hs : Pi2.Sound.segs stream 0 0 Pi2.Sound.headBlocks =
      [slice stream 0 184, slice stream 184 184, slice stream 184 248] := by
    have h1 : 184 ≤ stream.length := by omega
    simp [Pi2.Sound.segs, Pi2.Sound.headBlocks, h1, hlen]
  rw [hs] at hk
  obtain ⟨e1, r1, k1, rfl, e2, r2, k2, rfl, e3, r3, k3, rfl, rfl⟩ := hk
  simp only [Pi2.Sound.results, Pi2.Sound.headBlocks, Pi2.Sound.chunks, headOfRs, List.headD_cons, List.tail_cons,
    Option.some.injEq] at hh
  subst hh
  refine ⟨lab, d0, slice stream 0 184, e1, h0, k1, by simp [slice]; omega, ?_⟩
  rw [← challengeOf_stateOf]
  exact hb

/-- **The frame check, recorded**: where it draws a head, the frame parses, its claim is π2's, and the head is its
verifier's, off the label's and the chain's runs. -/
theorem always_recorded_checkTWith (d : Spec.Recursion.Deployment) (st : Setup) (att : Security.Frame.Attempt)
    (hr : (instanceAt d st).spec.reads = [.hash, .hash, .hash]) :
    Always (recorded (checkTWith Rpm.queryPermutation d st att)) fun p ↦
      ∀ h, p.1.1 = some h → ∃ input P d0 sts, Frame.piopInput att.data = some input ∧
        Spec.Pi2.publicInputOf (input.take claimBytesLen) = some P ∧
        KRun (LeanPcs.commitQueries p.2)
          ((instanceAt d st).spec.fold.name ++ (instanceAt d st).iv ++ input.take claimBytesLen) d0 ∧
        KChain (LeanPcs.commitQueries p.2) (stateOf d0)
          (Pi2.Sound.segs (input.drop claimBytesLen) 0 0 Pi2.Sound.headBlocks) sts ∧
        headOfRs (statementWords P) (Pi2.Sound.results (input.drop claimBytesLen) 0 Pi2.Sound.headBlocks sts) =
          some h := by
  unfold checkTWith
  rcases hi : Frame.piopInput att.data with _ | input
  · rw [PcsUse.recorded_pure]; intro h hh; cases hh
  rcases hs : Frame.statement att.data with _ | stmt
  · rw [PcsUse.recorded_pure]; intro h hh; cases hh
  dsimp only
  rcases hp : Spec.Pi2.publicInputOf (input.take claimBytesLen) with _ | P
  · have e : verifyTWith Rpm.queryPermutation (instanceAt d st) (input.take claimBytesLen)
        (input.drop claimBytesLen) = pure none := by
      unfold verifyTWith; rw [hp]
    rw [e, pure_bind, PcsUse.recorded_pure]; intro h hh; cases hh
  refine PcsUse.always_recorded_bind (always_recorded_verifyTWith _ hr _ _ _ hp) fun q hq ↦ ?_
  rcases hq1 : q.1 with _ | ⟨head, red⟩
  · rw [PcsUse.recorded_pure]; intro h hh; cases hh
  obtain ⟨d0, sts, h0, hk, hh⟩ := hq head red hq1
  dsimp only
  split
  · refine PcsUse.Always.mono (P := fun p ↦ p.1.1 = some head) (fun p' hp' h hh ↦ ?_) ?_
    · rw [hp'] at hh
      cases hh
      exact ⟨input, P, d0, sts, rfl, hp, h0.mono fun e he ↦ mem_left he, hk.mono fun e he ↦ mem_left he, hh⟩
    · refine PcsUse.always_recorded_bind (Q := fun (p : (Option Head × Bool) × Rpm.Log) ↦ p.1.1 = some head) ((Pi2.Sound.always_true _).mono
        fun _ _ ↦ trivial) fun _ _ ↦ ?_
      rw [PcsUse.recorded_pure]; rfl
  · refine PcsUse.Always.mono (P := fun p ↦ p.1.1 = some head) (fun p' hp' h hh ↦ ?_) ?_
    · rw [hp'] at hh
      cases hh
      exact ⟨input, P, d0, sts, rfl, hp, h0.mono fun e he ↦ mem_left he, hk.mono fun e he ↦ mem_left he, hh⟩
    · rw [PcsUse.recorded_pure]; rfl

end Recursion.Complete

end
