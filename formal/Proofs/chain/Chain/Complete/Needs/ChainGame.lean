module

public import Chain.Complete.Needs.ChainV
public import Chain.Complete.Needs.Bound
public import Chain.Complete.End
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import PcsUse.Chain
public import PcsUse.Honest
public import Chain.Complete.Needs.ChainFrame
public import Chain.Complete.Needs.ChainHit
public import Chain.Complete.Needs.ChainRuns

/-!
# The staged experiment's chain events in its record, at a target

The frame check's degenerate `α` is a hit of the record (`frame_hitA`). The chain's degenerate events after π1's proof
are hits of the record (`alwaysR_after0`).
-/

@[expose] public section

open Security

namespace Chain.Complete

section

open Security

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (keccakF1600)
open PcsUse (Always)
open Security.Frame (recorded)
open Security.Recursion
open LeanVM (PermutationTranscript)
open Spec.LeanPcs (Digest320)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf length_stateOf)
open PcsUse.Honest (AlwaysR alwaysR_bind alwaysR_lift_bind alwaysR_pure alwaysR_throw someOr mergeE)
open Pi2.Complete.Alg (comBytes comBytes_length)
open PcsUse (mem_commitQueries_append_left mem_commitQueries_append_right)

/-- **A value or a stop, then a staged computation, recorded.** -/
theorem alwaysR_someOr_bind {ε α β : Type} (x : Rpm.Comp (Option α)) (e : ε) {f : α → ExceptT ε Rpm.Comp β}
    {R : Option α → LeanVM.PermutationTranscript → Prop} {Q : Except ε β → LeanVM.PermutationTranscript → Prop}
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
    {Q : Except ε β → LeanVM.PermutationTranscript → Prop} (herr : ∀ T, Q (.error e) T)
    (hf : ∀ a T, AlwaysR (f a) fun r T' ↦ Q r (T ++ T')) : AlwaysR (someOr x e >>= f) Q :=
  alwaysR_someOr_bind (R := fun _ _ ↦ True) x e ((Pi2.Sound.always_true _).mono fun _ _ ↦ trivial)
    (fun T _ ↦ herr T) fun a T _ ↦ hf a T

/-- **The frame check's degenerate `α` is a hit.** -/
theorem frame_hitA {T : LeanVM.PermutationTranscript} {c : Circuit} {lab stream : Bytes} {statement : List E} {d0 :
    Digest320}
    {sts : List Bytes} {h : Head} (hlen : 200 ≤ stream.length) (h0 : ChainRun T lab d0)
    (hk : KChain T (stateOf d0) (Pi2.Sound.segs stream 0 0 Pi2.Sound.headBlocks) sts)
    (hh : headOfRs statement (Pi2.Sound.results stream 0 Pi2.Sound.headBlocks sts) = some h)
    (hb : h.alpha ∈ Pi2.Complete.alphaBad c) : HitA T c := by
  have hs : Pi2.Sound.segs stream 0 0 Pi2.Sound.headBlocks = [slice stream 0 160, slice stream 160 200] := by
    have h1 : 160 ≤ stream.length := by omega
    simp [Pi2.Sound.segs, Pi2.Sound.headBlocks, h1, hlen]
  rw [hs] at hk
  obtain ⟨s1, r1, k1, rfl, s3, r3, k3, rfl, rfl⟩ := hk
  simp only [Pi2.Sound.results, Pi2.Sound.headBlocks, Pi2.Sound.chunks, headOfRs, List.headD_cons, List.tail_cons,
    Option.some.injEq] at hh
  subst hh
  obtain ⟨e1, c1, he1⟩ := k1.chainRun
  refine ⟨lab, d0, slice stream 0 160, e1, h0, c1, by simp [slice]; omega, ?_⟩
  rw [← challengeOf_stateOf, ← he1]
  exact hb

end

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open PcsUse (Always)
open Security.Frame (recorded)
open Security.Recursion (Setup statementOf)
open LeanVM (PermutationTranscript)
open Spec.LeanPcs (Digest320)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf length_stateOf)
open PcsUse.Honest (AlwaysR alwaysR_bind alwaysR_lift_bind alwaysR_pure alwaysR_throw someOr mergeE)
open Pi2.Complete.Alg (comBytes comBytes_length)
open PcsUse (mem_commitQueries_append_left mem_commitQueries_append_right)

/-- The frame check, recorded. Where it draws a head, the frame parses, its claim is π2's, and the head is its
verifier's, off the label's and the chain's runs. -/
theorem always_recorded_checkTWith (T : Target) (st : Setup) (att : Security.Frame.Attempt)
    (hr : (T.instanceAt st).spec.reads = [.hash, .hash, .hash]) :
    Always (recorded (checkTWith Rpm.queryPermutation T st att)) fun p ↦
      ∀ h, p.1.1 = some h → ∃ input P d0 sts, Frame.piopInput att.data = some input ∧
        Spec.Pi2.publicInputOf (input.take claimBytesLen) = some P ∧
        ChainRun (LeanPcs.commitQueries p.2)
          ((T.instanceAt st).spec.fold.name ++ (T.instanceAt st).iv ++ input.take claimBytesLen) d0 ∧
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
  · have e : verifyTWith Rpm.queryPermutation (T.instanceAt st) (input.take claimBytesLen)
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
      exact ⟨input, P, d0, sts, rfl, hp, h0.mono fun e he ↦ mem_commitQueries_append_left he,
        hk.mono fun e he ↦ mem_commitQueries_append_left he, hh⟩
    · refine PcsUse.always_recorded_bind (Q := fun (p : (Option Head × Bool) × Rpm.Log) ↦ p.1.1 = some head)
        ((Pi2.Sound.always_true _).mono
        fun _ _ ↦ trivial) fun _ _ ↦ ?_
      rw [PcsUse.recorded_pure]; rfl
  · refine PcsUse.Always.mono (P := fun p ↦ p.1.1 = some head) (fun p' hp' h hh ↦ ?_) ?_
    · rw [hp'] at hh
      cases hh
      exact ⟨input, P, d0, sts, rfl, hp, h0.mono fun e he ↦ mem_commitQueries_append_left he,
        hk.mono fun e he ↦ mem_commitQueries_append_left he, hh⟩
    · rw [PcsUse.recorded_pure]; rfl

attribute [local irreducible] Chain.Target.instanceAt Chain.Target.planAt Chain.Target.circuitAt
  Spec.Pi2.Plan.witness Spec.Pi2.Plan.words Spec.Pi2.Plan.reads

/-- A run stopped anywhere but at π2's verifier has no chain event. -/
theorem chainEv_stop {T : Target} {b : B0} {s : Stop}
    (hs : s ≠ .verify) : ¬ ChainEv (mergeE (.error (stopB T b s))) := by
  rintro ⟨-, h | ⟨h, -⟩⟩
  · exact hs (Option.some.inj h)
  · cases h

/-- The run after π2's verifier, recorded. It is the setup's commitment, π2's three openings on any commitments
`wCom`, `qCom` and a stream of at least 200 bytes, then the frame check. On every recorded path, a chain event there
is a degenerate `α` drawn by the frame check (`HitA`). -/
theorem alwaysR_after_verify (T : Target) (b : B0) (hcf : ClaimFacts b.claim)
    (hr : (instOf T b).spec.reads = [.hash, .hash, .hash]) {ws qs : Spec.LeanPcs.Shape}
    (wCom : Spec.LeanPcs.Prover.Committed ws) (qCom : Spec.LeanPcs.Prover.Committed qs) (stream : Bytes)
    (hlen : 200 ≤ stream.length) (reduced : Reduced) :
    AlwaysR (do
      let sCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (instOf T b).circuit.setupShape
        (setupWords (instOf T b).circuit)) (stopB T b .commit)
      let pw ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation wCom (Membership.toPoint _ reduced.witness.1))
        (stopB T b .wProve)
      let ps ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation sCom (Membership.toPoint _ reduced.setup.1))
        (stopB T b .sProve)
      let pq ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation qCom (Membership.toPoint _ reduced.quotient.1))
        (stopB T b .qProve)
      let pi2 : Spec.Pi2.Proof :=
        ⟨stream, (((instOf T b).claims reduced).drop (instOf T b).innerCalls.length).zip [pw, ps, pq]⟩
      let r ← (checkTWith Rpm.queryPermutation T b.setup (frameOf b.claim b.proof pi2) : Rpm.Comp _)
      pure (⟨⟨if r.2 then .accepted else .frameFailure, true, r.1, (instOf T b).circuit⟩, none⟩ : NOut) :
        ExceptT NOut Rpm.Comp NOut)
      fun r R ↦ ChainEv (mergeE r) → HitA R (instOf T b).circuit := by
  refine alwaysR_someOr_bind' _ _ (fun R hc ↦ absurd hc (chainEv_stop (by decide))) fun sCom R6 ↦ ?_
  refine alwaysR_someOr_bind' _ _ (fun R hc ↦ absurd hc (chainEv_stop (by decide))) fun pw R7 ↦ ?_
  refine alwaysR_someOr_bind' _ _ (fun R hc ↦ absurd hc (chainEv_stop (by decide))) fun ps R8 ↦ ?_
  refine alwaysR_someOr_bind' _ _ (fun R hc ↦ absurd hc (chainEv_stop (by decide))) fun pq R9 ↦ ?_
  have hc6 := always_recorded_checkTWith T b.setup (frameOf b.claim b.proof ⟨stream,
    (((instOf T b).claims reduced).drop (instOf T b).innerCalls.length).zip [pw, ps, pq]⟩) hr
  refine alwaysR_lift_bind (R := fun r R ↦ ∀ h, r.1 = some h → ∃ input P d0 sts,
      Frame.piopInput (frameOf b.claim b.proof ⟨stream,
        (((instOf T b).claims reduced).drop (instOf T b).innerCalls.length).zip [pw, ps, pq]⟩).data = some input ∧
      Spec.Pi2.publicInputOf (input.take claimBytesLen) = some P ∧
      ChainRun R ((T.instanceAt b.setup).spec.fold.name ++ (T.instanceAt b.setup).iv ++ input.take claimBytesLen) d0 ∧
      KChain R (stateOf d0) (Pi2.Sound.segs (input.drop claimBytesLen) 0 0 Pi2.Sound.headBlocks) sts ∧
      headOfRs (statementWords P) (Pi2.Sound.results (input.drop claimBytesLen) 0 Pi2.Sound.headBlocks sts) = some h)
    _ hc6 fun r R10 hr10 ↦ ?_
  refine alwaysR_pure _ fun hc ↦ ?_
  obtain ⟨-, hs⟩ := hc
  rcases hs with hs | ⟨-, h, hh, hb⟩
  · cases hs
  obtain ⟨input, P, d0'', sts, hin, hP', k0, kc, khead⟩ := hr10 h hh
  obtain ⟨hk32, hm32, hkz, hcl, -⟩ := hcf
  set L := (b.proof.openings.toList ++ (((instOf T b).claims reduced).drop (instOf T b).innerCalls.length).zip
      [pw, ps, pq]).map Prod.fst
  have hS : (Frame.pcsStatement L).length = 40 :=
    PcsUse.Honest.pcsStatement_length (fun x ↦ keccakF1600 x) L
  change Frame.piopInput (Frame.proofFrame b.claim (Frame.pcsStatement L) stream) = some input at hin
  rw [(Chain.Complete.frame_parse32 hk32 hm32 hkz hS).1] at hin
  obtain rfl := Option.some.inj hin
  rw [List.take_left' hcl] at k0
  rw [List.drop_left' hcl] at kc khead
  exact (frame_hitA hlen k0 kc khead hb).mono fun e he ↦ by simp [he]

/-- On π2's prover staged and the frame check, the chain's degenerate events are hits of the record. -/
theorem alwaysR_after0 (T : Target) (b : B0)
    (hr : (instOf T b).spec.reads = [.hash, .hash, .hash]) (hf : (instOf T b).spec.fold = .values)
    (hl : (instOf T b).spec.logRow = 3) (hreads : (readsOf T b).length = 120)
    (hP : Spec.Pi2.publicInputOf b.claim.bytes = some b.publicInput) (hcf : ClaimFacts b.claim) :
    AlwaysR (after0 T b) fun r R ↦ ChainEv (mergeE r) →
      HitV R (instOf T b).circuit ∨ HitA R (instOf T b).circuit := by
  unfold after0
  refine alwaysR_lift_bind (R := fun a R ↦ ∃ d0, ChainRun R ((instOf T b).spec.fold.name ++ (instOf T b).iv ++
    b.claim.bytes) d0 ∧ a = stateOf d0) _ (always_recorded_schain _) fun seed R0 ⟨d0, h0, e0⟩ ↦ ?_
  refine alwaysR_someOr_bind' _ _ (fun R hc ↦ absurd hc (chainEv_stop (by decide))) fun wCom R1 ↦ ?_
  refine alwaysR_someOr_bind (R := fun o R ↦ ∃ r1,
      RChain R (seed ++ (readsOf T b ++ comBytes wCom.commitment)) r1 ∧
      o = some ((Pi2.Sound.chalOf r1, Spec.Chain.challengeAt r1 1),
        ({ data := readsOf T b ++ comBytes wCom.commitment, cursor := (readsOf T b ++ comBytes wCom.commitment).length,
           absorbed := (readsOf T b ++ comBytes wCom.commitment).length, state := r1.take Spec.Chain.stateBytes } :
          Chan)))
    _ _ (always_recorded_midWQ _ _ _) (fun R ⟨_, _, h⟩ ↦ absurd h (by simp)) fun r1' R2 ⟨r1, h1, hr1⟩ ↦ ?_
  obtain rfl := Option.some.inj hr1
  refine alwaysR_someOr_bind' _ _ (fun R hc ↦ absurd hc (chainEv_stop (by decide))) fun qCom R3 ↦ ?_
  have ht := always_recorded_tailQ (instOf T b) hf (wOf T b) b.claim.bytes (readsOf T b)
    (Pi2.Sound.chalOf r1) (Spec.Chain.challengeAt r1 1) qCom.commitment
    { data := readsOf T b ++ comBytes wCom.commitment, cursor := (readsOf T b ++ comBytes wCom.commitment).length,
      absorbed := (readsOf T b ++ comBytes wCom.commitment).length, state := r1.take Spec.Chain.stateBytes } rfl rfl
  unfold Pi2.Sound.runC at ht
  refine alwaysR_someOr_bind (R := fun o R ↦ ∀ r, o = some r → ∃ d3,
      ChainRun R (r1.take Spec.Chain.stateBytes ++ comBytes qCom.commitment) d3 ∧
      r.2.data = readsOf T b ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++
        Pi2.Complete.Alg.tailBytes (Pi2.Complete.Alg.foldInputsOf (instOf T b).circuit (wOf T b)
          (Spec.Chain.challengeOf (stateOf d3)))) _ _ ht
    (fun R _ hc ↦ absurd hc (chainEv_stop (by decide))) fun r2 R4 hr2 ↦ ?_
  obtain ⟨d3, h3, hdata⟩ := hr2 r2 rfl
  rw [hf] at h0
  subst e0
  have hlen : r2.2.data.length = 416 := by
    rw [hdata]
    simp [hreads, comBytes_length, tailBytes_length (c := (instOf T b).circuit) (by exact hl) (wOf T b)]
  refine alwaysR_someOr_bind (R := fun o R ↦ ∃ d0' sts,
      ChainRun R (Fold.values.name ++ (instOf T b).iv ++ b.claim.bytes) d0' ∧
      KChain R (stateOf d0') (Pi2.Sound.segs r2.2.data 0 0 (Pi2.Sound.blocksOf .values)) sts ∧
      o = Pi2.Sound.verifyCore .values (instOf T b).spec (statementWords b.publicInput) r2.2.data sts) _ _
    (always_recorded_verifyWith _ hr hf hl _ _ _ hP) (fun R hR _ ↦ ?_) fun reduced R5 _ ↦ ?_
  · obtain ⟨d0', sts, h0', hk, hv⟩ := hR
    left
    have hs : r2.2.data = honestStream (instOf T b).circuit (readsOf T b) wCom.commitment qCom.commitment (wOf T b)
        (chalOf d3) := by
      rw [hdata, challengeOf_stateOf]; rfl
    rw [hs] at hk hv
    exact ⟨_, b.publicInput, readsOf T b, wCom.commitment, qCom.commitment, wOf T b, d0, r1, d3, d0', sts, hreads,
      h0.mono fun e he ↦ by simp [he], h1.mono fun e he ↦ by simp [he],
      h3.mono fun e he ↦ by simp [he], h0'.mono fun e he ↦ by simp [he], hk.mono fun e he ↦ by simp [he], hv.symm⟩
  exact (alwaysR_after_verify T b hcf hr wCom qCom r2.2.data (by omega) reduced).mono
    fun _ _ h hc ↦ Or.inr ((h hc).mono fun e he ↦ by simp [he])

end Chain.Complete

end
