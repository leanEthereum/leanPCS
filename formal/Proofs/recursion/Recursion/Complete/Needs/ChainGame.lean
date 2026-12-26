module

public import Recursion.Complete.Needs.ChainV
public import Recursion.Complete.Needs.Bound
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import PcsUse.Chain
public import PcsUse.Honest

/-!
# The staged experiment's chain events in its record

On every recorded path of π2's prover staged and the frame check (`after0`), the chain's degenerate events (`ChainEv`)
leave in the record the prover's verifier refusing its own stream (`HitV`) or a degenerate `α` drawn by the frame
check (`HitA`): `alwaysR_after0`.
-/

@[expose] public section

open Security

namespace Recursion.Complete

open Spec Spec.Pi2 Spec.Field Spec.Keccak
open PcsUse (Always)
open Security.Frame (recorded)
open Security.Recursion
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf length_stateOf)
open PcsUse.Honest (AlwaysR alwaysR_bind alwaysR_lift_bind alwaysR_pure alwaysR_throw someOr mergeE)
open Pi2.Complete.Alg (comBytes comBytes_length)
open PcsUse (mem_commitQueries_append_left mem_commitQueries_append_right)

/-- **A value or a stop, then a staged computation, recorded.** -/
theorem alwaysR_someOr_bind {ε α β : Type} (x : Rpm.Comp (Option α)) (e : ε) {f : α → ExceptT ε Rpm.Comp β}
    {R : Option α → LeanPcs.PermutationTranscript → Prop} {Q : Except ε β → LeanPcs.PermutationTranscript → Prop}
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
    {Q : Except ε β → LeanPcs.PermutationTranscript → Prop} (herr : ∀ T, Q (.error e) T)
    (hf : ∀ a T, AlwaysR (f a) fun r T' ↦ Q r (T ++ T')) : AlwaysR (someOr x e >>= f) Q :=
  alwaysR_someOr_bind (R := fun _ _ ↦ True) x e ((Pi2.Sound.always_true _).mono fun _ _ ↦ trivial)
    (fun T _ ↦ herr T) fun a T _ ↦ hf a T

/-- **The frame check's degenerate `α` is a hit.** -/
theorem frame_hitA {T : LeanPcs.PermutationTranscript} {c : Circuit} {lab stream : Bytes} {statement : List E} {d0 :
    Digest320}
    {sts : List Bytes} {h : Head} (hlen : 248 ≤ stream.length) (h0 : ChainRun T lab d0)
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
        ChainRun (LeanPcs.commitQueries p.2)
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

attribute [local irreducible] Security.Recursion.instanceAt Spec.Pi2.planAt Security.Recursion.circuitAt
  Spec.Recursion.instanceAt Spec.Pi2.Plan.witness Spec.Pi2.Plan.words Spec.Pi2.Plan.reads

/-- A run stopped anywhere but at π2's verifier has no chain event. -/
theorem chainEv_stop {d : Spec.Recursion.Deployment} {program : Spec.KeccakVm.Program} {b : B0} {s : Stop}
    (hs : s ≠ .verify) : ¬ ChainEv d program (mergeE (.error (stopB d b s))) := by
  rintro ⟨-, -, h | ⟨h, -⟩⟩
  · exact hs (Option.some.inj h)
  · cases h

/-- **After π2's verifier, recorded**: the setup's commitment, π2's three openings on any commitments `wCom`, `qCom`
and a stream of at least 248 bytes, then the frame check. On every recorded path, a chain event there is a degenerate
`α` drawn by the frame check (`HitA`). -/
theorem alwaysR_after_verify (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (b : B0)
    (hr : (instOf d b).spec.reads = [.hash, .hash, .hash]) {ws qs : Spec.LeanPcs.Shape}
    (wCom : Spec.LeanPcs.Prover.Committed ws) (qCom : Spec.LeanPcs.Prover.Committed qs) (stream : Bytes)
    (hlen : 248 ≤ stream.length) (reduced : Reduced) :
    AlwaysR (do
      let sCom ← someOr (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (instOf d b).circuit.setupShape
        (setupWords (instOf d b).circuit)) (stopB d b .commit)
      let pw ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation wCom (Membership.toPoint _ reduced.witness.1))
        (stopB d b .wProve)
      let ps ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation sCom (Membership.toPoint _ reduced.setup.1))
        (stopB d b .sProve)
      let pq ← someOr (Spec.LeanPcs.Prover.prove Rpm.queryPermutation qCom (Membership.toPoint _ reduced.quotient.1))
        (stopB d b .qProve)
      let pi2 : Spec.Pi2.Proof :=
        ⟨stream, (((instOf d b).claims reduced).drop (instOf d b).pi1Calls.length).zip [pw, ps, pq]⟩
      let r ← (checkTWith Rpm.queryPermutation d b.setup (frameOf b.choice b.pi1 pi2) : Rpm.Comp _)
      pure (⟨⟨b.choice, r.2, pi1FailsOf d b.setup b.choice b.pi1, true, r.1, (instOf d b).circuit⟩, none⟩ : NOut) :
        ExceptT NOut Rpm.Comp NOut)
      fun r T ↦ ChainEv d program (mergeE r) → HitA T (instOf d b).circuit := by
  refine alwaysR_someOr_bind' _ _ (fun T hc ↦ absurd hc (chainEv_stop (by decide))) fun sCom T6 ↦ ?_
  refine alwaysR_someOr_bind' _ _ (fun T hc ↦ absurd hc (chainEv_stop (by decide))) fun pw T7 ↦ ?_
  refine alwaysR_someOr_bind' _ _ (fun T hc ↦ absurd hc (chainEv_stop (by decide))) fun ps T8 ↦ ?_
  refine alwaysR_someOr_bind' _ _ (fun T hc ↦ absurd hc (chainEv_stop (by decide))) fun pq T9 ↦ ?_
  have hc6 := always_recorded_checkTWith d b.setup (frameOf b.choice b.pi1 ⟨stream,
    (((instOf d b).claims reduced).drop (instOf d b).pi1Calls.length).zip [pw, ps, pq]⟩) hr
  refine alwaysR_lift_bind (R := fun r T ↦ ∀ h, r.1 = some h → ∃ input P d0 sts,
      Frame.piopInput (frameOf b.choice b.pi1 ⟨stream,
        (((instOf d b).claims reduced).drop (instOf d b).pi1Calls.length).zip [pw, ps, pq]⟩).data = some input ∧
      Spec.Pi2.publicInputOf (input.take claimBytesLen) = some P ∧
      ChainRun T ((instanceAt d b.setup).spec.fold.name ++ (instanceAt d b.setup).iv ++ input.take claimBytesLen) d0 ∧
      KChain T (stateOf d0) (Pi2.Sound.segs (input.drop claimBytesLen) 0 0 Pi2.Sound.headBlocks) sts ∧
      headOfRs (statementWords P) (Pi2.Sound.results (input.drop claimBytesLen) 0 Pi2.Sound.headBlocks sts) = some h)
    _ hc6 fun r T10 hr10 ↦ ?_
  refine alwaysR_pure _ fun hc ↦ ?_
  obtain ⟨⟨hpi, -, -, ha, hz⟩, -, hs⟩ := hc
  rcases hs with hs | ⟨-, h, hh, hb⟩
  · cases hs
  obtain ⟨input, P, d0'', sts, hin, hP', k0, kc, khead⟩ := hr10 h hh
  have hpi' : b.choice.publicInput.length = 32 := hpi
  obtain ⟨hk32, hm32, hkz, hcl, -⟩ := claimOf_facts hpi' ha hz
  set L := b.pi1.openings.map Prod.fst ++ ((((instOf d b).claims reduced).drop (instOf d b).pi1Calls.length).zip
      [pw, ps, pq]).map Prod.fst
  have hS : (Frame.pcsStatement L).length = 40 :=
    PcsUse.Honest.pcsStatement_length (fun x ↦ keccakF1600 x) L
  change Frame.piopInput (Frame.proofFrame (claimOf b.choice) (Frame.pcsStatement L) stream) = some input at hin
  rw [(frame_parse32 hk32 hm32 hkz hS).1] at hin
  obtain rfl := Option.some.inj hin
  rw [List.take_left' hcl] at k0
  rw [List.drop_left' hcl] at kc khead
  exact (frame_hitA hlen k0 kc khead hb).mono fun e he ↦ by simp [he]
/-- **π2's prover staged and the frame check, recorded**: its chain's degenerate events are hits of its record. -/
theorem alwaysR_after0 (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (b : B0)
    (hr : (instOf d b).spec.reads = [.hash, .hash, .hash]) (hf : (instOf d b).spec.fold = .values)
    (hl : (instOf d b).spec.logRow = 3) (hreads : (readsOf d b).length = 120)
    (hP : Spec.Pi2.publicInputOf (claimOf b.choice).bytes = some b.publicInput) :
    AlwaysR (after0 d b) fun r T ↦ ChainEv d program (mergeE r) →
      HitV T (instOf d b).circuit ∨ HitA T (instOf d b).circuit := by
  unfold after0
  refine alwaysR_lift_bind (R := fun a T ↦ ∃ d0, ChainRun T ((instOf d b).spec.fold.name ++ (instOf d b).iv ++
    (claimOf b.choice).bytes) d0 ∧ a = stateOf d0) _ (always_recorded_schain _) fun seed T0 ⟨d0, h0, e0⟩ ↦ ?_
  refine alwaysR_someOr_bind' _ _ (fun T hc ↦ absurd hc (chainEv_stop (by decide))) fun wCom T1 ↦ ?_
  refine alwaysR_someOr_bind (R := fun o T ↦ ∃ d1 d2,
      ChainRun T (seed ++ (readsOf d b ++ comBytes wCom.commitment)) d1 ∧
      ChainRun T (stateOf d1 ++ []) d2 ∧ o = some ((Pi1.challengeOf (stateOf d1), Pi1.challengeOf (stateOf d2)),
        ({ data := readsOf d b ++ comBytes wCom.commitment, cursor := (readsOf d b ++ comBytes wCom.commitment).length,
           absorbed := (readsOf d b ++ comBytes wCom.commitment).length, state := stateOf d2 } : Chan)))
    _ _ (always_recorded_midWQ _ _ _) (fun T ⟨_, _, _, _, h⟩ ↦ absurd h (by simp)) fun r1 T2 ⟨d1, d2, h1, h2, hr1⟩ ↦ ?_
  obtain rfl := Option.some.inj hr1
  refine alwaysR_someOr_bind' _ _ (fun T hc ↦ absurd hc (chainEv_stop (by decide))) fun qCom T3 ↦ ?_
  have ht := always_recorded_tailQ (instOf d b) hf (wOf d b) (claimOf b.choice).bytes (readsOf d b)
    (Pi1.challengeOf (stateOf d1)) (Pi1.challengeOf (stateOf d2)) qCom.commitment
    { data := readsOf d b ++ comBytes wCom.commitment, cursor := (readsOf d b ++ comBytes wCom.commitment).length,
      absorbed := (readsOf d b ++ comBytes wCom.commitment).length, state := stateOf d2 } rfl rfl
  unfold Pi2.Sound.runC at ht
  refine alwaysR_someOr_bind (R := fun o T ↦ ∀ r, o = some r → ∃ d3,
      ChainRun T (stateOf d2 ++ comBytes qCom.commitment) d3 ∧
      r.2.data = readsOf d b ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++
        Pi2.Complete.Alg.tailBytes (Pi2.Complete.Alg.foldInputsOf (instOf d b).circuit (wOf d b)
          (Pi1.challengeOf (stateOf d3)))) _ _ ht
    (fun T _ hc ↦ absurd hc (chainEv_stop (by decide))) fun r2 T4 hr2 ↦ ?_
  obtain ⟨d3, h3, hdata⟩ := hr2 r2 rfl
  rw [hf] at h0
  subst e0
  have hlen : r2.2.data.length = 464 := by
    rw [hdata]
    simp [hreads, comBytes_length, tailBytes_length (c := (instOf d b).circuit) (by exact hl) (wOf d b)]
  refine alwaysR_someOr_bind (R := fun o T ↦ ∃ d0' sts,
      ChainRun T (Fold.values.name ++ (instOf d b).iv ++ (claimOf b.choice).bytes) d0' ∧
      KChain T (stateOf d0') (Pi2.Sound.segs r2.2.data 0 0 (Pi2.Sound.blocksOf .values)) sts ∧
      o = Pi2.Sound.verifyCore .values (instOf d b).spec (statementWords b.publicInput) r2.2.data sts) _ _
    (always_recorded_verifyWith _ hr hf hl _ _ _ hP) (fun T hR _ ↦ ?_) fun reduced T5 _ ↦ ?_
  · obtain ⟨d0', sts, h0', hk, hv⟩ := hR
    left
    have hs : r2.2.data = honestStream (instOf d b).circuit (readsOf d b) wCom.commitment qCom.commitment (wOf d b)
        (chalOf d3) := by
      rw [hdata, challengeOf_stateOf]; rfl
    rw [hs] at hk hv
    exact ⟨_, b.publicInput, readsOf d b, wCom.commitment, qCom.commitment, wOf d b, d0, d1, d2, d3, d0', sts, hreads,
      h0.mono fun e he ↦ by simp [he], h1.mono fun e he ↦ by simp [he], h2.mono fun e he ↦ by simp [he],
      h3.mono fun e he ↦ by simp [he], h0'.mono fun e he ↦ by simp [he], hk.mono fun e he ↦ by simp [he], hv.symm⟩
  exact (alwaysR_after_verify d program b hr wCom qCom r2.2.data (by omega) reduced).mono
    fun _ _ h hc ↦ Or.inr ((h hc).mono fun e he ↦ by simp [he])

end Recursion.Complete

end
