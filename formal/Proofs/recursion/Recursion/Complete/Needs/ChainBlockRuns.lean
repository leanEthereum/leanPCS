module

public import Recursion.Complete.Needs.ChainGame
public import Recursion.Complete.Needs.ChainBlockV

/-!
# π2's honest chain at the block fold, recorded

The block fold's tail after `Q`'s commitment (`runC_tailQ_block`: `t` drawn, `P`'s coefficients sent, `x` drawn, the
half row sent, the last state drawn) and π2's verifier at the block fold, as runs of their record
(`always_recorded_tailQ_block`, `always_recorded_verifyWith_block`). **`alwaysR_after0_block`**: on every recorded
path of π2's prover staged and the frame check, the chain's degenerate events leave in the record the prover's
verifier refusing its own block-fold stream (`HitVB`, the honest witness's polynomial not zero) or the frame check's
degenerate `α` (`HitA`).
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
open Pi2.Sound (runC runC_bind runC_pure runC_sample)
open Pi2.Complete.Alg (comBytes comBytes_length coefBytes halfBytes foldInputsOf blockInputsOf)
open PcsUse (mem_commitQueries_append_left mem_commitQueries_append_right)

theorem slice_append3 (A Q C : Bytes) :
    slice (A ++ Q ++ C) (A.length + Q.length) (A.length + Q.length + C.length) = C := by
  have := Pi2.Complete.Alg.slice_append_right (A ++ Q) C
  simpa using this

theorem slice_append4 (A Q C B : Bytes) :
    slice (A ++ Q ++ C ++ B) (A.length + Q.length + C.length) (A.length + Q.length + C.length + B.length) = B := by
  have := Pi2.Complete.Alg.slice_append_right (A ++ Q ++ C) B
  simpa [Nat.add_assoc] using this

section Draws

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- **`t` drawn and the block fold's stage**: the state hashed with `Q`'s commitment, then with `P`'s coefficients
(`x`), then with the half row; the stream then holds them. -/
theorem runC_tailQ_block (inst : Instance) (hf : inst.spec.fold = .block) (w : Array K) (claim reads : Bytes)
    (alpha gamma : E) (qc : LeanPcs.Commitment) (c : Chan) (hc : c.absorbed = c.cursor)
    (hd : c.cursor = c.data.length) :
    (Option.map fun p : Unit × Chan ↦ p.2.data) <$> runC (tailQ π inst w claim reads alpha gamma qc) c = (do
      let st3 ← Spec.keccak256With π (c.state ++ comBytes qc)
      let st4 ← Spec.keccak256With π (st3 ++ coefBytes (foldInputsOf inst.circuit w (Pi1.challengeOf st3))
        (blockInputsOf inst claim reads alpha gamma (Pi1.challengeOf st3)))
      let _ ← Spec.keccak256With π (st4 ++ halfBytes (foldInputsOf inst.circuit w (Pi1.challengeOf st3))
        (blockInputsOf inst claim reads alpha gamma (Pi1.challengeOf st3)) (Pi1.challengeOf st4))
      pure (some (c.data ++ comBytes qc ++ coefBytes (foldInputsOf inst.circuit w (Pi1.challengeOf st3))
          (blockInputsOf inst claim reads alpha gamma (Pi1.challengeOf st3)) ++
        halfBytes (foldInputsOf inst.circuit w (Pi1.challengeOf st3))
          (blockInputsOf inst claim reads alpha gamma (Pi1.challengeOf st3)) (Pi1.challengeOf st4))) :
      m (Option Bytes)) := by
  unfold tailQ
  rw [hf]
  simp only [foldStage, blockStage, runC_bind, Pi2.Complete.Alg.runC_send, Pi2.Complete.Alg.runC_forIn_send,
    runC_sample, runC_pure, pure_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_apply]
  rw [hc, hd, Pi2.Complete.Alg.slice_append_right]
  refine bind_congr fun st3 ↦ ?_
  simp only [slice_append3]
  refine bind_congr fun st4 ↦ ?_
  simp only [slice_append4]
  refine bind_congr fun _ ↦ ?_
  simp only [Option.map_some, coefBytes, halfBytes, List.append_assoc]
  rfl

end Draws

/-- **The block fold's tail, recorded**: the stream the channel then holds, off two runs. -/
theorem always_recorded_tailQ_block (inst : Instance) (hf : inst.spec.fold = .block) (w : Array K)
    (claim reads : Bytes) (alpha gamma : E) (qc : LeanPcs.Commitment) (c : Chan) (hc : c.absorbed = c.cursor)
    (hd : c.cursor = c.data.length) :
    Always (recorded (runC (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) c)) fun p ↦
      ∀ r, p.1 = some r → ∃ d3 d4, KRun (LeanPcs.commitQueries p.2) (c.state ++ comBytes qc) d3 ∧
        KRun (LeanPcs.commitQueries p.2) (stateOf d3 ++ coefBytes (foldInputsOf inst.circuit w (chalOf d3))
          (blockInputsOf inst claim reads alpha gamma (chalOf d3))) d4 ∧
        r.2.data = c.data ++ comBytes qc ++ coefBytes (foldInputsOf inst.circuit w (chalOf d3))
            (blockInputsOf inst claim reads alpha gamma (chalOf d3)) ++
          halfBytes (foldInputsOf inst.circuit w (chalOf d3))
            (blockInputsOf inst claim reads alpha gamma (chalOf d3)) (chalOf d4) := by
  have h : Always (recorded ((Option.map fun p : Unit × Chan ↦ p.2.data) <$>
      runC (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) c)) fun p ↦
      ∃ d3 d4, KRun (LeanPcs.commitQueries p.2) (c.state ++ comBytes qc) d3 ∧
        KRun (LeanPcs.commitQueries p.2) (stateOf d3 ++ coefBytes (foldInputsOf inst.circuit w (chalOf d3))
          (blockInputsOf inst claim reads alpha gamma (chalOf d3))) d4 ∧
        p.1 = some (c.data ++ comBytes qc ++ coefBytes (foldInputsOf inst.circuit w (chalOf d3))
            (blockInputsOf inst claim reads alpha gamma (chalOf d3)) ++
          halfBytes (foldInputsOf inst.circuit w (chalOf d3))
            (blockInputsOf inst claim reads alpha gamma (chalOf d3)) (chalOf d4)) := by
    rw [runC_tailQ_block _ inst hf w claim reads alpha gamma qc c hc hd]
    refine PcsUse.always_recorded_bind (always_recorded_skeccak _) fun p ⟨d3, h3, e3⟩ ↦ ?_
    refine PcsUse.always_recorded_bind (always_recorded_skeccak _) fun q ⟨d4, h4, e4⟩ ↦ ?_
    refine PcsUse.always_recorded_bind (always_recorded_skeccak _) fun s _ ↦ ?_
    rw [PcsUse.recorded_pure]
    refine ⟨d3, d4, h3.mono fun e he ↦ mem_commitQueries_append_left he, ?_, ?_⟩
    · rw [e3, challengeOf_stateOf] at h4
      exact h4.mono fun e he ↦ by
        simp only [List.append_nil]; exact mem_commitQueries_append_right (mem_commitQueries_append_left he)
    · rw [e3, e4, challengeOf_stateOf, challengeOf_stateOf]
  rw [PcsUse.recorded_map] at h
  refine (always_of_map h).mono fun p ⟨d3, d4, h3, h4, e3⟩ r hr ↦ ⟨d3, d4, h3, h4, ?_⟩
  rw [hr, Option.map_some] at e3
  exact Option.some.inj e3

/-- **π2's verifier at the block fold, recorded**: its label's run, its chain's runs over the stream's segments, the
reduction off the chain's states. -/
theorem always_recorded_verifyWith_block (inst : Instance) (hr : inst.spec.reads = [.hash, .hash, .hash])
    (hf : inst.spec.fold = .block) (hl : inst.spec.logRow = 5) (claim stream publicInput : Bytes)
    (hp : Spec.Pi2.publicInputOf claim = some publicInput) :
    Always (recorded (inst.verifyWith Rpm.queryPermutation claim stream)) fun p ↦
      ∃ d0 sts, KRun (LeanPcs.commitQueries p.2) (Fold.block.name ++ inst.iv ++ claim) d0 ∧
        KChain (LeanPcs.commitQueries p.2) (stateOf d0)
          (Pi2.Sound.segs stream 0 0 (Pi2.Sound.blocksOf .block)) sts ∧
        p.1 = Pi2.Sound.verifyCore .block inst.spec (statementWords publicInput) stream sts := by
  rw [Pi2.Sound.verifyWith_eq Rpm.queryPermutation inst .block hr hf hl, hp]
  refine PcsUse.always_recorded_bind (always_recorded_skeccak _) fun p ⟨d0, h0, e0⟩ ↦ ?_
  rw [PcsUse.recorded_map]
  refine PcsUse.always_map ((always_recorded_chainK _ p.1).mono fun q hq ↦ ⟨d0, q.1, ?_, ?_, rfl⟩)
  · exact h0.mono fun e he ↦ mem_commitQueries_append_left he
  · rw [← e0]
    exact hq.mono fun e he ↦ mem_commitQueries_append_right he

attribute [local irreducible] Security.Recursion.instanceAt Spec.Pi2.planAt Security.Recursion.circuitAt
  Spec.Recursion.instanceAt Spec.Pi2.Plan.witness Spec.Pi2.Plan.words Spec.Pi2.Plan.reads

set_option maxHeartbeats 2000000 in
/-- **π2's prover staged and the frame check at the block fold, recorded**: its chain's degenerate events are hits
of its record. -/
theorem alwaysR_after0_block (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (b : B0)
    (hr : (instOf d b).spec.reads = [.hash, .hash, .hash]) (hf : (instOf d b).spec.fold = .block)
    (hl : (instOf d b).spec.logRow = 5) (hreads : (readsOf d b).length = 120)
    (hsize : (wOf d b).size = 2 ^ (instOf d b).circuit.logN)
    (hP : Spec.Pi2.publicInputOf (claimOf b.2.1).bytes = some b.2.2.2)
    (hw0 : b.2.1.Valid d program → pi1FailsOf d b.1 b.2.1 b.2.2.1 = false →
      Pi2.Complete.wPoly (instOf d b).circuit.logN (wOf d b) ≠ 0) :
    AlwaysR (after0 d b) fun r T ↦ ChainEv d program (mergeE r) →
      HitVB T (instOf d b) (claimOf b.2.1).bytes ∨ HitA T (instOf d b).circuit := by
  unfold after0
  refine alwaysR_lift_bind (R := fun a T ↦ ∃ d0, KRun T ((instOf d b).spec.fold.name ++ (instOf d b).iv ++
    (claimOf b.2.1).bytes) d0 ∧ a = stateOf d0) _ (always_recorded_skeccak _) fun seed T0 ⟨d0, h0, e0⟩ ↦ ?_
  refine alwaysR_someOr_bind (R := fun o T ↦ ∀ cm, o = some cm → ∀ A, Pi2.Sound.Answers A T →
      Pi2.Sound.honestCommitOf A (instOf d b).circuit.witnessShape
        (stackOf (instOf d b).circuit.witnessShape.n (wWordsOf (instOf d b).circuit (wOf d b))) = some cm.commitment)
    _ _ ((Pi2.Sound.always_recorded_commit_facts _ _).mono fun p hp cm hcm ↦ (hp cm hcm).1)
    (fun T _ hc ↦ absurd hc (chainEv_stop (by decide))) fun wCom T1 hW ↦ ?_
  have hW1 := hW wCom rfl
  refine alwaysR_someOr_bind (R := fun o T ↦ ∃ d1 d2,
      KRun T (seed ++ (readsOf d b ++ comBytes wCom.commitment)) d1 ∧
      KRun T (stateOf d1 ++ []) d2 ∧ o = some ((Pi1.challengeOf (stateOf d1), Pi1.challengeOf (stateOf d2)),
        ({ data := readsOf d b ++ comBytes wCom.commitment, cursor := (readsOf d b ++ comBytes wCom.commitment).length,
           absorbed := (readsOf d b ++ comBytes wCom.commitment).length, state := stateOf d2 } : Chan)))
    _ _ (always_recorded_midWQ _ _ _) (fun T ⟨_, _, _, _, h⟩ ↦ absurd h (by simp))
    fun r1 T2 ⟨d1, d2, h1, h2, hr1⟩ ↦ ?_
  obtain rfl := Option.some.inj hr1
  refine alwaysR_someOr_bind' _ _ (fun T hc ↦ absurd hc (chainEv_stop (by decide))) fun qCom T3 ↦ ?_
  have ht := always_recorded_tailQ_block (instOf d b) hf (wOf d b) (claimOf b.2.1).bytes (readsOf d b)
    (Pi1.challengeOf (stateOf d1)) (Pi1.challengeOf (stateOf d2)) qCom.commitment
    { data := readsOf d b ++ comBytes wCom.commitment, cursor := (readsOf d b ++ comBytes wCom.commitment).length,
      absorbed := (readsOf d b ++ comBytes wCom.commitment).length, state := stateOf d2 } rfl rfl
  unfold Pi2.Sound.runC at ht
  refine alwaysR_someOr_bind (R := fun o T ↦ ∀ r, o = some r → ∃ d3 d4,
      KRun T (stateOf d2 ++ comBytes qCom.commitment) d3 ∧
      KRun T (stateOf d3 ++ coefBytes (foldInputsOf (instOf d b).circuit (wOf d b) (chalOf d3))
        (blockInputsOf (instOf d b) (claimOf b.2.1).bytes (readsOf d b) (Pi1.challengeOf (stateOf d1))
          (Pi1.challengeOf (stateOf d2)) (chalOf d3))) d4 ∧
      r.2.data = readsOf d b ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++
        coefBytes (foldInputsOf (instOf d b).circuit (wOf d b) (chalOf d3))
          (blockInputsOf (instOf d b) (claimOf b.2.1).bytes (readsOf d b) (Pi1.challengeOf (stateOf d1))
          (Pi1.challengeOf (stateOf d2)) (chalOf d3)) ++
        halfBytes (foldInputsOf (instOf d b).circuit (wOf d b) (chalOf d3))
          (blockInputsOf (instOf d b) (claimOf b.2.1).bytes (readsOf d b) (Pi1.challengeOf (stateOf d1))
          (Pi1.challengeOf (stateOf d2)) (chalOf d3))
          (chalOf d4)) _ _ ht
    (fun T _ hc ↦ absurd hc (chainEv_stop (by decide))) fun r2 T4 hr2 ↦ ?_
  obtain ⟨d3, d4, h3, h4, hdata⟩ := hr2 r2 rfl
  rw [hf] at h0
  subst e0
  have hl5 : (instOf d b).circuit.logRow = 5 := hl
  have hstream : r2.2.data = blockStreamOf (instOf d b) (claimOf b.2.1).bytes (readsOf d b) (wOf d b)
      wCom.commitment qCom.commitment (chalOf d1) (chalOf d2) (chalOf d3) (chalOf d4) := by
    rw [hdata, challengeOf_stateOf, challengeOf_stateOf]
    rfl
  have hlen : r2.2.data.length = 728 := by
    rw [hdata]
    simp only [List.length_append, hreads, comBytes_length, coefBytes_length, halfBytes_length hl5]
  refine alwaysR_someOr_bind (R := fun o T ↦ ∃ d0' sts,
      KRun T (Fold.block.name ++ (instOf d b).iv ++ (claimOf b.2.1).bytes) d0' ∧
      KChain T (stateOf d0') (Pi2.Sound.segs r2.2.data 0 0 (Pi2.Sound.blocksOf .block)) sts ∧
      o = Pi2.Sound.verifyCore .block (instOf d b).spec (statementWords b.2.2.2) r2.2.data sts) _ _
    (always_recorded_verifyWith_block _ hr hf hl _ _ _ hP) (fun T hR hc ↦ ?_) fun reduced T5 _ ↦ ?_
  · obtain ⟨d0', sts, h0', hk, hv⟩ := hR
    obtain ⟨hvalid, hpf, -⟩ := hc
    left
    rw [hstream] at hk hv
    rw [challengeOf_stateOf, challengeOf_stateOf] at h4
    have sub : ∀ e ∈ T1, e ∈ T0 ++ (T1 ++ (T2 ++ (T3 ++ (T4 ++ T)))) := fun e he ↦ by simp [he]
    exact ⟨_, b.2.2.2, readsOf d b, wCom.commitment, qCom.commitment, wOf d b, d0, d1, d2, d3, d4, d0', sts, hP,
      hreads, ⟨hsize, fun A hA ↦ hW1 A (hA.anti sub)⟩, hw0 hvalid hpf,
      h0.mono fun e he ↦ by simp [he], h1.mono fun e he ↦ by simp [he], h2.mono fun e he ↦ by simp [he],
      h3.mono fun e he ↦ by simp [he], h4.mono fun e he ↦ by simp [he], h0'.mono fun e he ↦ by simp [he],
      hk.mono fun e he ↦ by simp [he], hv.symm⟩
  refine alwaysR_someOr_bind' _ _ (fun T hc ↦ absurd hc (chainEv_stop (by decide))) fun sCom T6 ↦ ?_
  refine alwaysR_someOr_bind' _ _ (fun T hc ↦ absurd hc (chainEv_stop (by decide))) fun pw T7 ↦ ?_
  refine alwaysR_someOr_bind' _ _ (fun T hc ↦ absurd hc (chainEv_stop (by decide))) fun ps T8 ↦ ?_
  refine alwaysR_someOr_bind' _ _ (fun T hc ↦ absurd hc (chainEv_stop (by decide))) fun pq T9 ↦ ?_
  have hc6 := always_recorded_checkTWith d b.1 (frameOf b.2.1 b.2.2.1 ⟨r2.2.data,
    (((instOf d b).claims reduced).drop (instOf d b).pi1Calls.length).zip [pw, ps, pq]⟩) hr
  refine alwaysR_lift_bind (R := fun r T ↦ ∀ h, r.1 = some h → ∃ input P d0 sts,
      Frame.piopInput (frameOf b.2.1 b.2.2.1 ⟨r2.2.data,
        (((instOf d b).claims reduced).drop (instOf d b).pi1Calls.length).zip [pw, ps, pq]⟩).data = some input ∧
      Spec.Pi2.publicInputOf (input.take claimBytesLen) = some P ∧
      KRun T ((instanceAt d b.1).spec.fold.name ++ (instanceAt d b.1).iv ++ input.take claimBytesLen) d0 ∧
      KChain T (stateOf d0) (Pi2.Sound.segs (input.drop claimBytesLen) 0 0 Pi2.Sound.headBlocks) sts ∧
      headOfRs (statementWords P) (Pi2.Sound.results (input.drop claimBytesLen) 0 Pi2.Sound.headBlocks sts) = some h)
    _ hc6 fun r T10 hr10 ↦ ?_
  refine alwaysR_pure _ fun hc ↦ ?_
  obtain ⟨⟨hpi, -, -, ha, hz⟩, -, hs⟩ := hc
  rcases hs with hs | ⟨-, h, hh, hb⟩
  · cases hs
  right
  obtain ⟨input, P, d0'', sts, hin, hP', k0, kc, khead⟩ := hr10 h hh
  have hpi' : b.2.1.publicInput.length = 32 := hpi
  obtain ⟨hk32, hm32, hkz, hcl, -⟩ := claimOf_facts hpi' ha hz
  set L := b.2.2.1.openings.map Prod.fst ++ ((((instOf d b).claims reduced).drop (instOf d b).pi1Calls.length).zip
      [pw, ps, pq]).map Prod.fst
  have hS : (Frame.pcsStatement L).length = 40 :=
    Membership.Completeness.pcsStatement_length (fun x ↦ keccakF1600 x) L
  change Frame.piopInput (Frame.proofFrame (claimOf b.2.1) (Frame.pcsStatement L) r2.2.data) = some input at hin
  rw [(frame_parse32 hk32 hm32 hkz hS).1] at hin
  obtain rfl := Option.some.inj hin
  rw [List.take_left' hcl] at k0
  rw [List.drop_left' hcl] at kc khead
  exact (frame_hitA (by omega) k0 kc khead hb).mono fun e he ↦ by simp [he]

end Recursion.Complete

/-- info: 'Recursion.Complete.alwaysR_after0_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.alwaysR_after0_block

end
