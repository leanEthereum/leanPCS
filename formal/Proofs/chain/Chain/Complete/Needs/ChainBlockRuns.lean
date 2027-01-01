module

public import Chain.Complete.Needs.ChainGame
public import Chain.Complete.Needs.ChainBlockV
public import Chain.Complete.Needs.ChainRuns
public import Chain.Complete.Needs.ChainV
public import Chain.Complete.Needs.Stream

/-!
# π2's honest chain at the block fold and a target, recorded

The block fold's tail after `Q`'s commitment, run (`runC_tailQ_block`) and as a run of its record
(`always_recorded_tailQ_block`). At the block fold, the chain's degenerate events after π1's proof are hits of the
record (`alwaysR_after0_block`).
-/

@[expose] public section

open Security

namespace Chain.Complete

section

open Security

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open PcsUse (Always)
open Security.Frame (recorded)
open LeanVM (PermutationTranscript)
open Spec.LeanPcs (Digest320)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf length_stateOf)
open PcsUse.Honest (AlwaysR alwaysR_bind alwaysR_lift_bind alwaysR_pure alwaysR_throw someOr mergeE)
open Pi2.Sound (runC runC_bind runC_pure runC_sample)
open Pi2.Complete.Alg (wWordsOf comBytes comBytes_length coefBytes halfBytes foldInputsOf blockInputsOf)
open PcsUse (mem_commitQueries_append_left mem_commitQueries_append_right)

/-- The third of three appended strings, sliced at their lengths. -/
theorem slice_append3 (A Q C : Bytes) :
    slice (A ++ Q ++ C) (A.length + Q.length) (A.length + Q.length + C.length) = C := by
  have := Pi2.Complete.Alg.slice_append_right (A ++ Q) C
  simpa using this

/-- The fourth of four appended strings, sliced at their lengths. -/
theorem slice_append4 (A Q C B : Bytes) :
    slice (A ++ Q ++ C ++ B) (A.length + Q.length + C.length) (A.length + Q.length + C.length + B.length) = B := by
  have := Pi2.Complete.Alg.slice_append_right (A ++ Q ++ C) B
  simpa [Nat.add_assoc] using this

section Draws

variable {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)

/-- **`t` drawn and the block fold's stage**: the state hashed with `Q`'s commitment, then with `P`'s coefficients
(`x`), then with the half row; the stream then holds them. -/
theorem runC_tailQ_block (inst : Instance) (hf : inst.spec.fold = .block) (w : Array K) (claim reads : Bytes)
    (alpha gamma : E) (qc : Spec.LeanPcs.Commitment) (c : Chan) (hc : c.absorbed = c.cursor)
    (hd : c.cursor = c.data.length) :
    (Option.map fun p : Unit × Chan ↦ p.2.data) <$> runC (tailQ π inst w claim reads alpha gamma qc) c = (do
      let st3 ← Spec.Chain.chainStateWith π (c.state ++ comBytes qc)
      let st4 ← Spec.Chain.chainStateWith π (st3 ++ coefBytes (foldInputsOf inst.circuit w (Spec.Chain.challengeOf st3))
        (blockInputsOf inst claim reads alpha gamma (Spec.Chain.challengeOf st3)))
      let _ ← Spec.Chain.chainStateWith π (st4 ++ halfBytes (foldInputsOf inst.circuit w (Spec.Chain.challengeOf st3))
        (blockInputsOf inst claim reads alpha gamma (Spec.Chain.challengeOf st3)) (Spec.Chain.challengeOf st4))
      pure (some (c.data ++ comBytes qc ++ coefBytes (foldInputsOf inst.circuit w (Spec.Chain.challengeOf st3))
          (blockInputsOf inst claim reads alpha gamma (Spec.Chain.challengeOf st3)) ++
        halfBytes (foldInputsOf inst.circuit w (Spec.Chain.challengeOf st3))
          (blockInputsOf inst claim reads alpha gamma (Spec.Chain.challengeOf st3)) (Spec.Chain.challengeOf st4))) :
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
    (claim reads : Bytes) (alpha gamma : E) (qc : Spec.LeanPcs.Commitment) (c : Chan) (hc : c.absorbed = c.cursor)
    (hd : c.cursor = c.data.length) :
    Always (recorded (runC (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) c)) fun p ↦
      ∀ r, p.1 = some r → ∃ d3 d4, ChainRun (LeanPcs.commitQueries p.2) (c.state ++ comBytes qc) d3 ∧
        ChainRun (LeanPcs.commitQueries p.2) (stateOf d3 ++ coefBytes (foldInputsOf inst.circuit w (chalOf d3))
          (blockInputsOf inst claim reads alpha gamma (chalOf d3))) d4 ∧
        r.2.data = c.data ++ comBytes qc ++ coefBytes (foldInputsOf inst.circuit w (chalOf d3))
            (blockInputsOf inst claim reads alpha gamma (chalOf d3)) ++
          halfBytes (foldInputsOf inst.circuit w (chalOf d3))
            (blockInputsOf inst claim reads alpha gamma (chalOf d3)) (chalOf d4) := by
  have h : Always (recorded ((Option.map fun p : Unit × Chan ↦ p.2.data) <$>
      runC (tailQ Rpm.queryPermutation inst w claim reads alpha gamma qc) c)) fun p ↦
      ∃ d3 d4, ChainRun (LeanPcs.commitQueries p.2) (c.state ++ comBytes qc) d3 ∧
        ChainRun (LeanPcs.commitQueries p.2) (stateOf d3 ++ coefBytes (foldInputsOf inst.circuit w (chalOf d3))
          (blockInputsOf inst claim reads alpha gamma (chalOf d3))) d4 ∧
        p.1 = some (c.data ++ comBytes qc ++ coefBytes (foldInputsOf inst.circuit w (chalOf d3))
            (blockInputsOf inst claim reads alpha gamma (chalOf d3)) ++
          halfBytes (foldInputsOf inst.circuit w (chalOf d3))
            (blockInputsOf inst claim reads alpha gamma (chalOf d3)) (chalOf d4)) := by
    rw [runC_tailQ_block _ inst hf w claim reads alpha gamma qc c hc hd]
    refine PcsUse.always_recorded_bind (always_recorded_schain _) fun p ⟨d3, h3, e3⟩ ↦ ?_
    refine PcsUse.always_recorded_bind (always_recorded_schain _) fun q ⟨d4, h4, e4⟩ ↦ ?_
    refine PcsUse.always_recorded_bind (always_recorded_schain _) fun s _ ↦ ?_
    rw [PcsUse.recorded_pure]
    refine ⟨d3, d4, h3.mono fun e he ↦ mem_commitQueries_append_left he, ?_, ?_⟩
    · rw [e3, challengeOf_stateOf] at h4
      exact h4.mono fun e he ↦ by
        simp only [List.append_nil]; exact mem_commitQueries_append_right (mem_commitQueries_append_left he)
    · rw [e3, e4, challengeOf_stateOf, challengeOf_stateOf]
  rw [PcsUse.recorded_map] at h
  refine (PcsUse.always_of_map h).mono fun p ⟨d3, d4, h3, h4, e3⟩ r hr ↦ ⟨d3, d4, h3, h4, ?_⟩
  rw [hr, Option.map_some] at e3
  exact Option.some.inj e3

end

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open PcsUse (Always)
open Security.Frame (recorded)
open LeanVM (PermutationTranscript)
open Spec.LeanPcs (Digest320)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf length_stateOf)
open PcsUse.Honest (AlwaysR alwaysR_bind alwaysR_lift_bind alwaysR_pure alwaysR_throw someOr mergeE)
open Pi2.Sound (runC runC_bind runC_pure runC_sample)
open Pi2.Complete.Alg (wWordsOf comBytes comBytes_length coefBytes halfBytes foldInputsOf blockInputsOf)
open PcsUse (mem_commitQueries_append_left mem_commitQueries_append_right)

attribute [local irreducible] Chain.Target.instanceAt Chain.Target.planAt Chain.Target.circuitAt
  Spec.Pi2.Plan.witness Spec.Pi2.Plan.words Spec.Pi2.Plan.reads

/-- On π2's prover staged and the frame check at the block fold, the chain's degenerate events are hits of the
record. -/
theorem alwaysR_after0_block (T : Target) (b : B0)
    (hr : (instOf T b).spec.reads = [.hash, .hash, .hash]) (hf : (instOf T b).spec.fold = .block)
    (hl : (instOf T b).spec.logRow = 5) (hreads : (readsOf T b).length = 120)
    (hsize : (wOf T b).size = 2 ^ (instOf T b).circuit.logN)
    (hP : Spec.Pi2.publicInputOf b.claim.bytes = some b.publicInput) (hcf : ClaimFacts b.claim)
    (hw0 : Pi2.Complete.wPoly (instOf T b).circuit.logN (wOf T b) ≠ 0) :
    AlwaysR (after0 T b) fun r R ↦ ChainEv (mergeE r) →
      HitVB R (instOf T b) b.claim.bytes ∨ HitA R (instOf T b).circuit := by
  unfold after0
  refine alwaysR_lift_bind (R := fun a R ↦ ∃ d0, ChainRun R ((instOf T b).spec.fold.name ++ (instOf T b).iv ++
    b.claim.bytes) d0 ∧ a = stateOf d0) _ (always_recorded_schain _) fun seed R0 ⟨d0, h0, e0⟩ ↦ ?_
  refine alwaysR_someOr_bind (R := fun o R ↦ ∀ cm, o = some cm → ∀ A, Pi2.Sound.Answers A R →
      Pi2.Sound.honestCommitOf A (instOf T b).circuit.witnessShape
        (stackOf (instOf T b).circuit.witnessShape.n (wWordsOf (instOf T b).circuit (wOf T b))) = some cm.commitment)
    _ _ ((Pi2.Sound.always_recorded_commit_facts _ _).mono fun p hp cm hcm ↦ (hp cm hcm).1)
    (fun R _ hc ↦ absurd hc (chainEv_stop (by decide))) fun wCom R1 hW ↦ ?_
  have hW1 := hW wCom rfl
  refine alwaysR_someOr_bind (R := fun o R ↦ ∃ r1,
      RChain R (seed ++ (readsOf T b ++ comBytes wCom.commitment)) r1 ∧
      o = some ((Pi2.Sound.chalOf r1, Spec.Chain.challengeAt r1 1),
        ({ data := readsOf T b ++ comBytes wCom.commitment, cursor := (readsOf T b ++ comBytes wCom.commitment).length,
           absorbed := (readsOf T b ++ comBytes wCom.commitment).length, state := r1.take Spec.Chain.stateBytes } :
          Chan)))
    _ _ (always_recorded_midWQ _ _ _) (fun R ⟨_, _, h⟩ ↦ absurd h (by simp))
    fun r1' R2 ⟨r1, h1, hr1⟩ ↦ ?_
  obtain rfl := Option.some.inj hr1
  refine alwaysR_someOr_bind' _ _ (fun R hc ↦ absurd hc (chainEv_stop (by decide))) fun qCom R3 ↦ ?_
  have ht := always_recorded_tailQ_block (instOf T b) hf (wOf T b) b.claim.bytes (readsOf T b)
    (Pi2.Sound.chalOf r1) (Spec.Chain.challengeAt r1 1) qCom.commitment
    { data := readsOf T b ++ comBytes wCom.commitment, cursor := (readsOf T b ++ comBytes wCom.commitment).length,
      absorbed := (readsOf T b ++ comBytes wCom.commitment).length, state := r1.take Spec.Chain.stateBytes } rfl rfl
  unfold Pi2.Sound.runC at ht
  refine alwaysR_someOr_bind (R := fun o R ↦ ∀ r, o = some r → ∃ d3 d4,
      ChainRun R (r1.take Spec.Chain.stateBytes ++ comBytes qCom.commitment) d3 ∧
      ChainRun R (stateOf d3 ++ coefBytes (foldInputsOf (instOf T b).circuit (wOf T b) (chalOf d3))
        (blockInputsOf (instOf T b) b.claim.bytes (readsOf T b) (Pi2.Sound.chalOf r1)
          (Spec.Chain.challengeAt r1 1) (chalOf d3))) d4 ∧
      r.2.data = readsOf T b ++ comBytes wCom.commitment ++ comBytes qCom.commitment ++
        coefBytes (foldInputsOf (instOf T b).circuit (wOf T b) (chalOf d3))
          (blockInputsOf (instOf T b) b.claim.bytes (readsOf T b) (Pi2.Sound.chalOf r1)
          (Spec.Chain.challengeAt r1 1) (chalOf d3)) ++
        halfBytes (foldInputsOf (instOf T b).circuit (wOf T b) (chalOf d3))
          (blockInputsOf (instOf T b) b.claim.bytes (readsOf T b) (Pi2.Sound.chalOf r1)
          (Spec.Chain.challengeAt r1 1) (chalOf d3))
          (chalOf d4)) _ _ ht
    (fun R _ hc ↦ absurd hc (chainEv_stop (by decide))) fun r2 R4 hr2 ↦ ?_
  obtain ⟨d3, d4, h3, h4, hdata⟩ := hr2 r2 rfl
  rw [hf] at h0
  subst e0
  have hl5 : (instOf T b).circuit.logRow = 5 := hl
  have hstream : r2.2.data = blockStreamOf (instOf T b) b.claim.bytes (readsOf T b) (wOf T b)
      wCom.commitment qCom.commitment (Pi2.Sound.chalOf r1) (Spec.Chain.challengeAt r1 1) (chalOf d3) (chalOf d4) := by
    rw [hdata]
    rfl
  have hlen : r2.2.data.length = 680 := by
    rw [hdata]
    simp only [List.length_append, hreads, comBytes_length, coefBytes_length, halfBytes_length hl5]
  refine alwaysR_someOr_bind (R := fun o R ↦ ∃ d0' sts,
      ChainRun R (Fold.block.name ++ (instOf T b).iv ++ b.claim.bytes) d0' ∧
      KChain R (stateOf d0') (Pi2.Sound.segs r2.2.data 0 0 (Pi2.Sound.blocksOf .block)) sts ∧
      o = Pi2.Sound.verifyCore .block (instOf T b).spec (statementWords b.publicInput) r2.2.data sts) _ _
    (always_recorded_verifyWith _ hr hf hl _ _ _ hP) (fun R hR hc ↦ ?_) fun reduced R5 _ ↦ ?_
  · obtain ⟨d0', sts, h0', hk, hv⟩ := hR
    left
    rw [hstream] at hk hv
    have sub : ∀ e ∈ R1, e ∈ R0 ++ (R1 ++ (R2 ++ (R3 ++ (R4 ++ R)))) := fun e he ↦ by simp [he]
    exact ⟨_, b.publicInput, readsOf T b, wCom.commitment, qCom.commitment, wOf T b, d0, r1, d3, d4, d0', sts, hP,
      hreads, ⟨hsize, fun A hA ↦ hW1 A (hA.anti sub)⟩, hw0,
      h0.mono fun e he ↦ by simp [he], h1.mono fun e he ↦ by simp [he],
      h3.mono fun e he ↦ by simp [he], h4.mono fun e he ↦ by simp [he], h0'.mono fun e he ↦ by simp [he],
      hk.mono fun e he ↦ by simp [he], hv.symm⟩
  exact (alwaysR_after_verify T b hcf hr wCom qCom r2.2.data (by omega) reduced).mono
    fun _ _ h hc ↦ Or.inr ((h hc).mono fun e he ↦ by simp [he])

end Chain.Complete

end
