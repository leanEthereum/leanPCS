module

public import VerifierCircuit.Proof.FinishReplayLift
public import VerifierCircuit.Proof.KeccakRecording
public import VerifierCircuit.Proof.FinishUReadySizes

/-! # The finisher preserves the invariant needed by the Keccak recording

The allocation lemmas supply the run and the wire bounds. The readiness lemmas apply to that same run. -/

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof
open Spec.VerifierCircuit

instance : KeccakSteps FinishReady where
  allocated := FinishReady.allocated
  add hs a b ha hb := FinishReplay.of_step hs (add_replay hs.allocated a b ha hb) (readyAdd a b ha hb)
  mul hs a b ha hb := FinishReplay.of_step hs (mul_replay hs.allocated a b ha hb) (readyMul a b ha hb)
  sum hs xs hx := FinishReplay.of_step hs (sum_replay hs.allocated xs hx) (sum_ready xs hx)
  kernel hs xs hx := FinishReplay.of_step hs (eqKernel_replay hs.allocated xs hx) (eqKernel_ready hx)
  dot hs xs ys hx hy len := FinishReplay.of_step hs (dot_replay hs.allocated xs ys hx hy len) (dot_ready hx hy)
  poly hs xs hx r hr := FinishReplay.of_step hs (polyEval_replay hs.allocated xs hx r hr) (polyEval_ready xs r hx hr)
  powers hs r hr n := FinishReplay.of_step hs (powers_replay hs.allocated r hr n) (powers_ready n hr)
  eqEval hs xs ys hx hy len := FinishReplay.of_step hs (eqEval_replay hs.allocated xs ys hx hy len) (eqEval_ready hx hy)
  multilinear hs xs pt hx hp len :=
    FinishReplay.of_step hs (multilinearEval_replay hs.allocated xs pt hx hp len) (multilinearEval_ready hx hp)

instance : KeccakRecords FinishReady where
  sample hs ht := FinishRecordingStage.of_step hs ht.1 (sample_stage hs.allocated ht.1).recording (sample_ready _ _)
  sampleAfter hs ht :=
    FinishRecordingStage.of_step hs ht.1 (sample_after_stage hs.allocated ht).recording (sample_ready _ _)
  first hs ht :=
    FinishRecordingStage.of_step hs ht.1 (nextScalar_first hs.allocated ht).recording (nextScalar_ready _ _)
  scalars hs ht n :=
    FinishRecordingStage.of_step hs ht.1 (nextScalars_stage hs.allocated ht n).recording (nextScalars_ready _ _ n)
  samples hs ht n :=
    FinishRecordingStage.of_step hs ht.1 (samples_stage hs.allocated ht n).recording (samples_ready _ _ n)
  sumcheck hs ht n m pos a ha := FinishRecordingStage.of_step hs ht.1
    (plainSumcheck_wire_stage hs.allocated ht n m pos a ha).recording
    (sumcheck_ready _ a n _ ha fun e me x hx => by obtain ⟨_,rfl⟩ := List.mem_replicate.mp me; cases hx)
  assertEq hs ht ha hb wires := FinishRecordingStage.of_step hs ht.1
    (assertEq_cells_records hs.allocated ht ha hb wires) (ReadyWalk.liftBuild (readyAssertEq _ _ ha hb))
  activeRounds hs o start tail ho :=
    ReplayFor.selectors o start tail (FinishReplay.of_step hs (mask_replay hs.allocated o ho) (OneHot.mask_ready ho))

end VerifierCircuit.Proof
