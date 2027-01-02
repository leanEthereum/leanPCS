-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Soundness/Games.lean`, for v5p at `2^22` rows and any circuit.
module

public import Plain.Soundness.End
public import Plain.Claims.Accepts
public import Membership.Soundness.Games
public import PcsUse.Chain
public import PcsUse.Games
public import PcsUse.Complete
public import PcsUse.Sponge
public import PcsUse.Basic
public import PcsUse.Cost
public import LeanPcs.Sound.Calls
public import LeanPcs.Natural

/-!
# The traced experiment as a recorded game

The traced experiment (`experimentT`) is the setup's record, the adversary's record, then the frame check
(`experimentT_eq`, the shape of `PcsUse.recordedSeq`). Its events that need an accepted frame are no likelier than
in the **capped experiment** (`experimentC`, `Pr_capped`), which verifies the openings only when the frame could be
accepted: at most 64 claims, each well-formed, so its calls are bounded (`Chals.lean`, `experimentC_cost`).
-/

@[expose] public section

open Security

open OracleComp OracleSpec

namespace Plain.Soundness

open PcsUse.Chain

open Spec Spec.Membership LeanVM.Parameters LeanPcs.Protocol LeanPcs.Field Spec.Plain LeanVM.Protocol
open Security.Frame (recorded)
open Plain.Model (setupCalls indexOpenCalls)

/-! ## The traced experiment's parts -/

variable (sigma : Array Nat)

/-- The setup, its calls not recorded. -/
def setupC : Rpm.Comp (Option Spec.LeanPcs.Commitment) :=
  (·.map (·.commitment)) <$> Spec.LeanPcs.Prover.commit Rpm.queryPermutation plainIndexShape (plainIndexWords sigma)

/- Membership's: the adversary given the setup's commitment (`adv`, `adv_cost`), a frame that could be accepted
(`capped`). -/
export Membership.Soundness (adv adv_cost capped)

/-- The frame check after the setup's and the adversary's records, with the check `check`. -/
def checkWith (check : Spec.LeanPcs.Commitment → Security.Frame.Attempt → Rpm.Comp (Option FrameReads))
    (z : (Option Spec.LeanPcs.Commitment × Rpm.Log) × (Security.Frame.Attempt × Rpm.Log)) : Rpm.Comp TraceOutcome :=
  match z.1.1 with
  | none => pure ⟨default, z.1.2 ++ z.2.2, none, none⟩
  | some index => (fun reads ↦ ⟨z.2.1, z.1.2 ++ z.2.2, some index, reads⟩) <$> check index z.2.1

/-- **The traced experiment is the setup's record, the adversary's record, then the frame check.** -/
theorem experimentT_eq (adversary : Security.Membership.Adversary) :
    experimentT sigma adversary = PcsUse.recordedSeq (setupC sigma) (adv adversary) >>= checkWith acceptsT := by
  unfold experimentT PcsUse.recordedSeq
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun p ↦ ?_
  obtain ⟨index, setupLog⟩ := p
  rcases index with _ | index
  · show _ = recorded (pure default : Rpm.Comp Security.Frame.Attempt) >>= _
    rw [PcsUse.recorded_pure, pure_bind]
    simp [checkWith]
  · refine bind_congr fun q ↦ ?_
    obtain ⟨attempt, log⟩ := q
    simp only [checkWith, map_eq_bind_pure_comp]
    rfl

/-! ## The capped experiment -/

/-- The frame check, only for a frame that could be accepted. -/
def acceptsC (index : Spec.LeanPcs.Commitment) (attempt : Security.Frame.Attempt) : Rpm.Comp (Option FrameReads) :=
  if capped attempt then acceptsT index attempt else pure none

/-- **The capped experiment.** -/
def experimentC (adversary : Security.Membership.Adversary) : Rpm.Comp TraceOutcome :=
  PcsUse.recordedSeq (setupC sigma) (adv adversary) >>= checkWith acceptsC

/-- An accepted frame could be accepted. -/
theorem capped_of_verdict {index : Spec.LeanPcs.Commitment} {attempt : Security.Frame.Attempt}
    {r : Option FrameReads} (h : verdict index attempt r = true) : capped attempt = true := by
  rcases r with _ | ⟨chals, returned, _ | ⟨verdicts, computed⟩⟩
  · cases h
  · simp only [verdict] at h
    split at h <;> simp at h
  · simp only [verdict] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨-, ⟨⟨⟨⟨-, hD⟩, hE⟩, -⟩, -⟩⟩ := h
      unfold capped
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hD, hE⟩
    · cases h

/-- A frame that could not be accepted is not. -/
theorem verdict_of_not_capped {index : Spec.LeanPcs.Commitment} {attempt : Security.Frame.Attempt}
    (h : capped attempt = false) (r : Option FrameReads) : verdict index attempt r = false := by
  by_contra hv
  rw [Bool.not_eq_false] at hv
  rw [capped_of_verdict hv] at h
  cases h

/-- **An event of an accepted frame is no likelier than in the capped experiment.** -/
theorem Pr_capped (adversary : Security.Membership.Adversary) (E : TraceOutcome → Prop)
    (hE : ∀ o, E o → o.accepted = true) :
    Rpm.Pr (Rpm.run (experimentT sigma adversary)) E ≤ Rpm.Pr (Rpm.run (experimentC sigma adversary)) E := by
  rw [experimentT_eq, experimentC]
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ (PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun z E' ↦ ?_) [])
  unfold checkWith
  rcases z.1.1 with _ | index
  · exact le_rfl
  · dsimp only
    unfold acceptsC
    by_cases hc : capped z.2.1 = true
    · simp only [hc, ite_true, le_rfl]
    · rw [PcsUse.Pr_runFrom_map]
      refine le_of_eq_of_le (PcsUse.Pr_runFrom_eq_zero _ _ _ fun r hr ↦ ?_) zero_le
      have := hE _ hr
      simp only [TraceOutcome.accepted] at this
      rw [verdict_of_not_capped (by simpa using hc)] at this
      exact Bool.false_ne_true this

/-! ## The capped experiment's calls -/

/-- leanPCS's commitment at the index's `2^24` words makes `setupCalls` calls. -/
theorem commitCost_index : LeanPcs.Zk.Masked.Calls.commitCost plainIndexShape = setupCalls :=
  Membership.Soundness.commitCost_index

/-- leanPCS's opening at the index's `2^24` words makes at most `indexOpenCalls` calls. -/
theorem openCost_index :
    LeanPcs.Zk.Masked.Calls.openCost LeanVM.Prover.grindTries plainIndexShape = indexOpenCalls :=
  Membership.Soundness.openCost_index

/-- The capped setup costs at most `setupCalls`. -/
theorem setupC_cost : (setupC sigma).QueryCostAtMost Rpm.permutationCallCost setupCalls :=
  cost_map _ (commitCost_index ▸ PcsUse.commit_cost' _ _)

end Plain.Soundness

end
