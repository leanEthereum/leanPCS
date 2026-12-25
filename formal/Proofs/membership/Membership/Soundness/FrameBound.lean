module

public import Membership.Soundness.Runs

/-!
# The frame's bound

**`frame_le`**: a frame accepted with openings of other claims than the PIOP's has two lists of claims of one
`pcs_statement` in the transcript, both computed over the model's `π` (the PIOP's, returned by the contract, and the
openings', computed by the block; `always_experimentC`): `PcsUse.statementCollision_le` on the capped experiment
(`Pr_capped`), of at most `gameCalls Q` calls: `frameTerm Q = gameCalls Q² / 2^256` (Keccak-256's 256 bits), and
capacity collisions and the transfer's.
-/

@[expose] public section

open Security

namespace Membership.Soundness

open Spec LeanPcs.Protocol
open Security.Frame (recorded)
open PcsUse (Always)
open Security.Membership (proofCalls)

/-- The PIOP's claims, as the contract returned them. -/
theorem claimBytesOf_view {o : TraceOutcome} {v : View} (h : o.accepted = true) (hv : o.view = some v) :
    claimBytesOf v.index v.input v.reads.chals = some v.claimBytes := by
  obtain ⟨v', hv', -, -, -, -, hcl, -⟩ := view_of_accepted h
  rw [hv] at hv'
  cases hv'
  simp [claimBytesOf, hcl, View.claimBytes]

/-- **A frame mismatch is a collision of statements in the transcript.** -/
theorem colliding_of_mismatch {o : TraceOutcome} {Lv : Rpm.Log} (hr : VerifierRuns (LeanPcs.commitQueries Lv) o)
    (h : FrameMismatch o) : PcsUse.CollidingStatements (LeanPcs.commitQueries (o.log ++ Lv)) := by
  obtain ⟨hacc, v, hv, hne⟩ := h
  obtain ⟨v', hv', hi, hin, hst, hrd, -, hret⟩ := view_of_accepted hacc
  rw [hv] at hv'
  cases hv'
  obtain ⟨verdicts, computed, hch, hcomp, -, -⟩ := checked_of_accepted hacc hv
  obtain ⟨input, hin', -, hpiop, hblock⟩ := hr v.index v.reads hi hrd
  rw [hin] at hin'
  cases hin'
  have h1 := hpiop _ (claimBytesOf_view hacc hv)
  have h2 := hblock _ _ hch
  rw [hcomp, ← hret] at h2
  exact ⟨_, _, _, fun he ↦ hne he.symm, h1.mono fun _ ↦ PcsUse.mem_commitQueries_append_right,
    h2.mono fun _ ↦ PcsUse.mem_commitQueries_append_right⟩

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- The frame's arithmetic. -/
theorem frame_arith (Q : ℕ) :
    (((Security.Membership.gameCalls Q : ℕ) : ℚ) * ((2 * Security.Membership.gameCalls Q : ℕ) : ℚ) / 2 ^ 512 +
        ((Security.Membership.gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508) +
      (((Security.Membership.gameCalls Q : ℕ) : ℚ) * ((Security.Membership.gameCalls Q * 2 ^ 64 : ℕ) : ℚ) / 2 ^ 320 +
        ((Security.Membership.gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508) =
      Security.Membership.frameTerm Q +
        (((Security.Membership.gameCalls Q : ℕ) : ℚ) * ((2 * Security.Membership.gameCalls Q : ℕ) : ℚ) / 2 ^ 512 +
          2 * (((Security.Membership.gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508)) := by
  unfold Security.Membership.frameTerm
  push_cast
  ring

/-- **The frame's bound.** -/
theorem frame_le (adversary : Security.Membership.Adversary) (Q : ℕ) (hb : Budget adversary Q) :
    Rpm.Pr (Rpm.run (experimentT adversary)) FrameMismatch ≤
      Security.Membership.frameTerm Q +
        (((Security.Membership.gameCalls Q : ℕ) : ℚ) * ((2 * Security.Membership.gameCalls Q : ℕ) : ℚ) / 2 ^ 512 +
          2 * (((Security.Membership.gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508)) := by
  refine (Pr_capped adversary _ fun o h ↦ h.1).trans ?_
  rw [PcsUse.Pr_run_recorded, ← frame_arith]
  refine (PcsUse.Pr_run_le_of_always (always_experimentC adversary) fun p hp hm ↦ ?_).trans
    (PcsUse.statementCollision_le _ (experimentC_cost hb))
  obtain ⟨Lv, hL, hr⟩ := hp
  rw [hL]
  exact colliding_of_mismatch hr hm

end Membership.Soundness

end
