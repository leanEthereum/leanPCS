module

public import Membership.Soundness.Runs

/-!
# The frame's bound

**`frame_le`**: a frame accepted with openings of other claims than the PIOP's has two lists of claims of one
`pcs_statement` in the transcript, both computed over the model's `π` (the PIOP's, returned by the contract, and the
openings', computed by the block; `always_experimentC`): `PcsUse.statementCollision_le` on the capped experiment
(`Pr_capped`), of at most `Q + 2^40 + 2^20` calls, below `(Q + 2^33)/2^128 + (Q + 2^33)²/2^256` for `Q < 2^126`.
-/

@[expose] public section

namespace Membership.Soundness

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Security.Frame (recorded)
open PcsUse (Always)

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

set_option exponentiation.threshold 1024 in
/-- The frame's arithmetic. -/
theorem frame_arith (Q : ℕ) (hQ : Q < 2 ^ 126) :
    (((2 ^ 40 + Q + 2 ^ 20 : ℕ) : ℚ) * ((2 * (2 ^ 40 + Q + 2 ^ 20) : ℕ) : ℚ) / 2 ^ 512 +
        ((2 ^ 40 + Q + 2 ^ 20 : ℕ) : ℚ) ^ 2 / 2 ^ 508) +
      (((2 ^ 40 + Q + 2 ^ 20 : ℕ) : ℚ) * (((2 ^ 40 + Q + 2 ^ 20) * 2 ^ 64 : ℕ) : ℚ) / 2 ^ 320 +
        ((2 ^ 40 + Q + 2 ^ 20 : ℕ) : ℚ) ^ 2 / 2 ^ 508) ≤
      ((Q : ℚ) + 2 ^ 33) / 2 ^ 128 + ((Q : ℚ) + 2 ^ 33) ^ 2 / 2 ^ 256 := by
  have hq0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hq : (Q : ℚ) ≤ 2 ^ 126 := by exact_mod_cast hQ.le
  have hqq : (Q : ℚ) * Q ≤ 2 ^ 126 * Q := mul_le_mul_of_nonneg_right hq hq0
  push_cast
  ring_nf
  ring_nf at hqq
  linarith

/-- **The frame's bound.** -/
theorem frame_le (adversary : Security.Membership.Adversary) (Q : ℕ) (hb : Budget adversary Q)
    (hQ : Q < 2 ^ 126) :
    Rpm.Pr (Rpm.run (experimentT adversary)) FrameMismatch ≤
      ((Q : Rat) + 2 ^ 33) / 2 ^ 128 + ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 256 := by
  refine (Pr_capped adversary _ fun o h ↦ h.1).trans ?_
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_experimentC adversary) fun p hp hm ↦ ?_).trans
    ((PcsUse.statementCollision_le _ (experimentC_cost hb)).trans (frame_arith Q hQ))
  obtain ⟨Lv, hL, hr⟩ := hp
  rw [hL]
  exact colliding_of_mismatch hr hm

end Membership.Soundness

/-- info: 'Membership.Soundness.colliding_of_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.colliding_of_mismatch

/-- info: 'Membership.Soundness.frame_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.frame_le

end
