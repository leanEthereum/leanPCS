-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from `Proofs/pcs/PcsUse/Complete.lean`
-- (`honest_extracted`), the commitment's and the opening's calls counted at the shape (`commit_cost'`, `prove_cost'`).
module

public import PcsUse.Complete
public import PcsUse.Cost

/-!
# An honest commitment extracts to its words, its calls counted at its shape

`PcsUse.honest_extracted` charges the reduction's honest commitment and opening as `2^40` and `2^60` calls, bounds
for every shape. **`honest_extracted_at`** charges them as leanPCS's own counts at the shape
(`LeanPcs.Zk.Masked.Calls.commitCost`, `openCost`), which at the index's `2^24` words are `5 · 2^19 + 24` and about
`2^30.6`.
-/

@[expose] public section

open Security

namespace Membership.Soundness

open PcsUse
open Security.Frame (recorded)
open LeanPcs.Zk.Masked.Calls (commitCost openCost)

variable {β α : Type} (shape : Spec.LeanPcs.Shape) (pre : Rpm.Comp β)
  (words : β → Vector LeanVM.Parameters.K (2 ^ shape.n)) (cont : β → Option Spec.LeanPcs.Commitment → Rpm.Comp α)

/-- **The extraction adversary's calls**: `pre`'s, the commitment's, `cont`'s and the opening's, at the shape. -/
theorem honestAdversary_callsAtMost_at (hv : shape.Valid) {Qpre Qcont : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hcont : ∀ b c, (cont b c).QueryCostAtMost Rpm.permutationCallCost Qcont) :
    (honestAdversary shape pre words cont).CallsAtMost
      (Qpre + (commitCost shape + (Qcont + openCost LeanVM.Prover.grindTries shape))) := by
  rw [Security.LeanPcs.ExtractionAdversary.CallsAtMost, LeanPcs.queryCostWithin_iff, honestAdversary,
    bind_map_left]
  simp only [committedGame, bind_assoc, pure_bind]
  refine LeanPcs.Complete.free_bind _ hpre fun b ↦ ?_
  refine LeanPcs.Complete.free_bind _ (commit_cost' shape _) fun cm ↦ ?_
  refine LeanPcs.Complete.free_bind _ (hcont _ _) fun a ↦ ?_
  rw [LeanPcs.queryCostAtMost_map]
  rcases cm with _ | c
  · exact trivial
  · refine LeanPcs.Complete.liftCoins_bind _ (fun _ ↦ rfl) _ _ _ fun z ↦ ?_
    rw [show openCost LeanVM.Prover.grindTries shape = openCost LeanVM.Prover.grindTries shape + 0 from rfl]
    exact LeanPcs.Complete.free_bind _ (prove_cost' hv _ _) fun _ ↦ trivial

/-- **An honest commitment extracts to its words** (`PcsUse.honest_extracted`), the reduction's commitment and opening
charged at the shape: probability at most `completenessBound (Qpre + Qcont) +
extractionBound (Qpre + commitCost + Qcont + openCost) + n / 2^192`. -/
theorem honest_extracted_at (hv : shape.Valid) {Qpre Qcont : ℕ}
    (hpre : pre.QueryCostAtMost Rpm.permutationCallCost Qpre)
    (hcont : ∀ b c, (cont b c).QueryCostAtMost Rpm.permutationCallCost Qcont)
    (hQ : Qpre + Qcont < 2 ^ 250) :
    Rpm.Pr (Rpm.run (recorded (honestCommitGame shape pre words cont))) (NotExtracted shape words) ≤
      Security.LeanPcs.completenessBound (Qpre + Qcont) +
        Security.LeanPcs.extractionBound
            (Qpre + (commitCost shape + (Qcont + openCost LeanVM.Prover.grindTries shape))) +
          (shape.n : ℚ) / 2 ^ 192 := by
  have hmid : ∀ b c, (midOf shape cont b c).QueryCostAtMost Rpm.permutationCallCost Qcont :=
    fun b c ↦ by
      rw [show Qcont = Qcont + 0 from rfl]
      refine LeanPcs.Complete.free_bind _ (hcont _ _) fun a ↦ ?_
      rw [map_eq_bind_pure_comp]
      exact LeanPcs.Complete.liftCoins_bind _ (fun _ ↦ rfl) _ _ _ fun _ ↦ trivial
  calc _ ≤ _ := Pr_notExtracted_le shape pre words cont
    _ ≤ Rpm.Pr (Rpm.run (checkGame shape pre words cont)) (fun z ↦
          (CheckRejected shape z ∨ CheckBroken shape words z) ∨ CheckCollides shape words z) :=
        Pr_run_mono _ fun z h ↦ (checkNotExtracted_imp shape words z h).elim
          (fun h ↦ Or.inl (Or.inl h)) fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr
    _ ≤ _ := (Pr_run_or_le _ _ _).trans (add_le_add (Pr_run_or_le _ _ _) le_rfl)
    _ ≤ _ := by
      refine add_le_add (add_le_add ?_ ?_) (Pr_checkCollides_le shape pre words cont)
      · exact (Pr_checkRejected_le shape pre words cont).trans
          (honestOpening_accepted shape pre words (midOf shape cont) _ _ hv hpre hmid
            (Qpost := 0) (fun _ _ _ ↦ trivial) (by omega))
      · exact (Pr_checkBroken_le shape pre words cont).trans
          (LeanPcs.extraction_holds _ _ _ (honestAdversary_callsAtMost_at shape pre words cont hv hpre hcont))

end Membership.Soundness

end
