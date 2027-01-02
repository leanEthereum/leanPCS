-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The pattern is membership's
-- (`Membership/Soundness/PcsBound.lean`).
module

public import Pi1.Sound.Game
public import PcsUse.Cost

/-!
# π1's PCS layer

Two events, each bounded on the capped game (`experimentO … preC`):

* **`OpeningsBroken`**: π1 is accepted and one of the first three openings' claims does not hold of the words
  leanPCS's extractor reads under its commitment from the game's log. `PcsUse.openings_extracted_lt` at `k = 3`:
  `Pr_openingsBroken_le`, at most `3 · extractionBound (2^40 + Q + Qv + 3 · verifierCallBound)` for a verifier of at
  most `Qv` calls on public inputs of 32 bytes (`VerifierCost Qv`).
* **`SetupNotExtracted`**: the extractor does not read the setup's committed words under its commitment.
  `PcsUse.honest_extracted_of` on the setup's honest commitment, at its commitment's and honest opening's calls (at
  most `2^21` and `2^31` at the reference shapes): `Pr_setupNotExtracted_le`.
-/

@[expose] public section

open Security

namespace Pi1.Sound

open Spec Security.Pi1
open Spec.LeanPcs (ValidSize)
open Security.Frame (recorded)
open PcsUse (Always)

/-- **The verifier's calls**: at the reference shapes and the deployed program IV, on public inputs of 32 bytes, at
most `Qv`. -/
def VerifierCost (Qv : ℕ) : Prop :=
  ∀ shape ∈ shapes, ∀ (setup : Spec.LeanPcs.Commitment) (publicInput stream : Bytes), publicInput.length = 32 →
    (Spec.Pi1.verifyWith Rpm.queryPermutation shape setup Spec.Pi1.Data.programIv publicInput stream).QueryCostAtMost
      Rpm.permutationCallCost Qv

variable (deployment : Deployment)

/-! ## The events -/

/-- **An accepted attempt with one of its first three openings' claims not extracted.** -/
def OpeningsBroken (z : GOutcome) : Prop :=
  verdict z.value z.checked z.verdicts = true ∧
    ∃ i < 3, ∃ op, z.value.2.openings[i]? = some op ∧ ¬ PcsUse.ClaimExtracted LeanPcs.pcsExtractor z.log op.1

/-- **The setup's words not extracted** under its commitment. -/
def SetupNotExtracted (z : GOutcome) : Prop :=
  ∃ setup, z.value.1 = some setup ∧ LeanPcs.pcsExtractor (Spec.Pi1.setupShape deployment.shape) setup z.log ≠
    some (Spec.Pi1.setupWords deployment.program deployment.shape)

/-! ## The openings -/

theorem setupC_cost : (setupC deployment).QueryCostAtMost Rpm.permutationCallCost (2 ^ 40) :=
  cost_map _ (PcsUse.commit_cost _ _)

theorem adv_cost {adversary : Adversary} {Q : ℕ}
    (h : ∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) :
    ∀ c, (adv adversary c).QueryCostAtMost Rpm.permutationCallCost Q
  | some setup => h setup
  | none => trivial

/-- The game makes at most `2^40 + Q` permutation calls. -/
theorem game_cost {adversary : Adversary} {Q : ℕ}
    (h : ∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) :
    (game deployment adversary).QueryCostAtMost Rpm.permutationCallCost (2 ^ 40 + Q) :=
  cost_bind (setupC_cost deployment) fun c ↦ cost_map _ (adv_cost h c)

/-- `preC` makes at most `Qv` calls, the verifier's bound. -/
theorem preC_cost {Qv : ℕ} (hv : VerifierCost Qv) (hd : deployment.shape ∈ shapes)
    (a : Option Spec.LeanPcs.Commitment × Attempt) : (preC deployment a).QueryCostAtMost Rpm.permutationCallCost Qv :=
      by
  unfold preC preU
  split_ifs with h
  · rcases a with ⟨_ | setup, attempt⟩
    · exact trivial
    · exact hv _ hd _ _ _ h
  · exact trivial

/-- An all-true list's entries are true. -/
theorem getElem?_of_all {xs : List Bool} (h : xs.all id = true) {i : ℕ} (hi : i < xs.length) :
    xs[i]? = some true := by
  rw [List.getElem?_eq_getElem hi]
  have := List.all_eq_true.mp h _ (List.getElem_mem hi)
  simpa using this

/-- With its verdicts fixed to the openings' number, an accepted attempt's broken opening is broken at its index. -/
theorem brokenAt_of_openingsBroken {z : GOutcome} (h : OpeningsBroken (PcsUse.fixVerdicts gate openingsOf z)) :
    ∃ i < 3, PcsUse.BrokenAt openingsOf LeanPcs.pcsExtractor i (PcsUse.fixVerdicts gate openingsOf z) := by
  obtain ⟨hv, i, hi, op, hop, hno⟩ := h
  refine ⟨i, hi, op, ?_, hop, hno⟩
  obtain ⟨⟨c, attempt⟩, log, b, verdicts, rest⟩ := z
  rcases b with _ | claims
  · cases hv
  have hlt : i < attempt.openings.length := (List.getElem?_eq_some_iff.mp hop).1
  simp only [PcsUse.fixVerdicts, gate, Option.isSome_some, ↓reduceIte, openingsOf] at hv ⊢
  simp only [verdict, Bool.and_eq_true] at hv
  exact getElem?_of_all hv.2 (by rw [PcsUse.length_fixLen]; exact hlt)

/-- **The openings' bound.** -/
theorem Pr_openingsBroken_le {Qv : ℕ} (hv : VerifierCost Qv) (hd : deployment.shape ∈ shapes)
    (adversary : Adversary) {Q : ℕ} (h : ∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) :
    Rpm.Pr (Rpm.run (experimentO deployment (preC deployment) adversary)) OpeningsBroken ≤
      3 * Security.LeanPcs.extractionBound (2 ^ 40 + Q + (Qv + 3 * LeanPcs.verifierCallBound)) := by
  have e := PcsUse.openingExperiment_fixVerdicts (game deployment adversary) (preC deployment) gate openingsOf post
  unfold experimentO
  calc _ = Rpm.Pr (Rpm.run (PcsUse.openingExperiment (game deployment adversary) (preC deployment) gate openingsOf
          post)) (fun z ↦ OpeningsBroken (PcsUse.fixVerdicts gate openingsOf z)) := by
        conv_lhs => rw [e]
        rw [PcsUse.Pr_run_map]
    _ ≤ Rpm.Pr (Rpm.run (PcsUse.openingExperiment (game deployment adversary) (preC deployment) gate openingsOf
          post)) (fun z ↦ ∃ i < 3, PcsUse.BrokenAt openingsOf LeanPcs.pcsExtractor i
            (PcsUse.fixVerdicts gate openingsOf z)) :=
        PcsUse.Pr_run_mono _ fun z hz ↦ brokenAt_of_openingsBroken hz
    _ = Rpm.Pr (Rpm.run (PcsUse.openingExperiment (game deployment adversary) (preC deployment) gate openingsOf
          post)) (fun z ↦ ∃ i < 3, PcsUse.BrokenAt openingsOf LeanPcs.pcsExtractor i z) := by
        conv_rhs => rw [e]
        rw [PcsUse.Pr_run_map]
    _ ≤ _ := by
        exact_mod_cast PcsUse.openings_extracted_lt (game deployment adversary) (preC deployment) gate openingsOf post
          LeanPcs.pcsExtractor LeanPcs.extraction_holds 3 (game_cost deployment h) (preC_cost deployment hv hd)

/-! ## The setup -/

/-- The setup and the adversary as a game with an honest commitment. -/
def setupGame (adversary : Adversary) : Rpm.Comp (Unit × Option Spec.LeanPcs.Commitment × Attempt) :=
  PcsUse.honestCommitGame (Spec.Pi1.setupShape deployment.shape) (pure ())
    (fun _ ↦ Spec.Pi1.setupWords deployment.program deployment.shape) (fun _ c ↦ adv adversary c)

theorem game_eq_setupGame (adversary : Adversary) :
    game deployment adversary = (fun t ↦ (t.2.1, t.2.2)) <$> setupGame deployment adversary := by
  unfold game setupGame PcsUse.honestCommitGame setupC
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

/-- **The setup's bound.** -/
theorem Pr_setupNotExtracted_le (adversary : Adversary) {Q : ℕ}
    (h : ∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) (hQ : Q < 2 ^ 250)
    (hs : ValidSize (Spec.Pi1.setupShape deployment.shape))
    (hc : LeanPcs.Zk.Masked.Calls.commitCost (Spec.Pi1.setupShape deployment.shape) ≤ 2 ^ 21)
    (ho : LeanPcs.Zk.Masked.Calls.openCost LeanVM.Prover.grindTries (Spec.Pi1.setupShape deployment.shape) ≤ 2 ^ 31) :
    Rpm.Pr (Rpm.run (experimentO deployment (preC deployment) adversary)) (SetupNotExtracted deployment) ≤
      Security.LeanPcs.completenessBound (0 + Q) + Security.LeanPcs.extractionBound (0 + (2 ^ 21 + (Q + 2 ^ 31))) +
        (Spec.Pi1.setupShape deployment.shape : ℚ) / 2 ^ 192 := by
  unfold experimentO
  rw [PcsUse.openingExperiment_eq]
  refine (PcsUse.Pr_bind_le_prefix _ _ (fun p ↦ ∃ setup, p.1.1 = some setup ∧
    LeanPcs.pcsExtractor (Spec.Pi1.setupShape deployment.shape) setup p.2 ≠
      some (Spec.Pi1.setupWords deployment.program deployment.shape)) (SetupNotExtracted deployment)
    fun p hp ↦ (always_restOpen _ _ _ _ _ _).mono fun z hz hb ↦ ?_).trans ?_
  · obtain ⟨s, h1, h2⟩ := hb
    rw [hz.1] at h1
    rw [hz.2] at h2
    exact hp ⟨s, h1, h2⟩
  rw [game_eq_setupGame, PcsUse.recorded_map, PcsUse.Pr_run_map]
  exact PcsUse.honest_extracted_of (Spec.Pi1.setupShape deployment.shape) (pure ())
    (fun _ ↦ Spec.Pi1.setupWords deployment.program deployment.shape) (fun _ c ↦ adv adversary c) hs
    (Qpre := 0) trivial (fun _ c ↦ adv_cost h c)
    (fun _ ↦ PcsUse.queryCostAtMost_mono _ (PcsUse.commit_cost' _ _) hc)
    (fun c z ↦ PcsUse.queryCostAtMost_mono _ (PcsUse.prove_cost' hs c z) ho) (by omega)

end Pi1.Sound

end
