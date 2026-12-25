module

public import Recursion.Complete.Needs.ChainNeeds
public import Recursion.Complete.Pi1Honest
import Recursion.Complete.Needs.Open
import Recursion.Complete.Needs.Never
public import Recursion.Complete.Defs
public import Pi2.Complete.Witness.Facts
import Pi2.Complete.Algebra

/-!
# The recursion's completeness, from the evaluated checks

`deployed_of`: a fold's deployments' circuit facts (`Deployed`) from soundness's `Pi2.Sound.setupCheck` at every π1
setup commitment (`Pi2.Complete.setupCheck_all`; its layout's check gives the fold, the three hash reads and the rows;
its block check the block fold's condition). **`completeness`**: the recursion's completeness of either fold
(`Security.Recursion.Completeness`, at its bound: `proposedBound_eq`) given the witness check's uniformity in π1's
setup commitment (`Pi2.Complete.WitnessUniform`, assumed), the check evaluated at the deployed setup commitments
(`lake exe pi2-witness-check`); π1's honest prover's facts (`pi1Honest`), the fold's algebra (`algebraClaims`), the
honest witness's polynomial nonzero (`witnessNonzero`) and the honest run's three bounds (`openNeeds`, `chainNeeds`,
`neverNeeds`) are proved.
-/

@[expose] public section

namespace Recursion.Complete

open Security.Recursion Spec Spec.Pi2

/-- **The deployments' circuit facts** of a fold from `setupCheck` at every π1 setup commitment. -/
theorem deployed_of {F : Fold} (h : ∀ d ∈ deployments F, ∀ s, Pi2.Sound.setupCheck d s = true) : Deployed F := by
  have hl : ∀ d ∈ deployments F, ∀ s : LeanPcs.Commitment,
      (VerifierSpec.of (circuitAt d s)).fold = F ∧ (circuitAt d s).reads = List.replicate 3 .hash ∧
        (VerifierSpec.of (circuitAt d s)).logRow = Pi2.Sound.foldLogRow F ∧
        Pi2.Sound.blockCheck F (circuitAt d s) = true := by
    intro d hd s
    have hfold : d.fold = F := by
      rcases List.mem_cons.mp hd with rfl | hd
      · rfl
      · rcases List.mem_singleton.mp hd with rfl; rfl
    have h1 := h d hd s
    unfold Pi2.Sound.setupCheck at h1
    obtain ⟨⟨-, hlay⟩, hbc⟩ := (Bool.and_eq_true _ _).mp h1 |>.imp_left (Bool.and_eq_true _ _).mp
    simp only [Pi2.Sound.layoutCheck, Bool.and_eq_true, beq_iff_eq] at hlay
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hw⟩, hf⟩, hr⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hlay
    rw [hfold] at hw hf hbc
    simp only [Security.Recursion.circuitAt, Spec.Recursion.circuitAt, Spec.Recursion.layoutAt]
    rw [hfold] at hr ⊢
    exact ⟨hf, hr, hw, hbc⟩
  exact ⟨fun d hd st ↦ Pi2.Sound.facts_of (h d hd st.pi1), fun d hd s ↦ (hl d hd s).1,
    fun d hd s ↦ (hl d hd s).2.1, fun d hd s ↦ (hl d hd s).2.2.1, fun d hd s ↦ (hl d hd s).2.2.2⟩

/-- **The deployments' circuit facts** of a fold from the witness check at every π1 setup commitment. -/
theorem deployed_of_witness {F : Fold} (hu : Pi2.Complete.WitnessUniform F)
    (he : ∀ p ∈ Pi2.Sound.deployedSetups F, Pi2.Complete.witnessCheck p.1 p.2 = true) : Deployed F :=
  deployed_of (Pi2.Complete.setupCheck_all hu he)

/-- **The fold's algebra, claims half**, proved (`Pi2.Complete.algebraFacts_values`, `algebraFactsBlock`). -/
theorem algebraClaims : (F : Fold) → AlgebraClaims F
  | .values => algebraClaims_values Pi2.Complete.algebraFacts_values
  | .block => algebraClaims_block Pi2.Complete.algebraFactsBlock

/-- **The plan's honest witness is not zero** at a fold's deployments, from the witness check
(`Pi2.Complete.witnessFacts_wPoly`). -/
theorem witnessNonzero {F : Fold} (hu : Pi2.Complete.WitnessUniform F)
    (he : ∀ p ∈ Pi2.Sound.deployedSetups F, Pi2.Complete.witnessCheck p.1 p.2 = true) : WitnessNonzero F :=
  fun d hd s P S _ _ _ ↦ Pi2.Complete.witnessFacts_wPoly hu he d hd s P S

/-- **The recursion's completeness**, of either fold: given the witness check's uniformity in π1's setup commitment
and its values at the deployed setup commitments (evaluated), an adversary of at most `Q` calls makes the honest frame
of a choice in scope rejected with probability at most `completenessBound fold Q` plus that of π1's honest run at
Keccak-f[1600] failing on its own. -/
theorem completeness (fold : Fold) (hu : Pi2.Complete.WitnessUniform fold)
    (he : ∀ p ∈ Pi2.Sound.deployedSetups fold, Pi2.Complete.witnessCheck p.1 p.2 = true) :
    Security.Recursion.Completeness fold := by
  rw [completeness_iff, ← proposedBound_eq]
  have hd := deployed_of_witness hu he
  have hnz := witnessNonzero hu he
  exact completeness_with (Pi2.Complete.witnessFacts hu he) (algebraClaims fold) hnz pi1Honest hd
    (openNeeds pi1Honest hd) (chainNeeds pi1Honest hd hnz) (neverNeeds hd)

end Recursion.Complete

end
