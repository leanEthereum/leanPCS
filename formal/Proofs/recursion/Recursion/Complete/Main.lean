module

public import Recursion.Complete.Needs.End
public import Recursion.Complete.Needs.ChainBlockProb

/-!
# The recursion's completeness, from the evaluated checks

`deployed_of`: a fold's deployments' circuit facts (`Deployed`) from the soundness side's evaluated `setupCheck` at
every π1 setup commitment (its layout's check gives the fold, the three hash reads and the rows; its block check the
block fold's condition). **`completeness`**: the recursion's completeness at D8t (`Security.Recursion.Completeness
.values`, at its bound: `proposedBound_eq`) given the witness check's uniformity in π1's setup commitment (`Pi2.Complete.WitnessUniform`, assumed
as soundness assumes `SetupUniform`), the check evaluated at the deployed setup commitments (`lake exe
pi2-witness-check`) and π1's honest prover's facts (`Pi1Honest`). **`completeness_block`**: the same at S32's block
fold, from the same hypotheses: the block fold's algebra (`Pi2.Complete.algebraFactsBlock`), the honest witness's
polynomial nonzero (`witnessNonzero_block`) and the chain's bound there (`chainNeeds_block`) are proved.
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

/-- `witnessCheck` at every π1 setup commitment of a fold, from its uniformity and its values at the deployed ones. -/
theorem witnessCheck_all {F : Fold} (hu : Pi2.Complete.WitnessUniform F)
    (he : ∀ p ∈ Pi2.Sound.deployedSetups F, Pi2.Complete.witnessCheck p.1 p.2 = true) :
    ∀ d ∈ deployments F, ∀ s, Pi2.Complete.witnessCheck d s = true := by
  intro d hd s
  rcases List.mem_cons.mp hd with rfl | hd
  · exact (hu _ List.mem_cons_self s).trans (he _ List.mem_cons_self)
  · rcases List.mem_singleton.mp hd with rfl
    have hm : (Spec.Recursion.bench8 F, Spec.Pi1.Data.setupBench8) ∈ Pi2.Sound.deployedSetups F := by
      simp [Pi2.Sound.deployedSetups]
    exact (hu _ hm s).trans (he _ hm)

/-- **The deployments' circuit facts** of a fold from the witness check at every π1 setup commitment. -/
theorem deployed_of_witness {F : Fold} (hu : Pi2.Complete.WitnessUniform F)
    (he : ∀ p ∈ Pi2.Sound.deployedSetups F, Pi2.Complete.witnessCheck p.1 p.2 = true) : Deployed F :=
  deployed_of fun d hd s ↦ ((Bool.and_eq_true _ _).mp (witnessCheck_all hu he d hd s)).1

/-- **The recursion's completeness at D8t**: given the witness check's uniformity in π1's setup commitment, its values
at the deployed setup commitments (evaluated) and π1's honest prover's facts, an adversary of at most `Q` calls makes
the honest frame of a choice in scope rejected with probability at most `completenessBound .values Q` plus that of π1's
honest run at Keccak-f[1600] failing on its own. -/
theorem completeness (hu : Pi2.Complete.WitnessUniform .values)
    (he : ∀ p ∈ Pi2.Sound.deployedSetups .values, Pi2.Complete.witnessCheck p.1 p.2 = true) (hp : Pi1Honest) :
    Security.Recursion.Completeness .values := by
  rw [completeness_iff, ← proposedBound_eq]
  exact completeness_holds (Pi2.Complete.witnessFacts hu he) Pi2.Complete.algebraFacts_values hp
    (deployed_of_witness hu he)

/-- **The plan's honest witness is not zero** at the block fold's deployments (its constant ones), from the witness
check (`Pi2.Complete.witnessFacts_wPoly`). -/
theorem witnessNonzero_block (hu : Pi2.Complete.WitnessUniform .block)
    (he : ∀ p ∈ Pi2.Sound.deployedSetups .block, Pi2.Complete.witnessCheck p.1 p.2 = true) :
    WitnessNonzero .block :=
  fun _ d hd s P S _ _ _ ↦ Pi2.Complete.witnessFacts_wPoly hu he d hd s P S

/-- **The recursion's completeness at S32 (the block fold)**: given the witness check's uniformity in π1's setup
commitment, its values at the deployed setup commitments (evaluated) and π1's honest prover's facts, an adversary of
at most `Q` calls makes the honest frame of a choice in scope rejected with probability at most
`completenessBound .block Q` plus that of π1's honest run at Keccak-f[1600] failing on its own. The block fold's algebra
(`Pi2.Complete.algebraFactsBlock`), the honest witness's polynomial nonzero (`witnessNonzero_block`), the chain's
degenerate challenges (`chainNeeds_block`), the openings' refusals (`openNeedsF`), the stops that never happen
(`neverNeedsF`) and the deterministic acceptance (`honest_accepts`) are proved. -/
theorem completeness_block (hu : Pi2.Complete.WitnessUniform .block)
    (he : ∀ p ∈ Pi2.Sound.deployedSetups .block, Pi2.Complete.witnessCheck p.1 p.2 = true) (hp : Pi1Honest) :
    Security.Recursion.Completeness .block := by
  rw [completeness_iff, ← proposedBound_eq]
  exact completeness_withF (Pi2.Complete.witnessFacts hu he) (algebraClaims_block Pi2.Complete.algebraFactsBlock)
    (witnessNonzero_block hu he) hp (deployed_of_witness hu he)
    (openNeedsF hp (deployed_of_witness hu he))
    (chainNeeds_block hp (deployed_of_witness hu he) (witnessNonzero_block hu he))
    (neverNeedsF (deployed_of_witness hu he))

end Recursion.Complete

end

/-- info: 'Recursion.Complete.deployed_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Complete.deployed_of

/-- info: 'Recursion.Complete.completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Complete.completeness

/-- info: 'Recursion.Complete.completeness_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Complete.completeness_block
