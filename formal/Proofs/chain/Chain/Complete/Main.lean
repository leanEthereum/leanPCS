module

public import Chain.Complete.Needs.ChainNeeds
public import Chain.Complete.Facts
import Chain.Complete.Needs.Open
import Chain.Complete.Needs.Never
import Chain.Sound.Checks
public import Chain.Complete.Defs
public import Pi2.Complete.Witness.Facts
import Pi2.Complete.Algebra

/-!
# π2's honest frame on M, from the evaluated checks

`algebraClaims`: the claims half of each fold's algebra, proved. `Chain.outerComplete_of` gives `Chain.OuterComplete` of
either fold from M's graph facts, M's honest prover's facts and the witness check.
-/

open LeanPCS

@[expose] public section

namespace Chain.Complete

section

open Security.Recursion Spec Spec.Pi2

/-- **The fold's algebra, claims half**, proved (`Pi2.Complete.algebraFacts_values`, `algebraFactsBlock`). -/
theorem algebraClaims : (F : Fold) → AlgebraClaims F
  | .values => algebraClaims_values Pi2.Complete.algebraFacts_values
  | .block => algebraClaims_block Pi2.Complete.algebraFactsBlock

end

open Security Security.Middle Spec Spec.Pi2

/-- The target's circuit facts from `setupCheck` at every first-setup root. -/
theorem deployed_of {T : Target} (h : ∀ s, T.setupCheck s = true) : Deployed T := by
  have hl : ∀ s, (VerifierSpec.of (T.circuitAt s)).fold = T.fold ∧ (T.circuitAt s).reads = List.replicate 3 .hash ∧
      (VerifierSpec.of (T.circuitAt s)).logRow = Pi2.Sound.foldLogRow T.fold ∧
      Pi2.Sound.blockCheck T.fold (T.circuitAt s) = true := by
    intro s
    obtain ⟨⟨-, hlay⟩, hbc⟩ := (Bool.and_eq_true _ _).mp (h s) |>.imp_left (Bool.and_eq_true _ _).mp
    have hl := Pi2.Sound.layoutCheck_spec hlay
    exact ⟨hl.fold, hl.reads, hl.logWidth, hbc⟩
  exact ⟨fun st ↦ Target.facts_of (h st.fixed), fun s ↦ (hl s).1, fun s ↦ (hl s).2.1, fun s ↦ (hl s).2.2.1,
    fun s ↦ (hl s).2.2.2⟩

end Chain.Complete

namespace Chain

open Security Security.Middle Complete

/-- π2's honest frame on M's honest proof, of either fold. It takes M's graph
facts, M's honest prover's facts, the witness check's uniformity in the first setup's root (assumed) and its value
at `root` (evaluated). -/
theorem outerComplete_of {d : Deployment} {fold : Spec.Pi2.Fold} {graph : Root → Spec.Record.Graph}
    {base : StockProver} (hg : Graphed d fold graph) (hm : MiddleHonest d) {root : Spec.LeanPcs.Commitment}
    (hu : WitnessUniform (targetOf d fold graph) root) (he : witnessCheck (targetOf d fold graph) root = true) :
    OuterComplete d fold base plainOuter := by
  have hd := deployed_of (setupCheck_all hu he)
  have hnz : WitnessNonzero (targetOf d fold graph) := witnessFacts_wPoly hu he
  refine outerComplete_of_needs hg hm (witnessFacts hu he) (Chain.Complete.algebraClaims fold) hnz hd ?_
  rw [← Chain.Complete.proposedBound_eq fold]
  exact needs_of (openNeeds hd) (chainNeeds hd hnz) (neverNeeds hd)
    fun a Q hQ hQs ↦ preFacts_pre0 hm hm.shape hd base a Q hQ hQs

end Chain

end
