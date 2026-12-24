module

public import Recursion.End
public import Pi2.Sound.End
public import Pi2.Sound.NeedsSetup
public import Pi2.Sound.Holds
public import Pi2.Sound.Cells
public import Pi2.Sound.ChainEnd

/-!
# The recursion's knowledge soundness

`knowledgeSoundness_of`: π2's algebra at the circuits (`Pi2.Sound.Algebra`) and the games' two remaining bounds
(`Pi2.Sound.Needs`) give `Security.Recursion.KnowledgeSoundnessReduction` at leanPCS's extractor, for every π1
extractor: π2's soundness (`Pi2.Sound.pi2Sound_of`), then the reduction
(`Recursion.Reduce.knowledgeSoundnessReduction_of`). **`knowledgeSoundness`**: the same at π2's witness's cells
(`Pi2.Sound.streamCells`), the algebra from the facts of the compiled circuits at every π1 setup commitment
(`Pi2.Sound.Checks`, `Pi2.Sound.algebra_holds`), given `Checks` and the games' `Needs` (π2's setup's honest words
extracted; the chain's challenges off their bad sets). **`knowledgeSoundness_of_chain`**: the same with `Needs.setup`
proved (`Pi2.Sound.needs_of`), from `Checks` and the chain's bound (`Pi2.Sound.NeedsChain`).
**`knowledgeSoundness_of_checks`**: the same with the chain's bound proved (`Pi2.Sound.needsChain`), from `Checks`
alone, which `Pi2.Sound.checks_of` gives from `Pi2.Sound.setupCheck` at every π1 setup commitment
(`Pi2.Complete.setupCheck_all`).
-/

@[expose] public section

namespace Recursion

open Security.Recursion

/-- **The recursion's knowledge soundness as an explicit reduction**, from π2's algebra and the games' bounds. -/
theorem knowledgeSoundness_of {fold : Spec.Pi2.Fold} {cells : StreamCells} {bad : Pi2.Sound.BadSets}
    (alg : Pi2.Sound.Algebra fold cells bad) (needs : Pi2.Sound.Needs fold bad) (pi1Extractor : Security.Pi1.Extractor) :
    KnowledgeSoundnessReduction fold pi1Extractor LeanPcs.pcsExtractor cells :=
  Reduce.knowledgeSoundnessReduction_of cells LeanPcs.pcsExtractor pi1Extractor fold (Pi2.Sound.pi2Sound_of alg needs)

/-- **The recursion's knowledge soundness as an explicit reduction**, of a fold, at π2's witness's cells: given the
compiled circuits' facts at every π1 setup commitment (`Pi2.Sound.Checks`) and the games' two remaining bounds. -/
theorem knowledgeSoundness {fold : Spec.Pi2.Fold} (h : Pi2.Sound.Checks fold Pi2.Sound.streamCells)
    (needs : Pi2.Sound.Needs fold Pi2.Sound.badSets) (pi1Extractor : Security.Pi1.Extractor) :
    KnowledgeSoundnessReduction fold pi1Extractor LeanPcs.pcsExtractor Pi2.Sound.streamCells :=
  knowledgeSoundness_of (Pi2.Sound.algebra_holds h) needs pi1Extractor

/-- **The recursion's knowledge soundness as an explicit reduction**, of a fold, at π2's witness's cells, `Needs.setup`
proved (`Pi2.Sound.needs_of`): given the compiled circuits' facts (`Pi2.Sound.Checks`) and the chain's bound
(`Pi2.Sound.NeedsChain`). -/
theorem knowledgeSoundness_of_chain {fold : Spec.Pi2.Fold} (h : Pi2.Sound.Checks fold Pi2.Sound.streamCells)
    (chain : Pi2.Sound.NeedsChain fold Pi2.Sound.badSets) (pi1Extractor : Security.Pi1.Extractor) :
    KnowledgeSoundnessReduction fold pi1Extractor LeanPcs.pcsExtractor Pi2.Sound.streamCells :=
  knowledgeSoundness h (Pi2.Sound.needs_of (Pi2.Sound.algebra_holds h) chain) pi1Extractor

/-- **The recursion's knowledge soundness as an explicit reduction**, of a fold, at π2's witness's cells, both games'
bounds proved (`Pi2.Sound.needs_of`, `Pi2.Sound.needsChain`): given the compiled circuits' facts at every π1 setup
commitment (`Pi2.Sound.Checks`). -/
theorem knowledgeSoundness_of_checks {fold : Spec.Pi2.Fold} (h : Pi2.Sound.Checks fold Pi2.Sound.streamCells)
    (pi1Extractor : Security.Pi1.Extractor) :
    KnowledgeSoundnessReduction fold pi1Extractor LeanPcs.pcsExtractor Pi2.Sound.streamCells :=
  knowledgeSoundness_of_chain h (Pi2.Sound.needsChain fun d hd pi1 ↦ by
    have hl := (Pi2.Sound.algebra_holds h).hLogN d hd ⟨pi1, default, []⟩
    rwa [Pi2.Sound.instanceAt_circuit] at hl) pi1Extractor

end Recursion

/-- info: 'Recursion.knowledgeSoundness_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.knowledgeSoundness_of

/-- info: 'Recursion.knowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.knowledgeSoundness

/-- info: 'Recursion.knowledgeSoundness_of_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.knowledgeSoundness_of_chain

/-- info: 'Recursion.knowledgeSoundness_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.knowledgeSoundness_of_checks

end
