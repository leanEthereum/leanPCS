-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from this repository's `formal/EndToEnd/Soundness/PcsDeployed.lean` (`knowledgeSoundness`) to v5z.
import Soundness5.Match
import Soundness5.FinalBound
import PcsBridge5.Accepts

/-!
# v5z's knowledge soundness at the deployed instance

**`Soundness5.knowledgeSoundness5_of_bridge`**: v5z's knowledge soundness (`ksBound5`) from the bridge's facts at
the deployed instance `Kc5Deployed.deployedParams5`: an index `I`, readings `readW`, `readT` of `W` and `T` that
turn satisfied claims into `Kc5.Accepts5` (`hacc`), `readW`'s cells the extractor's (`hcells`, `cellsOfW5`), and
`Y³ ∉ K` (`hY`). The rounds are sound by the deployed wiring's (P5z), proved by structure (`Kc5Deployed.p5z_deployed`);
the rounds' error `≤ 2^-166`. `PcsBridge5` proves the four facts (`index5`, `readW5`, `readT5`,
`accepts_of_claims5`, `cells_readW5`, `y3_not_mem_range`).
-/

set_option linter.unusedSectionVars false

open scoped ENNReal NNReal

namespace Soundness5

open LeanVM.Parameters LeanVM.Protocol WhirBridge.Pcs PcsKS5

-- `SoundPcs5`'s instances (`LeanDa`'s `Fintype K`, imported here, is another).
attribute [local instance 2000] LeanVM.Parameters.instFintypeK

/-- **v5z's knowledge soundness from the bridge's facts**, with no other hypothesis. -/
theorem knowledgeSoundness5_of_bridge (I : Kc5.Index Kc5Deployed.deployedParams5)
    (readW : Column 26 → Kc5.Msg₁ Kc5Deployed.deployedParams5)
    (readT : Column 28 → Kc5.Msg₂ Kc5Deployed.deployedParams5 E)
    (hacc : ∀ (stmt : PcsQuotient.Statement) (α s c0 c23 r : E) (vals : Fin 4 → E) (nU nV : E)
      (cl : PcsQuotient.Claims) (qW : Column 26) (qT : Column 28),
      PcsQuotient5.claimsAt5 22 stmt α s c0 c23 r vals nU nV = some cl →
      colEval qW cl.witness.point = cl.witness.value → colEval wcol5 cl.wiring.point = cl.wiring.value →
      colEval qT cl.copy.point = cl.copy.value →
      Kc5.Accepts5 PcsQuotient5.y3 I (Kc5Deployed.stmtOf stmt) (readW qW).1 (readT qT).1 α s vals nU nV c0 c23 r)
    (hcells : ∀ (q : Column 26) (c : V5zCore.Kc5.Cell Kc5Deployed.R5),
      Kc5.cells Kc5Deployed.deployedParams5 (readW q).1 c =
        (PcsBridge5.cellsOfW5 q.values.toArray).getD (Kc5Deployed.idx c) 0)
    (hY : PcsQuotient5.y3 ∉ Set.range (algebraMap K E)) :
    PcsQuotient5.KnowledgeSoundness5 ksBound5 :=
  knowledgeSoundness5_of_match I hY (claimsMatch5_of I readW readT hacc) (stackRel5_of_cells readW hcells)

/-- **v5z's knowledge soundness for an index of the deployed wiring table**: `I`'s `σ_u, σ_v` the index table's
halves' polynomials (`hIu`, `hIv`), `W`'s reading `PcsBridge5.readW5` with the extractor's cells (`hcells`);
the claims by `PcsBridge5.accepts_of_claims5`, `Y³ ∉ K` by `y3_not_mem_range`. -/
theorem knowledgeSoundness5_of_index (I : Kc5.Index Kc5Deployed.deployedParams5)
    (hIu : I.sigmaU = QuotientSecurity.tablePoly PcsBridge5.suTab) (hIv : I.sigmaV = QuotientSecurity.tablePoly PcsBridge5.svTab)
    (hcells : ∀ (q : Column 26) (c : V5zCore.Kc5.Cell Kc5Deployed.R5),
      Kc5.cells Kc5Deployed.deployedParams5 (PcsBridge5.readW5 q).1 c =
        (PcsBridge5.cellsOfW5 q.values.toArray).getD (Kc5Deployed.idx c) 0) :
    PcsQuotient5.KnowledgeSoundness5 ksBound5 :=
  knowledgeSoundness5_of_bridge I PcsBridge5.readW5 PcsBridge5.readT5
    (fun _ _ _ _ _ _ _ _ _ _ qW qT h hW hσ hT => PcsBridge5.accepts_of_claims5 I hIu hIv h qW qT hW hσ hT)
    hcells PcsBridge5.y3_not_mem_range

end Soundness5

/-- info: 'Soundness5.knowledgeSoundness5_of_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Soundness5.knowledgeSoundness5_of_bridge

/-- info: 'Soundness5.knowledgeSoundness5_of_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Soundness5.knowledgeSoundness5_of_index
