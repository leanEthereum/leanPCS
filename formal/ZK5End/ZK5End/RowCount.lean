-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: `ValuesClose`'s hypothesis `usedR ≤ usedRows` discharged by `Kc5Circuit.usedR_eq_count`.
import ZK5End.ValuesClose
import Kc5Circuit.RowCount

/-!
# v5z's values close, with no hypothesis

`Kc5Circuit.usedR_eq_count` proves in the kernel that the deployed circuit uses `3,878,615` rows, so `PadFits`
holds (`padFits`) and `valuesClose`, `zeroKnowledge_plain_values` lose their hypothesis `usedR ≤ usedRows`:
`valuesClose_closed`, `zeroKnowledge_plain_closed`.
-/

namespace V5z.Values

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsQuotient PcsQuotient.Domain PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open scoped ENNReal

noncomputable section

/-- **The deployed circuit's used rows fit**: `usedR = 3,878,615 = usedRows`. -/
theorem usedR_le_usedRows : Kc5Circuit.usedR ≤ V5zCore.usedRows := by
  rw [Kc5Circuit.usedR_eq_count]
  unfold V5zCore.usedRows
  exact le_refl _

/-- `PadFits`, proved. -/
theorem padFits : PadFits := padFits_iff.2 usedR_le_usedRows

/-- **`ValuesClose εRevealBad`**, with no hypothesis. -/
theorem valuesClose_closed : ValuesClose εRevealBad := valuesClose usedR_le_usedRows

/-- **v5z is zero knowledge over plain WHIR** (`zeroKnowledge_plain_values` without `usedR ≤ 3,878,615`). -/
theorem zeroKnowledge_plain_closed {QpW QpT : ℕ} {εph : ℝ≥0∞} {GW GT : List E → Prop}
    (hWs : StepW fun Q ↦ εMerkle QpW Q + εBad + εSinK) (hTs : StepT fun Q ↦ εMerkle QpT Q + εBad + εSinK)
    (hW : MaskWUniform GW) (hT : MaskTUniform GT) (hp : PhaseGood5 εph (Good5 GW GT)) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ (εMerkle QpW Q + εBad + εSinK) + (εMerkle QpT Q + εBad + εSinK) + (εRevealBad + εph)) :=
  zeroKnowledge_plain_values usedR_le_usedRows hWs hTs hW hT hp

end

end V5z.Values

/-- info: 'V5z.Values.valuesClose_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Values.valuesClose_closed

/-- info: 'V5z.Values.zeroKnowledge_plain_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Values.zeroKnowledge_plain_closed
