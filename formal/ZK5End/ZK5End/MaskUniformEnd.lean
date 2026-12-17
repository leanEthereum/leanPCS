-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P): `StepReveal` with every part discharged, at `GW`, `GT`.
import ZK5End.MaskUniform
import ZK5End.PhaseGoodBound
import ZK5End.ValuesClose

/-!
# The end theorem at `GW`, `GT`

`phaseGood5` takes the good sets' bad mass at uniform points of `circuit5.cellVars + 2` and `+ 4` coordinates:
`prEvent_not_GW5`, `prEvent_not_GT5` (`3 · 2^-128` each). With `maskWUniform`, `maskTUniform`:

* **`zeroKnowledge_plain_masks_phase`**: `zeroKnowledge_plain_phase` at `GW`, `GT`; left: `StepW`, `StepT`,
  `ValuesClose εRevealBad`;
* **`zeroKnowledge_plain_reveal`**: the same with `ValuesClose` from `valuesClose`; left: `StepW`, `StepT` and
  `usedR ≤ usedRows` (true by evaluation).
-/

namespace V5z.MaskUniform

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol PcsQuotient PcsQuotient5 V5zCore
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd (iidE)
open scoped ENNReal

noncomputable section

/-- `GW`'s bad mass at `phaseGood5`'s points. -/
theorem prEvent_not_GW5 : Pr{let z ← iidE (circuit5.cellVars + 2)}[¬ GW z] ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  rw [cellVars_circuit5]
  exact prEvent_not_GW

/-- `GT`'s bad mass at `phaseGood5`'s points. -/
theorem prEvent_not_GT5 : Pr{let z ← iidE (circuit5.cellVars + 4)}[¬ GT z] ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  rw [cellVars_circuit5]
  exact prEvent_not_GT

/-- **`PhaseGood5` at `GW`, `GT`.** -/
theorem phaseGood5_masks :
    PhaseGood5 (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 128)⁻¹ + εfsSim)
      (Good5 GW GT) :=
  phaseGood5 prEvent_not_GW5 prEvent_not_GT5

/-- **v5z is zero knowledge over plain WHIR, `StepReveal`'s masks and phase discharged** at `GW`, `GT`: left
`StepW`, `StepT`, `ValuesClose εRevealBad`; the phase's term `7 · 2^-128 + εfsSim`. -/
theorem zeroKnowledge_plain_masks_phase {QpW QpT : ℕ}
    (hWs : StepW fun Q ↦ εMerkle QpW Q + εBad + εSinK) (hTs : StepT fun Q ↦ εMerkle QpT Q + εBad + εSinK)
    (hV : ValuesClose εRevealBad) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ (εMerkle QpW Q + εBad + εSinK) + (εMerkle QpT Q + εBad + εSinK) +
        (εRevealBad + (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 128)⁻¹ +
          εfsSim))) :=
  zeroKnowledge_plain_phase hWs hTs maskWUniform maskTUniform hV prEvent_not_GW5 prEvent_not_GT5

/-- **v5z is zero knowledge over plain WHIR, `StepReveal` discharged**: left `StepW`, `StepT` and
`usedR ≤ usedRows` (`ValuesClose`'s hypothesis, true by evaluation). -/
theorem zeroKnowledge_plain_reveal {QpW QpT : ℕ} (hU : Kc5Circuit.usedR ≤ V5zCore.usedRows)
    (hWs : StepW fun Q ↦ εMerkle QpW Q + εBad + εSinK) (hTs : StepT fun Q ↦ εMerkle QpT Q + εBad + εSinK) :
    ZeroKnowledgeWith5 (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle
      (fun Q ↦ (εMerkle QpW Q + εBad + εSinK) + (εMerkle QpT Q + εBad + εSinK) +
        (εRevealBad + (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((2 : ℝ≥0∞) ^ 128)⁻¹ +
          εfsSim))) :=
  zeroKnowledge_plain_masks_phase hWs hTs (V5z.Values.valuesClose hU)

end

end V5z.MaskUniform
