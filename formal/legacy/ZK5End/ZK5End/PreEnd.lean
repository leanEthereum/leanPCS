-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: v5z is zero knowledge over plain WHIR with a pre-proof phase (`ZK5End.PreDefs`), the chain
-- `zeroKnowledge_pre_of_steps` at the three proved steps.
import ZK5End.PreStepW
import ZK5End.PreReveal
import ZK5End.PreFlagEnd
import ZK5End.PreBound

/-!
# Zero knowledge with a pre-proof phase

**`V5z.zeroKnowledge_pre`**: given `WiringCheck5`, `ZeroKnowledgeWith5Pre (realPcs …) simS₀ simulator5 progOracle
ζPre`, the distinguisher making `Qpre` calls before the proof (its statement and witness chosen after them) and `Q`
after,

  `ζPre Qpre Q = [εOneT (4 Q + QrTWT + Qpre) + δTP Qpre Q] + [epsW εOneW κT (4 Q + QrWTT + Qpre) + δWP Qpre Q]
    + εRevealPre Qpre`

(`StepTPre`: `stepTPre_tight`, `flagTPre_goodT`; `StepWPre`: `stepWPre_tight`, `flagW2Pre_goodW`; `StepRevealPre`:
`stepRevealPre`).
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z

noncomputable section

/-- **The error with a pre-proof phase**: `T`'s step, `W`'s step, the revealed scalars'. -/
def ζPre (Qpre Q : ℕ) : ℝ≥0∞ :=
  (V5z.Assemble.εOneT (4 * Q + StepWT.QrTWT + Qpre) + StepWT.δTP Qpre Q) +
    (StepWT.GlueW.epsW V5z.Assemble.εOneW StepWT.GlueW.κT (4 * Q + StepWT.QrWTT + Qpre) + StepWT.δWP Qpre Q) +
    εRevealPre Qpre

/-- **v5z is zero knowledge over plain WHIR with a pre-proof phase**, given `WiringCheck5`. -/
theorem zeroKnowledge_pre [SampleableType (Fin wLayout.maskDim → K)] [SampleableType (Fin tLayout.maskDim → K)]
    [Fintype Digest] (hW : C5.WiringCheck5) :
    ZeroKnowledgeWith5Pre (realPcs queryPermutation nonceFuel) simS₀ simulator5 progOracle ζPre :=
  zeroKnowledge_pre_of_steps (StepWT.stepTPre_tight (StepWT.flagTPre_goodT hW))
    (StepWT.stepWPre_tight (StepWT.flagW2Pre_goodW hW)) stepRevealPre

/-- **`ζPre` in closed form** (`V5z.Assemble.ζPre_expr_le`): for `Q + Qpre ≤ 2^64`, with `N = Q + Qpre`,
`ζPre Qpre Q ≤ (N + 2^30) · 2^-119 + (N + 2^30)² · 2^-195 + 2^-109`: the pre-proof calls count as the post-proof
ones. Given `WiringCheck5`. -/
theorem ζPre_le (hW : C5.WiringCheck5) (Qpre Q : ℕ) (h : Q + Qpre ≤ 2 ^ 64) :
    ζPre Qpre Q ≤ (((Q + Qpre : ℕ) : ℝ≥0∞) + 2 ^ 30) * ((2 : ℝ≥0∞) ^ 119)⁻¹ +
      (((Q + Qpre : ℕ) : ℝ≥0∞) + 2 ^ 30) ^ 2 * ((2 : ℝ≥0∞) ^ 195)⁻¹ + ((2 : ℝ≥0∞) ^ 109)⁻¹ := by
  unfold ζPre StepWT.δTP StepWT.δWP StepWT.εH
  exact V5z.Assemble.ζPre_expr_le hW Qpre Q h

end

end V5z

/-- info: 'V5z.zeroKnowledge_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.zeroKnowledge_pre

/-- info: 'V5z.ζPre_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.ζPre_le

/-- info: 'V5z.zeroKnowledgeWith5_of_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.zeroKnowledgeWith5_of_pre
