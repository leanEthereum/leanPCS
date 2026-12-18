-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW`/`StepT`): the steps with the reductions' calls and the bad openings discharged; the bound
-- `δT ≤ 2^-127` in the style of WP-Q's `deltaV5_le` (`Completeness5/Final.lean`).
import ZK5End.StepWTFlagW

/-!
# `StepT`, `StepW` from the single-table statements alone

With `CostT`/`CostW2` (`StepWTCost`) and `FlagT`/`FlagW2` (`StepWTFlagT`, `StepWTFlagW`) discharged at the deployed
good points (`goodT`, `goodW`), given WP-Q's evaluated check `WiringCheck5`:

* **`stepT_goodT`**: `AdaptiveSimT goodT false qoW ε → StepT (ε (4 Q + QrTW) + δT)`;
* **`stepW_goodW`**: `AdaptiveSimW2 goodW true qoT ε → StepW (ε (4 Q + QrWT) + δT)`;

`QrTW = 114,098,627,654,990`, `QrWT = 114,098,627,654,994` (both `< 2^47`), `δT ≤ 2^-127` (`δT_le`).
-/

open LeanVM LeanVM.Rpm PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-- **`T`'s two operations' calls** (`W`'s environment): its commitment and its opening of a claim of at most `28`
coordinates, the larger. -/
def qoT : ℕ := max (E2ECompleteness.Pcs.Cost.comCost tLayout.n) (V5zCore.PlainZkTable.qpo tLayout.n)

theorem qoT_eq : qoT = 38032875011175 := by
  simp only [qoT, E2ECompleteness.Pcs.Cost.comCost, V5zCore.PlainZkTable.qpo, V5zCore.PlainZkTable.blk,
    E2ECompleteness.Pcs.Cost.whirQ, E2ECompleteness.Pcs.Cost.blockFactor, LeanVM.Protocol.Verifier.costHeight,
    LeanVM.Protocol.Verifier.whirBound, nonceFuel, V5zCore.tLayout_n]
  norm_num

/-- **`W`'s reduction's calls at `qo = qoT`.** -/
def QrWT : ℕ := 2 * qoT + qIdx

theorem QrWT_eq : QrWT = 114098627654994 := by
  rw [QrWT, qoT_eq, qIdx_eq]

theorem QrWT_lt : QrWT < 2 ^ 47 := by
  rw [QrWT_eq]
  norm_num

/-- **`δT ≤ 2^-127`**: `2^64 / 2^192` for `s ∈ K`, the rest below `2^63 / 2^192`. -/
theorem δT_le : δT ≤ (2 : ℝ≥0∞)⁻¹ ^ 127 := by
  set c : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ 192 with hc
  have hdiv : ∀ x : ℝ≥0∞, x / 2 ^ 192 = x * c := fun x ↦ by rw [div_eq_mul_inv, ENNReal.inv_pow]
  have h0 : (1 : ℝ≥0∞) / 2 ^ 256 ≤ c := by
    rw [hc, one_div, ENNReal.inv_pow]
    exact E2ECompleteness.inv_pow_le_inv_pow (by norm_num)
  have h3 : rpmError (2 ^ 48) ≤ c := by
    calc rpmError (2 ^ 48) = 2 ^ (48 * 2) * (2 : ℝ≥0∞)⁻¹ ^ (412 + 48 * 2) := by
          rw [rpmError, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ENNReal.div_eq_inv_mul,
            ← ENNReal.inv_pow, mul_comm]
      _ = (2 : ℝ≥0∞)⁻¹ ^ 412 := E2ECompleteness.two_pow_mul_inv_pow _ 412
      _ ≤ c := E2ECompleteness.inv_pow_le_inv_pow (by norm_num)
  unfold δT
  rw [hdiv, hdiv]
  calc _ ≤ ((2 ^ 24 + 4 : ℕ) : ℝ≥0∞) * c + ((5 * 2 ^ 23 + 12 + 2 ^ 64 : ℕ) : ℝ≥0∞) * c + c + c :=
        add_le_add (add_le_add le_rfl h0) h3
    _ = ((2 ^ 24 + 4 + (5 * 2 ^ 23 + 12 + 2 ^ 64) + 2 : ℕ) : ℝ≥0∞) * c := by push_cast; ring
    _ ≤ (2 ^ 65 : ℝ≥0∞) * c := by
        gcongr
        exact_mod_cast (by norm_num : 2 ^ 24 + 4 + (5 * 2 ^ 23 + 12 + 2 ^ 64) + 2 ≤ 2 ^ 65)
    _ = (2 : ℝ≥0∞)⁻¹ ^ 127 := by rw [hc]; exact E2ECompleteness.two_pow_mul_inv_pow 65 127

/-- **`StepT` from `T`'s single-table statement at `goodT`**, given `WiringCheck5`. -/
theorem stepT_goodT (hW : C5.WiringCheck5) {ε : ℕ → ℝ≥0∞} (hA : AdaptiveSimT goodT false qoW ε) :
    StepT fun Q ↦ ε (4 * Q + QrTW) + δT :=
  stepT_of_adaptiveSim hA (flagT_goodT hW)

/-- **`StepT` from `AdaptOne tLayout goodT`**, given `WiringCheck5`. -/
theorem stepT_of_adaptOne_goodT (hW : C5.WiringCheck5) {ε : ℕ → ℝ≥0∞}
    (hA : ∀ Qpre, AdaptOne tLayout goodT ε Qpre) : StepT fun Q ↦ ε (4 * Q + QrTW) + δT :=
  stepT_of_adaptOne hA (flagT_goodT hW)

/-- **`StepW` from `W`'s single-table statement at `goodW`** (`T`'s operations counted `qoT`), given
`WiringCheck5`. -/
theorem stepW_goodW (hW : C5.WiringCheck5) {ε : ℕ → ℝ≥0∞} (hA : AdaptiveSimW2 goodW true qoT ε) :
    StepW fun Q ↦ ε (4 * Q + QrWT) + δT :=
  stepW_of_adaptiveSim hA (flagW2_goodW hW)

end

end V5z.StepWT
