-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): `SimCoinsFree` and `SimCoinsPoint` at `W` and `T` from the
-- bridge (`SimBridge`), the coins after `λ` (`PostLam`) and the grinding of `λ` (`PreLam`).
import ZK5End.PostLamNum
import ZK5End.SimCoinsRest
import ZK5End.SimBridge

/-!
# `SimCoinsFree` and `SimCoinsPoint` at `W` and `T`, closed

`simCoinsFree_of` and `simCoinsPoint_of` (`SimCoins.lean`) at `nqW = q0 26`, `nqT = q0 28`, with the bridge exact
(`simBridge_W`, `simBridge_T`), `postLam_W`, `postLam_T` and `preLam_W`, `preLam_T`:

* **`simCoinsFree_W`**, **`simCoinsFree_T`**: `SimCoinsFree L nq good (εCW)`, `εCT`, with
  `εC Q Qpre = 0 + εpre Q Qpre + εpostL L εGW Q Qpre` (`εpre`: `PreLam`'s, `εz + εrootPre + εrest`).
* **`simCoinsPoint_W`**, **`simCoinsPoint_T`**: `SimCoinsPoint L nq good Pof (εPW)`, `εPT`,
  `εP Q Qpre = 0 + εpostL L εGW Q Qpre`.
* **`εPW_le`**, **`εPT_le`**: `εP Q Qpre ≤ 3 · 2^-128 + (Q + Qpre + 2^29) · 2^-181`; **`εCW_le`**, **`εCT_le`**: `εC`
  at most `PreLam`'s bound plus the same.
-/

open LeanVM.Parameters PcsQuotient.EndToEnd
open V5zCore (wLayout tLayout)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-- `SimCoinsFree`'s bound at `W`. -/
def εCW (Q Qpre : ℕ) : ℝ≥0∞ :=
  0 + (εz wLayout.n Qpre + εrootPre wLayout.n Qpre + εrest wLayout.n Q (Qpre + 2 ^ height wLayout.n + wLayout.n)) +
    εpostL wLayout εGW Q Qpre

/-- `SimCoinsFree`'s bound at `T`. -/
def εCT (Q Qpre : ℕ) : ℝ≥0∞ :=
  0 + (εz tLayout.n Qpre + εrootPre tLayout.n Qpre + εrest tLayout.n Q (Qpre + 2 ^ height tLayout.n + tLayout.n)) +
    εpostL tLayout εGW Q Qpre

/-- `SimCoinsPoint`'s bound at `W`. -/
def εPW (Q Qpre : ℕ) : ℝ≥0∞ := 0 + εpostL wLayout εGW Q Qpre

/-- `SimCoinsPoint`'s bound at `T`. -/
def εPT (Q Qpre : ℕ) : ℝ≥0∞ := 0 + εpostL tLayout εGW Q Qpre

/-- **`SimCoinsFree` at `W`.** -/
theorem simCoinsFree_W : SimCoinsFree wLayout nqW goodW εCW :=
  simCoinsFree_of wLayout nqW goodW (simBridge_W nqW) (postLam_W nqW le_rfl) (preLam_W nqW goodW)

/-- **`SimCoinsFree` at `T`.** -/
theorem simCoinsFree_T : SimCoinsFree tLayout nqT goodT εCT :=
  simCoinsFree_of tLayout nqT goodT (simBridge_T nqT) (postLam_T nqT le_rfl) (preLam_T nqT goodT)

/-- **`SimCoinsPoint` at `W`.** -/
theorem simCoinsPoint_W : SimCoinsPoint wLayout nqW goodW PofW εPW :=
  simCoinsPoint_of wLayout nqW goodW PofW (simBridge_W nqW) (postLam_W nqW le_rfl)

/-- **`SimCoinsPoint` at `T`.** -/
theorem simCoinsPoint_T : SimCoinsPoint tLayout nqT goodT PofT εPT :=
  simCoinsPoint_of tLayout nqT goodT PofT (simBridge_T nqT) (postLam_T nqT le_rfl)

/-- **`SimCoinsPoint`'s bound at `W`, closed.** -/
theorem εPW_le (Q Qpre : ℕ) :
    εPW Q Qpre ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((Q : ℝ≥0∞) + Qpre + 2 ^ 29) * ((2 : ℝ≥0∞) ^ 181)⁻¹ := by
  rw [εPW, zero_add]; exact εpostL_W_le Q Qpre

/-- **`SimCoinsPoint`'s bound at `T`, closed.** -/
theorem εPT_le (Q Qpre : ℕ) :
    εPT Q Qpre ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((Q : ℝ≥0∞) + Qpre + 2 ^ 29) * ((2 : ℝ≥0∞) ^ 181)⁻¹ := by
  rw [εPT, zero_add]; exact εpostL_T_le Q Qpre

/-- **`SimCoinsFree`'s bound at `W`**: `PreLam`'s plus `3 · 2^-128 + (Q + Qpre + 2^29) · 2^-181`. -/
theorem εCW_le (Q Qpre : ℕ) :
    εCW Q Qpre ≤ (εz wLayout.n Qpre + εrootPre wLayout.n Qpre +
        εrest wLayout.n Q (Qpre + 2 ^ height wLayout.n + wLayout.n)) +
      (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((Q : ℝ≥0∞) + Qpre + 2 ^ 29) * ((2 : ℝ≥0∞) ^ 181)⁻¹) := by
  rw [εCW, zero_add]; exact add_le_add le_rfl (εpostL_W_le Q Qpre)

/-- **`SimCoinsFree`'s bound at `T`**: `PreLam`'s plus `3 · 2^-128 + (Q + Qpre + 2^29) · 2^-181`. -/
theorem εCT_le (Q Qpre : ℕ) :
    εCT Q Qpre ≤ (εz tLayout.n Qpre + εrootPre tLayout.n Qpre +
        εrest tLayout.n Q (Qpre + 2 ^ height tLayout.n + tLayout.n)) +
      (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((Q : ℝ≥0∞) + Qpre + 2 ^ 29) * ((2 : ℝ≥0∞) ^ 181)⁻¹) := by
  rw [εCT, zero_add]; exact add_le_add le_rfl (εpostL_T_le Q Qpre)

end

end V5z.StepWT

/-- info: 'V5z.StepWT.simCoinsFree_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simCoinsFree_W

/-- info: 'V5z.StepWT.simCoinsFree_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simCoinsFree_T

/-- info: 'V5z.StepWT.simCoinsPoint_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simCoinsPoint_W

/-- info: 'V5z.StepWT.simCoinsPoint_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.simCoinsPoint_T
