-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsUniform` at the deployed sizes).
import PlainZkTable.CoinsAltMain
import PlainZkTable.CoinsAltNum
import PlainZkTable.CoinsAltSplit
import PlainZkTable.CoinsAltTop

/-!
# `CoinsUniform` at `W` (`2^26` words) and `T` (`2^28` words)

**`coinsUniform_W`**, **`coinsUniform_T`**: the honest opening's coins (`coinsOf`, `q0 26 = 224`, `q0 28 = 225`
positions) are uniform up to `ε0 + ε1 + 2^-149`, `ε0`, `ε1` the Merkle trees' top calls' freshness
(`TopFresh0`, `TopFresh1`), given the prover's congruence (`CoinsHeads`); the path's unfolding is `coinsUnfold`.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics PcsQuotient.EndToEnd
open scoped ENNReal

noncomputable section

theorem coinsUniform_mono {L : Layout} {Γ : TGame L} {bad : (Fin L.dv → E) → Γ.DS → Γ.DQ → Prop}
    [SampleableType (Fin L.maskDim → K)] {D : Fin L.dataDim → K} {p : Fin L.dv → E}
    {A : Layout.OpeningDistinguisher} {C : Type} [Fintype C] {coinsOf : Bool × Γ.FState → C} {ε ε' : ℝ≥0∞}
    (h : Γ.CoinsUniform bad D p A coinsOf ε) (hε : ε ≤ ε') : Γ.CoinsUniform bad D p A coinsOf ε' :=
  fun B ↦ (h B).trans (by gcongr)

/-- **`W`'s opening coins are uniform** up to `ε0 + ε1 + 2^-149`. -/
theorem coinsUniform_W [SampleableType (Fin wLayout.maskDim → K)] {ε0 ε1 : ℝ≥0∞}
    (h0 : TopFresh0 wLayout ε0) (h1 : TopFresh1 wLayout ε1) (hH : Coins.CoinsHeads wLayout (WhirView.q0 26))
    (bad : (Fin wLayout.dv → E) → (honestG wLayout).DS → (honestG wLayout).DQ → Prop) (D : Fin wLayout.dataDim → K)
    (p : Fin wLayout.dv → E) (A : Layout.OpeningDistinguisher) :
    (honestG wLayout).CoinsUniform bad D p A (coinsOf wLayout (WhirView.q0 26) p) (ε0 + ε1 + ((2 : ℝ≥0∞) ^ 149)⁻¹) := by
  have hq : WhirView.q0 wLayout.n ≤ 256 := by rw [show wLayout.n = 26 from rfl, q0_26]; decide
  have hq' : WhirView.q0 26 ≤ 256 := by rw [q0_26]; decide
  have hU : Coins.CoinsUnfold wLayout (WhirView.q0 26) :=
    Coins.coinsUnfold wLayout _ (by decide) Coins.ladderShape_26 Coins.coinPrefixSplit
  exact coinsUniform_mono (coinsUniform_alt wLayout (by decide) (by decide) hq (by decide) h0 h1 hH hU bad D p A)
    (fail_add_le 26 (by decide) hq' ε0 ε1)

/-- **`T`'s opening coins are uniform** up to `ε0 + ε1 + 2^-149`. -/
theorem coinsUniform_T [SampleableType (Fin tLayout.maskDim → K)] {ε0 ε1 : ℝ≥0∞}
    (h0 : TopFresh0 tLayout ε0) (h1 : TopFresh1 tLayout ε1) (hH : Coins.CoinsHeads tLayout (WhirView.q0 28))
    (bad : (Fin tLayout.dv → E) → (honestG tLayout).DS → (honestG tLayout).DQ → Prop) (D : Fin tLayout.dataDim → K)
    (p : Fin tLayout.dv → E) (A : Layout.OpeningDistinguisher) :
    (honestG tLayout).CoinsUniform bad D p A (coinsOf tLayout (WhirView.q0 28) p) (ε0 + ε1 + ((2 : ℝ≥0∞) ^ 149)⁻¹) := by
  have hq : WhirView.q0 tLayout.n ≤ 256 := by rw [show tLayout.n = 28 from rfl, q0_28]; decide
  have hq' : WhirView.q0 28 ≤ 256 := by rw [q0_28]; decide
  have hU : Coins.CoinsUnfold tLayout (WhirView.q0 28) :=
    Coins.coinsUnfold tLayout _ (by decide) Coins.ladderShape_28 Coins.coinPrefixSplit
  exact coinsUniform_mono (coinsUniform_alt tLayout (by decide) (by decide) hq (by decide) h0 h1 hH hU bad D p A)
    (fail_add_le 28 (by decide) hq' ε0 ε1)

theorem two_inv_add (a : ℕ) : ((2 : ℝ≥0∞) ^ (a + 1))⁻¹ + ((2 : ℝ≥0∞) ^ (a + 1))⁻¹ = ((2 : ℝ≥0∞) ^ a)⁻¹ := by
  rw [← two_mul, pow_succ, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, mul_comm (2 : ℝ≥0∞),
    mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

theorem eps_W (n : ℕ) (hn : n ≤ 28) (ε1 : ℝ≥0∞) :
    ε0 n + ε1 + ((2 : ℝ≥0∞) ^ 149)⁻¹ ≤ ε1 + ((2 : ℝ≥0∞) ^ 148)⁻¹ := by
  have h0 : ε0 n ≤ ((2 : ℝ≥0∞) ^ 149)⁻¹ :=
    (ε0_le n hn).trans (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  calc ε0 n + ε1 + ((2 : ℝ≥0∞) ^ 149)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 149)⁻¹ + ε1 + ((2 : ℝ≥0∞) ^ 149)⁻¹ := by gcongr
    _ = ε1 + (((2 : ℝ≥0∞) ^ (148 + 1))⁻¹ + ((2 : ℝ≥0∞) ^ (148 + 1))⁻¹) := by ring
    _ = ε1 + ((2 : ℝ≥0∞) ^ 148)⁻¹ := by rw [two_inv_add]

/-- **`W`'s opening coins are uniform up to `ε1 + 2^-148`**, `ε1` level 1's top call's freshness. -/
theorem coinsUniform_W' [SampleableType (Fin wLayout.maskDim → K)] {ε1 : ℝ≥0∞}
    (h1 : TopFresh1 wLayout ε1) (hH : Coins.CoinsHeads wLayout (WhirView.q0 26))
    (bad : (Fin wLayout.dv → E) → (honestG wLayout).DS → (honestG wLayout).DQ → Prop) (D : Fin wLayout.dataDim → K)
    (p : Fin wLayout.dv → E) (A : Layout.OpeningDistinguisher) :
    (honestG wLayout).CoinsUniform bad D p A (coinsOf wLayout (WhirView.q0 26) p) (ε1 + ((2 : ℝ≥0∞) ^ 148)⁻¹) :=
  coinsUniform_mono (coinsUniform_W (topFresh0 wLayout (by decide)) h1 hH bad D p A) (eps_W 26 (by decide) ε1)

/-- **`T`'s opening coins are uniform up to `ε1 + 2^-148`**. -/
theorem coinsUniform_T' [SampleableType (Fin tLayout.maskDim → K)] {ε1 : ℝ≥0∞}
    (h1 : TopFresh1 tLayout ε1) (hH : Coins.CoinsHeads tLayout (WhirView.q0 28))
    (bad : (Fin tLayout.dv → E) → (honestG tLayout).DS → (honestG tLayout).DQ → Prop) (D : Fin tLayout.dataDim → K)
    (p : Fin tLayout.dv → E) (A : Layout.OpeningDistinguisher) :
    (honestG tLayout).CoinsUniform bad D p A (coinsOf tLayout (WhirView.q0 28) p) (ε1 + ((2 : ℝ≥0∞) ^ 148)⁻¹) :=
  coinsUniform_mono (coinsUniform_T (topFresh0 tLayout (by decide)) h1 hH bad D p A) (eps_W 28 (by decide) ε1)

end

end V5zCore.PlainZkTable.CoinsAlt

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.coinsUniform_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.coinsUniform_W

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.coinsUniform_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.coinsUniform_T

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.coinsUniform_W'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.coinsUniform_W'

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.coinsUniform_T'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.coinsUniform_T'
