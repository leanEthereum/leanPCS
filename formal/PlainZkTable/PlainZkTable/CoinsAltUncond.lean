-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsUniform` with no hypothesis).
import PlainZkTable.CoinsAltDrop4
import PlainZkTable.FlagCoins

/-!
# `CoinsUniform` at `W` and `T`, unconditionally

`coinsUniform_W_closed`, `coinsUniform_T_closed` (within `2^-148`) with the prover's congruence `CoinsHeads`
discharged (`coinsHeads_W`, `coinsHeads_T`).
-/

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics PcsQuotient.EndToEnd
open scoped ENNReal

/-- **`W`'s opening coins are uniform up to `2^-148`.** -/
theorem coinsUniform_W_uncond [SampleableType (Fin wLayout.maskDim → K)]
    (bad : (Fin wLayout.dv → E) → (honestG wLayout).DS → (honestG wLayout).DQ → Prop) (D : Fin wLayout.dataDim → K)
    (p : Fin wLayout.dv → E) (A : Layout.OpeningDistinguisher) :
    (honestG wLayout).CoinsUniform bad D p A (coinsOf wLayout (WhirView.q0 26) p) ((2 : ℝ≥0∞) ^ 148)⁻¹ :=
  coinsUniform_W_closed coinsHeads_W bad D p A

/-- **`T`'s opening coins are uniform up to `2^-148`.** -/
theorem coinsUniform_T_uncond [SampleableType (Fin tLayout.maskDim → K)]
    (bad : (Fin tLayout.dv → E) → (honestG tLayout).DS → (honestG tLayout).DQ → Prop) (D : Fin tLayout.dataDim → K)
    (p : Fin tLayout.dv → E) (A : Layout.OpeningDistinguisher) :
    (honestG tLayout).CoinsUniform bad D p A (coinsOf tLayout (WhirView.q0 28) p) ((2 : ℝ≥0∞) ^ 148)⁻¹ :=
  coinsUniform_T_closed coinsHeads_T bad D p A

end V5zCore.PlainZkTable.CoinsAlt

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.coinsUniform_W_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.coinsUniform_W_uncond

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.coinsUniform_T_uncond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.coinsUniform_T_uncond
