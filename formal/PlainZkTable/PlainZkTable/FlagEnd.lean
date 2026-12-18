-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I with WP-O: Theorems 1 and 5 for the honest opening).
import PlainZkTable.FlagTheorems
import PlainZkTable.FlagCoins
import PlainZkTable.CoinsAltDeployed

/-!
# Theorems 1 and 5 for the honest opening, `hflag` and `CoinsHeads` proved

`theorem1_fresh`, `theorem5_fresh` (`hflag` from the honest prover's facts) with the coins' freshness of
`CoinsAltDeployed` (`coinsUniform_W'`, `coinsUniform_T'`, given `CoinsHeads`, proved here by `coinsHeads_W`,
`coinsHeads_T`): left only level 1's top call's freshness `TopFresh1` (`ε1`).
-/

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics
open OracleComp OracleSpec Common MerkleHide
open scoped ENNReal

noncomputable section

/-- **Theorem 1 for the honest opening** (`W`, `2^26` words): within
`2 · merkleTerm + 2 (10 / 2^128 + ε1 + 2^-148)`, given level 1's top call's freshness. -/
theorem theorem1_end [SampleableType (Fin wLayout.maskDim → K)] {ε1 : ℝ≥0∞} (h1 : CoinsAlt.TopFresh1 wLayout ε1) :
    Theorem1 N2W fun Q ↦ 2 * merkleTerm wLayout (leafBound (2 ^ 21)) pBlock (qp wLayout.n) Q +
      2 * (10 / 2 ^ 128 + (ε1 + ((2 : ℝ≥0∞) ^ 148)⁻¹)) :=
  theorem1_fresh fun D p A _ ↦ CoinsAlt.coinsUniform_W' h1 coinsHeads_W _ D p A

/-- **Theorem 5 for the honest opening** (`T`, `2^28` words), given level 1's top call's freshness. -/
theorem theorem5_end [SampleableType (Fin tLayout.maskDim → K)] {ε1 : ℝ≥0∞} (h1 : CoinsAlt.TopFresh1 tLayout ε1) :
    Theorem5 N2T fun Q ↦ 2 * merkleTerm tLayout (leafBound (2 ^ 23)) pBlock (qp tLayout.n) Q +
      2 * (10 / 2 ^ 128 + (ε1 + ((2 : ℝ≥0∞) ^ 148)⁻¹)) :=
  theorem5_fresh fun D p A _ ↦ CoinsAlt.coinsUniform_T' h1 coinsHeads_T _ D p A

end

/-- info: 'V5zCore.PlainZkTable.theorem1_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorem1_end

/-- info: 'V5zCore.PlainZkTable.theorem5_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorem5_end

end V5zCore.PlainZkTable
