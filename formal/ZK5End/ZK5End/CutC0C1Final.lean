-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1): `c0c1_W`, `c0c1_T` with the cut game's output in the simulator's order
-- and the flag discharged (`HybOpen`, `FlagLeCutRev.flagLeCut_revOpen`).
import ZK5End.CutC0C1Open
import ZK5End.FlagLeCutRev

/-!
# C0 ≈ C1 at `W` and `T`, no hypothesis left (`c0c1_W_flag`, `c0c1_T_flag`)

`c0c1_W'` / `c0c1_T'` with the flagged cut game's flag bounded by C1's flag of the opening's bad histories
`badRevOpen` (`flagLeCut_revOpen`): within `4 εcoll L Qpre + 2 (Q₁ + Q₂ + qpc n + qpo n) β + 2 Pr_C1[flag]`.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient V5zCore
open V5zCore.PlainZkTable (nLeaves qpc qpo)
open V5z.FlagStep (pE)
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.CutChain

noncomputable section

/-- **C0 ≈ C1 at `W`**: within `4 εcoll + 2 Q β` and twice C1's flag of `badRevOpen`. -/
theorem c0c1_W_flag [SampleableType (Fin wLayout.maskDim → K)] [Fintype Digest] (D : Fin wLayout.dataDim → K)
    {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : PermutationEdges KeccakState)
    (Qpre : ℕ) (hE : E₀.length ≤ Qpre) {Q₁ Q₂ : ℕ} (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁)
    (hpost : ∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₂) :
    Within (V5z.StepWT.adaptCut wLayout false V5z.StepWT.goodW D mid post E₀)
      (V5z.StepWT.adaptHyb wLayout false V5z.StepWT.goodW (revOpen wLayout) D mid post E₀)
      (4 * V5z.EdgeOrder.εcoll wLayout Qpre + 2 * ((Q₁ + Q₂ + qpc wLayout.n + qpo wLayout.n : ℕ) *
        hybBeta KeccakState (nLeaves wLayout) 3 pE (2 ^ 1344)) +
        2 * Pr{let b ← ((V5z.StepWT.preOne wLayout true D mid >>= V5z.StepWT.badCont wLayout false V5z.StepWT.goodW D
          (V5z.StepWT.flagOpen wLayout (badRevOpen wLayout) (V5zCore.PlainZkTable.qpo wLayout.n) (σ := σ))).run'
            (E₀, []))}[b = true]) :=
  c0c1_W' D mid post E₀ Qpre hE hmid hpost _
    (flagLeCut_revOpen wLayout V5z.StepWT.goodW D mid post (by decide) V5z.StepWT.masksInvisibleAt_W
      (V5z.FlagStep.surj_of_blockFree wLayout V5zCore.PlainZkTable.blockFreeW) E₀)

/-- **C0 ≈ C1 at `T`**: within `4 εcoll + 2 Q β` and twice C1's flag of `badRevOpen`. -/
theorem c0c1_T_flag [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest] (D : Fin tLayout.dataDim → K)
    {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : PermutationEdges KeccakState)
    (Qpre : ℕ) (hE : E₀.length ≤ Qpre) {Q₁ Q₂ : ℕ} (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁)
    (hpost : ∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₂) :
    Within (V5z.StepWT.adaptCut tLayout false V5z.StepWT.goodT D mid post E₀)
      (V5z.StepWT.adaptHyb tLayout false V5z.StepWT.goodT (revOpen tLayout) D mid post E₀)
      (4 * V5z.EdgeOrder.εcoll tLayout Qpre + 2 * ((Q₁ + Q₂ + qpc tLayout.n + qpo tLayout.n : ℕ) *
        hybBeta KeccakState (nLeaves tLayout) 3 pE (2 ^ 1344)) +
        2 * Pr{let b ← ((V5z.StepWT.preOne tLayout true D mid >>= V5z.StepWT.badCont tLayout false V5z.StepWT.goodT D
          (V5z.StepWT.flagOpen tLayout (badRevOpen tLayout) (V5zCore.PlainZkTable.qpo tLayout.n) (σ := σ))).run'
            (E₀, []))}[b = true]) :=
  c0c1_T' D mid post E₀ Qpre hE hmid hpost _
    (flagLeCut_revOpen tLayout V5z.StepWT.goodT D mid post (by decide) V5z.StepWT.masksInvisibleAt_T
      (V5z.FlagStep.surj_of_blockFree tLayout V5zCore.PlainZkTable.blockFreeT) E₀)

end

end V5z.CutChain

/-- info: 'V5z.CutChain.c0c1_W_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.CutChain.c0c1_W_flag

/-- info: 'V5z.CutChain.c0c1_T_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.CutChain.c0c1_T_flag
