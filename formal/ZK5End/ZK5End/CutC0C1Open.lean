-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1): `c0c1_W`, `c0c1_T` with the cut game's output in the simulator's order
-- discharged (`HybOpen.hybOpenEq_W`, `hybOpenEq_T`).
import ZK5End.CutC0C1
import ZK5End.HybOpen

/-!
# C0 ≈ C1 at `W` and `T`, the flag left (`c0c1_W'`, `c0c1_T'`)

`c0c1_W` / `c0c1_T` with `HybOpenEq` proved: within `4 εcoll L Qpre + 2 (Q₁ + Q₂ + qpc n + qpo n) β + 2 εF`, `εF`
the flagged cut game's flag in the simulator's order (`FlagLeCut`).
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

/-- **C0 ≈ C1 at `W`**, the flag left. -/
theorem c0c1_W' [SampleableType (Fin wLayout.maskDim → K)] [Fintype Digest] (D : Fin wLayout.dataDim → K)
    {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : PermutationEdges KeccakState)
    (Qpre : ℕ) (hE : E₀.length ≤ Qpre) {Q₁ Q₂ : ℕ} (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁)
    (hpost : ∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₂) (εF : ℝ≥0∞)
    (hF : Pr{let z ← openFlagExp wLayout V5z.StepWT.goodW (revOpen wLayout) D mid post E₀}[
      (V5z.CutGame.cutTG wLayout V5z.StepWT.goodW (revOpen wLayout) D mid post).Flagged z.2] ≤ εF) :
    Within (V5z.StepWT.adaptCut wLayout false V5z.StepWT.goodW D mid post E₀)
      (V5z.StepWT.adaptHyb wLayout false V5z.StepWT.goodW (revOpen wLayout) D mid post E₀)
      (4 * V5z.EdgeOrder.εcoll wLayout Qpre + 2 * ((Q₁ + Q₂ + qpc wLayout.n + qpo wLayout.n : ℕ) *
        hybBeta KeccakState (nLeaves wLayout) 3 pE (2 ^ 1344)) + 2 * εF) :=
  c0c1_W D mid post E₀ Qpre hE hmid hpost εF (V5z.HybOpen.hybOpenEq_W (revOpen wLayout) D mid post E₀) hF

/-- **C0 ≈ C1 at `T`**, the flag left. -/
theorem c0c1_T' [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest] (D : Fin tLayout.dataDim → K)
    {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : PermutationEdges KeccakState)
    (Qpre : ℕ) (hE : E₀.length ≤ Qpre) {Q₁ Q₂ : ℕ} (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁)
    (hpost : ∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₂) (εF : ℝ≥0∞)
    (hF : Pr{let z ← openFlagExp tLayout V5z.StepWT.goodT (revOpen tLayout) D mid post E₀}[
      (V5z.CutGame.cutTG tLayout V5z.StepWT.goodT (revOpen tLayout) D mid post).Flagged z.2] ≤ εF) :
    Within (V5z.StepWT.adaptCut tLayout false V5z.StepWT.goodT D mid post E₀)
      (V5z.StepWT.adaptHyb tLayout false V5z.StepWT.goodT (revOpen tLayout) D mid post E₀)
      (4 * V5z.EdgeOrder.εcoll tLayout Qpre + 2 * ((Q₁ + Q₂ + qpc tLayout.n + qpo tLayout.n : ℕ) *
        hybBeta KeccakState (nLeaves tLayout) 3 pE (2 ^ 1344)) + 2 * εF) :=
  c0c1_T D mid post E₀ Qpre hE hmid hpost εF (V5z.HybOpen.hybOpenEq_T (revOpen tLayout) D mid post E₀) hF

end

end V5z.CutChain

/-- info: 'V5z.CutChain.c0c1_W'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.CutChain.c0c1_W'

/-- info: 'V5z.CutChain.c0c1_T'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.CutChain.c0c1_T'
