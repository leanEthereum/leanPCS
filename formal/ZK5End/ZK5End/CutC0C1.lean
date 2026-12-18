-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1): `c0c1_of_runs` with its errors bounded, at `W` and `T`.
import ZK5End.CutChainMain

/-!
# C0 ≈ C1 at `W` and `T` (`c0c1_W`, `c0c1_T`)

From `c0c1_of_runs`: the leaves' collisions with `E₀` averaged over the mask (`FlagStep.expect_leafErr_E₀`) are
`εcoll L |E₀|`, so for `E₀` of at most `Qpre` edges and an environment of `Q₁ + Q₂` calls,

  `Within (adaptCut L false) (adaptHyb L false) (4 εcoll L Qpre + 2 (Q₁ + Q₂ + qpc n + qpo n) β + 2 εF)`,

`β = hybBeta(N, 3, 2^-896, 2^1344)`, `εF` the flagged cut game's flag (`FlagLeCut`), given the cut game's output in
the simulator's order (`HybOpenEq`).
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient V5zCore
open V5zCore.PlainZkTable (nLeaves rowOf pBlock qpc qpo)
open V5z.FlagStep (pE)
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.CutChain

noncomputable section

theorem εcoll_mono (L : V5zCore.Layout) {e e' : ℕ} (h : e ≤ e') :
    V5z.EdgeOrder.εcoll L e ≤ V5z.EdgeOrder.εcoll L e' := by
  unfold V5z.EdgeOrder.εcoll
  gcongr

variable (L : V5zCore.Layout) (good : List E → Prop) (rev : V5z.StepWT.RevF L) (D : Fin L.dataDim → K) {σ : Type}
  (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
  (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)

/-- **C0 ≈ C1, the Merkle error bounded**: the leaves' collisions with `E₀` are `εcoll`. -/
theorem c0c1_le [SampleableType (Fin L.maskDim → K)] [Fintype Digest] (hn6 : 6 ≤ L.n) (hn : L.n ≤ 64)
    (hvis : V5z.StepWT.MasksInvisibleAt L good)
    (hpair : ∀ i j : Fin (nLeaves L), j < i → V5zCore.PlainZkTable.PairShift L i.val j.val)
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
    (hEO : V5z.EdgeOrder.EdgeOrderAt L) (E₀ : PermutationEdges KeccakState) (Qpre : ℕ) (hE : E₀.length ≤ Qpre)
    {Q₁ Q₂ : ℕ} (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁)
    (hpost : ∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₂) (εF : ℝ≥0∞)
    (hO : HybOpenEq L good rev D mid post E₀)
    (hF : Pr{let z ← openFlagExp L good rev D mid post E₀}[(V5z.CutGame.cutTG L good rev D mid post).Flagged z.2] ≤ εF) :
    Within (V5z.StepWT.adaptCut L false good D mid post E₀) (V5z.StepWT.adaptHyb L false good rev D mid post E₀)
      (4 * V5z.EdgeOrder.εcoll L Qpre +
        2 * ((Q₁ + Q₂ + qpc L.n + qpo L.n : ℕ) * hybBeta KeccakState (nLeaves L) 3 pE (2 ^ 1344)) + 2 * εF) := by
  have h := c0c1_of_runs L good rev D mid post hn6 hn hvis hsurj hEO E₀ hmid hpost εF hO hF
  have hl := V5z.FlagStep.expect_leafErr_E₀ L D hpair hsurj E₀
  have hc : V5z.EdgeOrder.εcoll L E₀.length ≤ V5z.EdgeOrder.εcoll L Qpre := εcoll_mono L hE
  have hM : εM L D E₀ (Q₁ + Q₂ + qpc L.n + qpo L.n) ≤ V5z.EdgeOrder.εcoll L Qpre +
      (Q₁ + Q₂ + qpc L.n + qpo L.n : ℕ) * hybBeta KeccakState (nLeaves L) 3 pE (2 ^ 1344) :=
    add_le_add (hl.trans hc) le_rfl
  have hε : 2 * εM L D E₀ (Q₁ + Q₂ + qpc L.n + qpo L.n) + 2 * V5z.EdgeOrder.εcoll L E₀.length + 2 * εF ≤
      4 * V5z.EdgeOrder.εcoll L Qpre +
        2 * ((Q₁ + Q₂ + qpc L.n + qpo L.n : ℕ) * hybBeta KeccakState (nLeaves L) 3 pE (2 ^ 1344)) + 2 * εF :=
    calc _ ≤ 2 * (V5z.EdgeOrder.εcoll L Qpre +
          (Q₁ + Q₂ + qpc L.n + qpo L.n : ℕ) * hybBeta KeccakState (nLeaves L) 3 pE (2 ^ 1344)) +
          2 * V5z.EdgeOrder.εcoll L Qpre + 2 * εF := by gcongr
      _ = _ := by ring
  exact ⟨h.1.trans (add_le_add le_rfl hε), h.2.trans (add_le_add le_rfl hε)⟩

/-- **C0 ≈ C1 at `W`** (`2^26` words, `revOpen`), from `E₀` of at most `Qpre` edges. -/
theorem c0c1_W [SampleableType (Fin wLayout.maskDim → K)] [Fintype Digest] (D : Fin wLayout.dataDim → K)
    {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : PermutationEdges KeccakState)
    (Qpre : ℕ) (hE : E₀.length ≤ Qpre) {Q₁ Q₂ : ℕ} (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁)
    (hpost : ∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₂) (εF : ℝ≥0∞)
    (hO : HybOpenEq wLayout V5z.StepWT.goodW (revOpen wLayout) D mid post E₀)
    (hF : Pr{let z ← openFlagExp wLayout V5z.StepWT.goodW (revOpen wLayout) D mid post E₀}[
      (V5z.CutGame.cutTG wLayout V5z.StepWT.goodW (revOpen wLayout) D mid post).Flagged z.2] ≤ εF) :
    Within (V5z.StepWT.adaptCut wLayout false V5z.StepWT.goodW D mid post E₀)
      (V5z.StepWT.adaptHyb wLayout false V5z.StepWT.goodW (revOpen wLayout) D mid post E₀)
      (4 * V5z.EdgeOrder.εcoll wLayout Qpre + 2 * ((Q₁ + Q₂ + qpc wLayout.n + qpo wLayout.n : ℕ) *
        hybBeta KeccakState (nLeaves wLayout) 3 pE (2 ^ 1344)) + 2 * εF) :=
  c0c1_le wLayout V5z.StepWT.goodW (revOpen wLayout) D mid post (by decide) (by decide) V5z.StepWT.masksInvisibleAt_W
    (V5zCore.PlainZkTable.pairShift_W V5zCore.PlainZkTable.pairCoinsW)
    (V5z.FlagStep.surj_of_blockFree wLayout V5zCore.PlainZkTable.blockFreeW) V5z.EdgeOrder.edgeOrder_W E₀ Qpre hE
    hmid hpost εF hO hF

/-- **C0 ≈ C1 at `T`** (`2^28` words, `revOpen`), from `E₀` of at most `Qpre` edges. -/
theorem c0c1_T [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest] (D : Fin tLayout.dataDim → K)
    {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : PermutationEdges KeccakState)
    (Qpre : ℕ) (hE : E₀.length ≤ Qpre) {Q₁ Q₂ : ℕ} (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁)
    (hpost : ∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₂) (εF : ℝ≥0∞)
    (hO : HybOpenEq tLayout V5z.StepWT.goodT (revOpen tLayout) D mid post E₀)
    (hF : Pr{let z ← openFlagExp tLayout V5z.StepWT.goodT (revOpen tLayout) D mid post E₀}[
      (V5z.CutGame.cutTG tLayout V5z.StepWT.goodT (revOpen tLayout) D mid post).Flagged z.2] ≤ εF) :
    Within (V5z.StepWT.adaptCut tLayout false V5z.StepWT.goodT D mid post E₀)
      (V5z.StepWT.adaptHyb tLayout false V5z.StepWT.goodT (revOpen tLayout) D mid post E₀)
      (4 * V5z.EdgeOrder.εcoll tLayout Qpre + 2 * ((Q₁ + Q₂ + qpc tLayout.n + qpo tLayout.n : ℕ) *
        hybBeta KeccakState (nLeaves tLayout) 3 pE (2 ^ 1344)) + 2 * εF) :=
  c0c1_le tLayout V5z.StepWT.goodT (revOpen tLayout) D mid post (by decide) (by decide) V5z.StepWT.masksInvisibleAt_T
    (V5zCore.PlainZkTable.pairShift_T V5zCore.PlainZkTable.pairCoinsT)
    (V5z.FlagStep.surj_of_blockFree tLayout V5zCore.PlainZkTable.blockFreeT) V5z.EdgeOrder.edgeOrder_T E₀ Qpre hE
    hmid hpost εF hO hF

end

end V5z.CutChain

/-- info: 'V5z.CutChain.c0c1_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.CutChain.c0c1_W

/-- info: 'V5z.CutChain.c0c1_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.CutChain.c0c1_T
