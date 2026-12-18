-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): `AdaptCutBadO`'s bound at `AdaptCutRevOpen`'s bad histories
-- `badRev` (the leaves the proof shows, `revOpen`).
import ZK5End.AdaptCutBadO
import ZK5End.AdaptCutRevOpen

/-!
# C1 ≈ C2 at `revOpen`: `cutSwapR_W_closed`, `cutSwapR_T_closed`

`cutSwapR_W` (`_T`) leaves the two flags of `badRev L` (`Surj z`, and the committed level-0 digests not pairwise
distinct or no Lemma 2 shift at the answers so far). A flagged run has, by `anyBad_badRev`, either repeated level-0
digests (`X w := ¬ Distinct0 (treeH L) w.levels`, a commitment-only event: its probability on `simCommitPre` is a
birthday bound, the hypothesis `εR`) or `Surj z` and a prefix with no shift, where `ShiftBadStar` (the static work's
`hflag` at the opening's coins) gives prefix-bad coins (`flagBadStarX_badRev`). With `AdaptCutBadO`'s
`cutSwapX_W_closed`:

**`cutSwapR_W_closed`**: C1 ≈ C2 at `W` (`rev := revOpen`) within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + εR) + 3 · 2^-128 + εzW Qpre`, from `ShiftBadStar`, `SimCoinsFree`,
`SimCoinsPoint` and the level-0 digests' bound `εR`; **`cutSwapR_T_closed`** the same at `T` with `εzT Qpre`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore WhirView
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout)

/-- **The commitment's bad event at `revOpen`**: its level-0 digests are not pairwise distinct. -/
def notDistinct0 (w : SimPre) : Prop := ¬ Distinct0 (treeH L) w.levels.toArray

/-- **`FlagBadStarX` at `badRev`** from `ShiftBadStar`. -/
theorem flagBadStarX_badRev (N2 : (Fin L.dv → E) → Prop) (nq Qp : ℕ) (h : ShiftBadStar L N2 nq Qp) :
    FlagBadStarX L N2 (badRev L) (notDistinct0 L) nq Qp := by
  intro w c claim t s p hc hN hpt z hz hb
  obtain ⟨hs, hD | hsh⟩ := (anyBad_badRev L w c claim _).1 hb
  · exact Or.inr hD
  · exact Or.inl (h w c claim t s p hc hs hN hpt z hz hsh)

/-- **C1 ≈ C2 at `W`, the leaves the proof shows, closed**: within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + εR) + 3 · 2^-128 + εzW Qpre`. -/
theorem cutSwapR_W_closed
    (hS : ShiftBadStar wLayout PlainZkTable.N2W nqW (V5zCore.PlainZkTable.qpo wLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree wLayout nqW goodW εC) (hP : SimCoinsPoint wLayout nqW goodW PofW εP)
    {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    {εR : ℝ≥0∞} (hR : Pr{let ws ← (simCommitPre wLayout.n).run (E₀, [])}[notDistinct0 wLayout ws.1] ≤ εR) :
    Within (adaptHyb wLayout false goodW (revOpen wLayout) D mid post E₀)
      (adaptHyb wLayout true goodW (revOpen wLayout) D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + εR) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)) :=
  cutSwapX_W_closed (revOpen wLayout) D mid post (badRev wLayout) (zeroT wLayout)
    (frozenRel_revOpen wLayout (by rw [V5zCore.wLayout_n]; norm_num) goodW D _) (notDistinct0 wLayout)
    (flagBadStarX_badRev wLayout _ _ _ hS) hC hP Q Qpre E₀ hE hQ hR

/-- **C1 ≈ C2 at `T`, the leaves the proof shows, closed**: within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + εR) + 3 · 2^-128 + εzT Qpre`. -/
theorem cutSwapR_T_closed
    (hS : ShiftBadStar tLayout PlainZkTable.N2T nqT (V5zCore.PlainZkTable.qpo tLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree tLayout nqT goodT εC) (hP : SimCoinsPoint tLayout nqT goodT PofT εP)
    {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    {εR : ℝ≥0∞} (hR : Pr{let ws ← (simCommitPre tLayout.n).run (E₀, [])}[notDistinct0 tLayout ws.1] ≤ εR) :
    Within (adaptHyb tLayout false goodT (revOpen tLayout) D mid post E₀)
      (adaptHyb tLayout true goodT (revOpen tLayout) D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + εR) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)) :=
  cutSwapX_T_closed (revOpen tLayout) D mid post (badRev tLayout) (zeroT tLayout)
    (frozenRel_revOpen tLayout (by rw [V5zCore.tLayout_n]; norm_num) goodT D _) (notDistinct0 tLayout)
    (flagBadStarX_badRev tLayout _ _ _ hS) hC hP Q Qpre E₀ hE hQ hR

end

end V5z.StepWT

/-- info: 'V5z.StepWT.cutSwapR_W_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapR_W_closed

/-- info: 'V5z.StepWT.cutSwapR_T_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapR_T_closed
