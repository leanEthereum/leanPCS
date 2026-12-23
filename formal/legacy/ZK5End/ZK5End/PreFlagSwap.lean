-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here: `FlagStep` reversed (the real world's bad claim at most the simulated world's), by the same Merkle hybrid
-- (`ZK5End.FlagStep`, WP-H's `real_close_hybW`), for the pre-proof flags' commitment swaps.
import ZK5End.FlagStep

/-!
# `FlagStep` reversed

**`flagStepRev`**: for a layout of `6 ≤ n ≤ 64` variables whose masks move every leaf's first block freely and whose
leaves' first blocks collide pairwise with probability `2^-1088`,

  `Pr[flagAt false] ≤ Pr[flagAt true] + εFlag L (Q + Qpre)`,

the closeness of WP-H's real and hybrid games of the commitment (`real_close_hybW`, a `CloseF` statement) read the
other way than `flagStep`. **`flagStepRev_W`**, **`flagStepRev_T`**: at `wLayout` and `tLayout`.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient V5zCore
open V5zCore.PlainZkTable (as₀ qpc nLeaves rowOf sampP PairShift pBlock leafBound)
open MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient.EndToEnd (CloseF)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.FlagStep

noncomputable section

variable (L : V5zCore.Layout)

/-- **`FlagStep` reversed**: the real world's bad claim is at most the simulated world's plus `εFlag L (Q + Qpre)`. -/
theorem flagStepRev (hn6 : 6 ≤ L.n) (hn : L.n ≤ 64) [SampleableType (Fin L.maskDim → K)] [Fintype Digest]
    (hpair : ∀ i j : Fin (nLeaves L), j < i → PairShift L i.val j.val)
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
    (good : List E → Prop) {σ : Type} (E₀ : Edges) (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (Q₁ Q Qpre : ℕ)
    (hE : E₀.length ≤ Qpre) (hQ : Q₁ ≤ Q) (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁) :
    Pr{let b ← V5z.StepWT.flagAt L false good D mid E₀}[b = true] ≤
      Pr{let b ← V5z.StepWT.flagAt L true good D mid E₀}[b = true] + εFlag L (Q + Qpre) := by
  letI : DecidableEq (CS L) := Classical.decEq _
  letI : DecidableEq CA := Classical.decEq _
  set samp : ProbComp (Fin L.maskDim → K) := $ᵗ (Fin L.maskDim → K)
  have hc := V5z.MerkleTagged.real_close_hybW (setupC L D) E₀ as₀ samp
    (commitHist L D pE fun s i ω₀ x ↦ unpred_commit L hsurj D s i ω₀ x)
    (commitHist_univ L D pE fun s i ω₀ x ↦ unpred_commit L hsurj D s i ω₀ x) rfl next_injective (2 ^ 1344)
    (by positivity) card_out_fibre (commitG L mid) (Q₁ + qpc L.n) (fun dg ↦ queryCost_commitG L mid hmid dg)
  have h := hc (testF L good D) fun x ↦ by unfold testF; split_ifs <;> simp
  rw [expect_testF, expect_testF] at h
  have hhyb : Pr{let b ← V5z.StepWT.flagAt L true good D mid E₀}[b = true] =
      Pr{let b ← (fun x ↦ flagOut L good D x.1 x.2) <$>
        V5z.MerkleTagged.hybExpW (setupC L D) (commitG L mid) E₀ as₀ samp}[b = true] := by
    refine EvalDistEq.prEvent_eq ?_ _
    rw [flagAt_true_eq L hn6]
    unfold V5z.MerkleTagged.hybExpW
    simp only [map_bind, Functor.map_map]
    refine EvalDistEq.bind (V5zCore.PlainZkTable.sampP_uniform L.maskDim) fun ω ↦ ?_
    refine (EvalDistEq.bind_left (ysP_uniform (nLeaves L)) _).trans ?_
    rw [bind_map_left]
    refine EvalDistEq.bind_right _ fun ys ↦ ?_
    rw [digestsOf_encYs, ← hybFlag_eq L good D mid E₀ ω ys]
  have hreal : Pr{let b ← V5z.StepWT.flagAt L false good D mid E₀}[b = true] =
      Pr{let b ← (fun x ↦ flagOut L good D x.1 x.2) <$>
        V5z.MerkleTagged.realExpW (setupC L D) (commitG L mid) E₀ as₀ samp}[b = true] := by
    refine EvalDistEq.prEvent_eq ?_ _
    rw [flagAt_false_eq L]
    unfold V5z.MerkleTagged.realExpW
    simp only [map_bind, Functor.map_map]
    refine EvalDistEq.bind (V5zCore.PlainZkTable.sampP_uniform L.maskDim) fun ω ↦ ?_
    rw [← realFlag_eq L hn6 hn good D mid E₀ ω]
  rw [hhyb, hreal]
  refine h.trans ?_
  gcongr
  have hleaf := expect_leafErr_E₀ L D hpair hsurj E₀
  unfold εFlag
  refine add_le_add ?_ ?_
  · refine hleaf.trans ?_
    gcongr <;> omega
  · gcongr
    omega

/-- **`FlagStep` reversed at `W`.** -/
theorem flagStepRev_W [SampleableType (Fin wLayout.maskDim → K)] [Fintype Digest] (good : List E → Prop)
    {σ : Type} (E₀ : Edges) (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (Q₁ Q Qpre : ℕ)
    (hE : E₀.length ≤ Qpre) (hQ : Q₁ ≤ Q) (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁) :
    Pr{let b ← V5z.StepWT.flagAt wLayout false good D mid E₀}[b = true] ≤
      Pr{let b ← V5z.StepWT.flagAt wLayout true good D mid E₀}[b = true] + εFlag wLayout (Q + Qpre) :=
  flagStepRev wLayout (by decide) (by decide) (V5zCore.PlainZkTable.pairShift_W V5zCore.PlainZkTable.pairCoinsW)
    (surj_of_blockFree wLayout V5zCore.PlainZkTable.blockFreeW) good E₀ D mid Q₁ Q Qpre hE hQ hmid

/-- **`FlagStep` reversed at `T`.** -/
theorem flagStepRev_T [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest] (good : List E → Prop)
    {σ : Type} (E₀ : Edges) (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (Q₁ Q Qpre : ℕ)
    (hE : E₀.length ≤ Qpre) (hQ : Q₁ ≤ Q) (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁) :
    Pr{let b ← V5z.StepWT.flagAt tLayout false good D mid E₀}[b = true] ≤
      Pr{let b ← V5z.StepWT.flagAt tLayout true good D mid E₀}[b = true] + εFlag tLayout (Q + Qpre) :=
  flagStepRev tLayout (by decide) (by decide) (V5zCore.PlainZkTable.pairShift_T V5zCore.PlainZkTable.pairCoinsT)
    (surj_of_blockFree tLayout V5zCore.PlainZkTable.blockFreeT) good E₀ D mid Q₁ Q Qpre hE hQ hmid

end

end V5z.FlagStep
