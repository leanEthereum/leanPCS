-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1): the chain assembled (`CutChain`).
import ZK5End.CutChain

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient V5zCore
open V5zCore.PlainZkTable (nLeaves rowOf TGame pBlock qpc qpo)
open V5z.FlagStep (pE)
open V5z.CutGame V5z.CutCouple
open MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient.EndToEnd (CloseF)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.CutChain

noncomputable section

variable (L : V5zCore.Layout) (good : List E → Prop) (rev : V5z.StepWT.RevF L) (D : Fin L.dataDim → K) {σ : Type}
  (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
  (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
variable [SampleableType (Fin L.maskDim → K)]

set_option quotPrecheck false

local notation "ΓC" => cutTG L good rev D mid post
local notation "BC" => Bc L good rev D
local notation "XC" => (cutTG L good rev D mid post).toGame.setup D (pc L)
local notation "GC" => (cutTG L good rev D mid post).toGame.G (pc L) (Ac)
local notation "XfC" => ((cutTG L good rev D mid post).freeze (Bc L good rev D)).toGame.setup D (pc L)
local notation "GfC" => ((cutTG L good rev D mid post).freeze (Bc L good rev D)).toGame.G (pc L) (Ac)
local notation "dfC" => ((cutTG L good rev D mid post).freeze (Bc L good rev D)).toGame.d₀
local notation "sampC" => ($ᵗ (Fin L.maskDim → K) : ProbComp (Fin L.maskDim → K))

/-- **C0 ≈ C1 from the cut game's runs in the simulator's order**: its output is `adaptHyb L false`'s (`hO`), its
flag at most `εF` (`hF`). -/
theorem c0c1_of_runs [Fintype Digest] (hn6 : 6 ≤ L.n) (hn : L.n ≤ 64) (hvis : V5z.StepWT.MasksInvisibleAt L good)
    (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
    (hEO : V5z.EdgeOrder.EdgeOrderAt L) (E₀ : PermutationEdges KeccakState) {Q₁ Q₂ : ℕ}
    (hmid : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q₁)
    (hpost : ∀ s o, QueryCostAtMost (post s o) permutationCallCost Q₂) (εF : ℝ≥0∞)
    (hO :
      Pr{let z ← (V5z.EdgeOrder.openExpW XC GC E₀ (cs₀ L) sampC)}[z.2 = true] =
      Pr{let b ← V5z.StepWT.adaptHyb L false good rev D mid post E₀}[b = true])
    (hF : Pr{let z ← openFlagExp L good rev D mid post E₀}[TGame.Flagged ΓC z.2] ≤ εF) :
    Within (V5z.StepWT.adaptCut L false good D mid post E₀) (V5z.StepWT.adaptHyb L false good rev D mid post E₀)
      (2 * εM L D E₀ (Q₁ + Q₂ + qpc L.n + qpo L.n) + 2 * V5z.EdgeOrder.εcoll L E₀.length + 2 * εF) := by
  -- the real side
  have hR : Pr{let b ← V5z.StepWT.adaptCut L false good D mid post E₀}[b = true] =
      Pr{let b ← realExp XC GC E₀ (cs₀ L) sampC}[b = true] :=
    (adaptCut_false_represents L good D hn6 hn hvis rev mid post (pc L) (Ac) E₀).prEvent_eq _
  have h1 : Pr{let b ← realExp XC GC E₀ (cs₀ L) sampC}[b = true] ≤
      Pr{let b ← realExp XfC GfC E₀ dfC sampC}[b = true] + TGame.badProbFrom ΓC BC D (pc L) (Ac) E₀ :=
    TGame.real_le_freeze_addFrom ΓC BC D (pc L) (Ac) E₀
  have h1' : Pr{let b ← realExp XfC GfC E₀ dfC sampC}[b = true] ≤
      Pr{let b ← realExp XC GC E₀ (cs₀ L) sampC}[b = true] + TGame.badProbFrom ΓC BC D (pc L) (Ac) E₀ :=
    TGame.freeze_le_real_addFrom ΓC BC D (pc L) (Ac) E₀
  have h2 : TGame.badProbFrom ΓC BC D (pc L) (Ac) E₀ =
      Pr{let z ← V5z.MerkleTagged.realExpWS XfC GfC E₀ dfC sampC}[z.2.2.2.isSome = true] := by
    rw [TGame.badProbFrom_eq ΓC BC D (pc L) (Ac) E₀]
    unfold V5z.MerkleTagged.realExpWS
    rw [prEvent_bind_eq_tsum]
    refine tsum_congr fun ω ↦ congrArg _ ?_
    rw [flagRunFrom_flagged_eq ΓC BC D (pc L) ω (Ac) E₀, prEvent_map]
    rfl
  have h2' : Pr{let b ← realExp XfC GfC E₀ dfC sampC}[b = true] =
      Pr{let z ← V5z.MerkleTagged.realExpWS XfC GfC E₀ dfC sampC}[z.2.1 = true] := by
    unfold realExp V5z.MerkleTagged.realExpWS realRun
    rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_congr fun ω ↦ congrArg _ ?_
    rw [StateT.run'_eq, prEvent_map, prEvent_map]
  -- the Merkle hybrid
  letI := (TGame.freeze ΓC BC).toGame.decDS
  letI := (TGame.freeze ΓC BC).toGame.decDA
  have hM : CloseF (V5z.MerkleTagged.realExpWS XfC GfC E₀ dfC sampC) (V5z.MerkleTagged.hybExpWS XfC GfC E₀ dfC sampC)
      (εM L D E₀ (Q₁ + Q₂ + qpc L.n + qpo L.n)) := by
    exact V5z.MerkleTagged.real_close_hybWS XfC E₀ dfC sampC
      (@V5z.CutHist.FreezeView.histFamily _ _ _ _ _ _ (cutView L good rev D hn hsurj mid post (pc L))
        (TGame.freeze ΓC BC).toGame.decDS (TGame.freeze ΓC BC).toGame.decDA _)
      ((cutView L good rev D hn hsurj mid post (pc L)).hist_full Finset.univ fun ω ↦ Finset.mem_univ ω)
      rfl next_injective (2 ^ 1344) (by positivity) card_out_fibre GfC _
      (fun dg ↦ queryCost_cutG L mid post hmid hpost dg)
  have hMs := CloseF.symm hM
  -- the edge order
  have hE1 : CloseF (V5z.MerkleTagged.hybExpWS XfC GfC E₀ dfC sampC) (V5z.EdgeOrder.openExpWS XfC GfC E₀ dfC sampC)
      (V5z.EdgeOrder.εcoll L E₀.length) := hEO.hybWS ((TGame.freeze ΓC BC).toGame.data D (pc L)) D GfC E₀ dfC
  have hE2 : CloseF (V5z.EdgeOrder.openExpWS XfC GfC E₀ dfC sampC) (V5z.MerkleTagged.hybExpWS XfC GfC E₀ dfC sampC)
      (V5z.EdgeOrder.εcoll L E₀.length) := hEO.openWS ((TGame.freeze ΓC BC).toGame.data D (pc L)) D GfC E₀ dfC
  -- in the simulator's order
  have hOF : Pr{let z ← V5z.EdgeOrder.openExpWS XfC GfC E₀ dfC sampC}[z.2.1 = true] ≤
      Pr{let z ← (V5z.EdgeOrder.openExpW XC GC E₀ (cs₀ L) sampC)}[z.2 = true] +
        Pr{let z ← openFlagExp L good rev D mid post E₀}[TGame.Flagged ΓC z.2] :=
    (pr_openF L good rev D mid post E₀ (fun q ↦ q.1 = true)).trans_le
      ((tsum2_le _ _ _ _ _ fun ω ys ↦ freezeV_le_flagV ΓC BC D (pc L) ω (Wc L rev D ω ys) _ _ (· = true)).trans_eq
        (congrArg₂ (· + ·) (pr_open L good rev D mid post E₀).symm (pr_openFlag L good rev D mid post E₀).symm))
  have hOF' : Pr{let z ← (V5z.EdgeOrder.openExpW XC GC E₀ (cs₀ L) sampC)}[z.2 = true] ≤
      Pr{let z ← V5z.EdgeOrder.openExpWS XfC GfC E₀ dfC sampC}[z.2.1 = true] +
        Pr{let z ← openFlagExp L good rev D mid post E₀}[TGame.Flagged ΓC z.2] :=
    (pr_open L good rev D mid post E₀).trans_le
      ((tsum2_le _ _ _ _ _ fun ω ys ↦ flagV_le_freezeV ΓC BC D (pc L) ω (Wc L rev D ω ys) _ _ (· = true)).trans_eq
        (congrArg₂ (· + ·) (pr_openF L good rev D mid post E₀ (fun q ↦ q.1 = true)).symm
          (pr_openFlag L good rev D mid post E₀).symm))
  have hFr : Pr{let z ← V5z.EdgeOrder.openExpWS XfC GfC E₀ dfC sampC}[z.2.2.2.isSome = true] =
      Pr{let z ← openFlagExp L good rev D mid post E₀}[TGame.Flagged ΓC z.2] := by
    refine (pr_openF L good rev D mid post E₀ (fun q ↦ q.2.2.isSome = true)).trans
      (Eq.trans ?_ (pr_openFlag L good rev D mid post E₀).symm)
    refine tsum_congr fun ω ↦ congrArg _ (tsum_congr fun ys ↦ congrArg _ ?_)
    exact (flagV_bad_eq ΓC BC D (pc L) ω (Wc L rev D ω ys) _ _).symm
  -- the tests
  have tM1 := closeF_pr hM fun z ↦ z.2.1 = true
  have tM2 := closeF_pr hM fun z ↦ z.2.2.2.isSome = true
  have tM1' := closeF_pr hMs fun z ↦ z.2.1 = true
  have tE1 := closeF_pr hE1 fun z ↦ z.2.1 = true
  have tE2 := closeF_pr hE1 fun z ↦ z.2.2.2.isSome = true
  have tE1' := closeF_pr hE2 fun z ↦ z.2.1 = true
  -- the bad probability
  have hfr : TGame.badProbFrom ΓC BC D (pc L) (Ac) E₀ ≤
      εF + V5z.EdgeOrder.εcoll L E₀.length + εM L D E₀ (Q₁ + Q₂ + qpc L.n + qpo L.n) := by
    rw [h2]
    refine tM2.trans ?_
    rw [add_comm εF, add_assoc]
    gcongr
    refine tE2.trans ?_
    rw [hFr, add_comm]
    gcongr
  refine ⟨?_, ?_⟩
  · rw [hR]
    refine h1.trans ?_
    rw [h2']
    calc _ ≤ (Pr{let b ← V5z.StepWT.adaptHyb L false good rev D mid post E₀}[b = true] +
          Pr{let z ← openFlagExp L good rev D mid post E₀}[TGame.Flagged ΓC z.2] + V5z.EdgeOrder.εcoll L E₀.length +
            εM L D E₀ (Q₁ + Q₂ + qpc L.n + qpo L.n)) +
          (εF + V5z.EdgeOrder.εcoll L E₀.length + εM L D E₀ (Q₁ + Q₂ + qpc L.n + qpo L.n)) := by
          refine add_le_add (tM1.trans ?_) hfr
          gcongr
          refine tE1.trans ?_
          gcongr
          rw [← hO]
          exact hOF
      _ ≤ (Pr{let b ← V5z.StepWT.adaptHyb L false good rev D mid post E₀}[b = true] +
          εF + V5z.EdgeOrder.εcoll L E₀.length + εM L D E₀ (Q₁ + Q₂ + qpc L.n + qpo L.n)) +
          (εF + V5z.EdgeOrder.εcoll L E₀.length + εM L D E₀ (Q₁ + Q₂ + qpc L.n + qpo L.n)) := by gcongr
      _ = _ := by ring
  · rw [hR, ← hO]
    refine hOF'.trans ?_
    calc _ ≤ (Pr{let b ← realExp XC GC E₀ (cs₀ L) sampC}[b = true] +
          (εF + V5z.EdgeOrder.εcoll L E₀.length + εM L D E₀ (Q₁ + Q₂ + qpc L.n + qpo L.n)) +
            εM L D E₀ (Q₁ + Q₂ + qpc L.n + qpo L.n) + V5z.EdgeOrder.εcoll L E₀.length) + εF := by
          gcongr
          refine tE1'.trans ?_
          gcongr
          refine tM1'.trans ?_
          gcongr
          rw [← h2']
          exact h1'.trans (by gcongr)
      _ = _ := by ring

end

end V5z.CutChain

/-- info: 'V5z.CutChain.c0c1_of_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.CutChain.c0c1_of_runs
