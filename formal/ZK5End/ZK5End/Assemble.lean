-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, the assembly): `CutCore`, `AdaptOne` and `StepT` at `W` and `T` from the hybrids
-- C0 ≈ C1 ≈ C2 ≈ C3, the leaf statements still open taken as hypotheses in their exact shapes.
import ZK5End.CutC0C1Open
import ZK5End.AdaptCutOodInv
import ZK5End.AdaptCutAll
import ZK5End.FlagStep
import ZK5End.StepWTEnd
import ZK5End.SimBridge
import ZK5End.SimCoinsRest
import ZK5End.CutGoodV
import ZK5End.AdaptCutBadR
import ZK5End.PostLam

/-!
# The single-table steps assembled (`cutCore_W`, `cutCore_T`, `adaptOne_W`, `adaptOne_T`, `stepT_final`)

For each table (`W` at `goodW`, `T` at `goodT`, `rev = revOpen`), `CutCore` is the chain

  C0 = `adaptCut L false` ≈ C1 = `adaptHyb L false` ≈ C2 = `adaptHyb L true` ≈ C3 = `adaptCut L true`:

* C0 ≈ C1: `CutChain.c0c1_W'` (`_T'`), within `4 εcoll L Qpre + 2 (Q + qpc n + qpo n) β + 2 εF`, `εF` the flagged
  cut game's flag in the simulator's order, bounded by **C1's flag of the bad histories `badC0`** (`FlagLeCut`,
  hypothesis `hFl`): `badV L (revOpen L)` (an unopened leaf may be seen) or `notDistinct0 L` (repeated level-0
  digests). C1's flag is bounded through the opening's coins (`prFlagX_W_le_I`), given the `badV` part of
  `FlagBadStarXI` (hypothesis `hV`, `GlueV`: the run's coins not prefix-bad, the commitment's point the opening's and
  the digests distinct give `GoodV` at every prefix), by `flagC0W εC εP Q Qpre = (Q + 1) 2^-124 + εC + εP + 2^-214 +
  εzW Qpre` (`2^-210`, `εzT` at `T`; the last term pays the size condition `Qpre < 2^192`).
* C1 ≈ C2: `cutSwapR_W_final` (`_T`), from `SimCoinsFree`, `SimCoinsPoint`.
* C2 ≈ C3: `c2c3_W` (`_T`).

`SimCoinsFree`, `SimCoinsPoint` come from `simCoinsFree_of`, `simCoinsPoint_of` with `simBridge_W` (`εB = 0`),
`preLam_W` and `postLam_W` (all proved). The error at `Q` calls and `Qpre` edges is folded into a function of
`Q + Qpre` by a supremum over the splits (`εcutW`), so `AdaptOne`'s `ε` does not depend on `Qpre`; `FlagStep` is
`FlagStep.flagStep_W` (`εFlag`). `StepT` follows by `stepT_of_adaptOne_goodT`.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open V5zCore.PlainZkTable (nLeaves qpc qpo)
open V5z.FlagStep (pE)
open V5z.StepWT
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.Assemble

noncomputable section

/-! ## The bad histories of C0 ≈ C1 -/

/-- **The bad histories of C0 ≈ C1's flag**: an unopened leaf may be seen (`badV` at `revOpen`), or the level-0
digests repeat (then `revOpen` need not show the opened rows). -/
def badC0 (L : V5zCore.Layout) (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState) : Prop :=
  badV L (revOpen L) w c claim h ∨ notDistinct0 L w

theorem anyBad_or {b : List KeccakState → Prop} {X : Prop} {h : List KeccakState}
    (hb : anyBad (fun h ↦ b h ∨ X) h) : anyBad b h ∨ X := by
  obtain ⟨j, hj, hb | hx⟩ := hb
  · exact Or.inl ⟨j, hj, hb⟩
  · exact Or.inr hx

/-- **The `badV` part of the flag's coins** (open: the run's coins not prefix-bad, the commitment's point the
opening's and the level-0 digests distinct give `GoodV` at every prefix of the opening's answers). -/
abbrev GlueV (L : V5zCore.Layout) (N2 : (Fin L.dv → E) → Prop) (nq : ℕ) : Prop :=
  FlagBadStarXI L N2 (badV L (revOpen L)) (notDistinct0 L) (OodAt L) nq (qpo L.n)

theorem flagBadStarXI_badC0 (L : V5zCore.Layout) {N2 : (Fin L.dv → E) → Prop} {nq : ℕ} (h : GlueV L N2 nq) :
    FlagBadStarXI L N2 (badC0 L) (notDistinct0 L) (OodAt L) nq (qpo L.n) := by
  intro w c claim t s p hc hN hpt hI z hz hb
  rcases anyBad_or (b := badV L (revOpen L) w c claim) (X := notDistinct0 L w) hb with hb | hx
  · exact h w c claim t s p hc hN hpt hI z hz hb
  · exact Or.inr hx

/-- **`FlagLeCut` at a layout** for every environment, at the bad histories `badC0`. -/
abbrev FlagLeCutAll (L : V5zCore.Layout) [SampleableType (Fin L.maskDim → K)] (good : List E → Prop) : Prop :=
  ∀ {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : Edges),
    V5z.CutChain.FlagLeCut L good (revOpen L) D mid post E₀ (badC0 L)

/-! ## The error terms -/

/-- **C1's flag at `W`**, `badC0`: `(Q + 1) 2^-124 + εC + εP + 2^-214 + εzW Qpre`. -/
def flagC0W (εC εP : ℕ → ℕ → ℝ≥0∞) (q qp : ℕ) : ℝ≥0∞ :=
  (q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC q qp + εP q qp + (2 ^ 214 : ℝ≥0∞)⁻¹ + εzW qp

/-- **C1's flag at `T`**, `badC0`: `(Q + 1) 2^-124 + εC + εP + 2^-210 + εzT Qpre`. -/
def flagC0T (εC εP : ℕ → ℕ → ℝ≥0∞) (q qp : ℕ) : ℝ≥0∞ :=
  (q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC q qp + εP q qp + (2 ^ 210 : ℝ≥0∞)⁻¹ + εzT qp

/-- **The chain's error at `W`**: `mid` of `q₁` calls, the environment of `q`, `qp` edges before. -/
def cutW (εC εP : ℕ → ℕ → ℝ≥0∞) (q₁ q qp : ℕ) : ℝ≥0∞ :=
  (4 * V5z.EdgeOrder.εcoll wLayout qp + 2 * ((q + qpc wLayout.n + qpo wLayout.n : ℕ) *
      hybBeta KeccakState (nLeaves wLayout) 3 pE (2 ^ 1344)) + 2 * flagC0W εC εP q₁ qp) +
    (2 * ((q₁ + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC q₁ qp + εP q₁ qp + (2 ^ 214 : ℝ≥0∞)⁻¹) +
      (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW qp)) +
    (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW qp)

/-- **The chain's error at `T`**. -/
def cutT (εC εP : ℕ → ℕ → ℝ≥0∞) (q₁ q qp : ℕ) : ℝ≥0∞ :=
  (4 * V5z.EdgeOrder.εcoll tLayout qp + 2 * ((q + qpc tLayout.n + qpo tLayout.n : ℕ) *
      hybBeta KeccakState (nLeaves tLayout) 3 pE (2 ^ 1344)) + 2 * flagC0T εC εP q₁ qp) +
    (2 * ((q₁ + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC q₁ qp + εP q₁ qp + (2 ^ 210 : ℝ≥0∞)⁻¹) +
      (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT qp)) +
    (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT qp)

/-- **`CutCore`'s error at `W`** as a function of `Q + Qpre`: the chain's error at the worst split. -/
def εcutW (εC εP : ℕ → ℕ → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
  ⨆ (q₁ : ℕ) (q : ℕ) (qp : ℕ) (_ : q₁ ≤ q ∧ q + qp ≤ N), cutW εC εP q₁ q qp

/-- **`CutCore`'s error at `T`** as a function of `Q + Qpre`. -/
def εcutT (εC εP : ℕ → ℕ → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
  ⨆ (q₁ : ℕ) (q : ℕ) (qp : ℕ) (_ : q₁ ≤ q ∧ q + qp ≤ N), cutT εC εP q₁ q qp

theorem cutW_le_εcutW (εC εP : ℕ → ℕ → ℝ≥0∞) {q₁ q qp N : ℕ} (h₁ : q₁ ≤ q) (h : q + qp ≤ N) :
    cutW εC εP q₁ q qp ≤ εcutW εC εP N :=
  le_iSup_of_le q₁ (le_iSup_of_le q (le_iSup_of_le qp (le_iSup_of_le ⟨h₁, h⟩ le_rfl)))

theorem cutT_le_εcutT (εC εP : ℕ → ℕ → ℝ≥0∞) {q₁ q qp N : ℕ} (h₁ : q₁ ≤ q) (h : q + qp ≤ N) :
    cutT εC εP q₁ q qp ≤ εcutT εC εP N :=
  le_iSup_of_le q₁ (le_iSup_of_le q (le_iSup_of_le qp (le_iSup_of_le ⟨h₁, h⟩ le_rfl)))

theorem le_add5 {a b c d e x : ℝ≥0∞} (h : x ≤ a ∨ x ≤ e) : x ≤ a + b + c + d + e := by
  rcases h with h | h
  · exact h.trans (le_add_right (le_add_right (le_add_right (le_add_right le_rfl))))
  · exact h.trans le_add_self

theorem one_le_flagC0W (εC εP : ℕ → ℕ → ℝ≥0∞) {q qp : ℕ} (h : ¬ (q < 2 ^ 124 ∧ qp < 2 ^ 192)) :
    1 ≤ flagC0W εC εP q qp := by
  unfold flagC0W
  refine le_add5 ?_
  rcases not_and_or.1 h with h | h
  · exact Or.inl (one_le_calls q (by omega))
  · exact Or.inr (one_le_εzW (by omega))

theorem one_le_flagC0T (εC εP : ℕ → ℕ → ℝ≥0∞) {q qp : ℕ} (h : ¬ (q < 2 ^ 124 ∧ qp < 2 ^ 192)) :
    1 ≤ flagC0T εC εP q qp := by
  unfold flagC0T
  refine le_add5 ?_
  rcases not_and_or.1 h with h | h
  · exact Or.inl (one_le_calls q (by omega))
  · exact Or.inr (one_le_εzT (by omega))

/-! ## C1's flag of `badC0` -/

/-- **C1's flag of `badC0` at `W`** is at most `flagC0W`. -/
theorem prFlagC0_W (hV : GlueV wLayout PlainZkTable.N2W nqW) {εC εP : ℕ → ℕ → ℝ≥0∞}
    (hC : SimCoinsFree wLayout nqW goodW εC) (hP : SimCoinsPoint wLayout nqW goodW PofW εP) {σ : Type}
    (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Pr{let b ← (preOne wLayout true D mid >>= badCont wLayout false goodW D
        (flagOpen wLayout (badC0 wLayout) (qpo wLayout.n) (σ := σ))).run' (E₀, [])}[b = true] ≤
      flagC0W εC εP Q Qpre := by
  by_cases hb : Q < 2 ^ 124 ∧ Qpre < 2 ^ 192
  · refine (prFlagX_W_le_I false D mid (badC0 wLayout) (notDistinct0 wLayout) (OodAt wLayout)
      (flagBadStarXI_badC0 wLayout hV) hC hP Q Qpre E₀ hE hQ (prNotDistinct0_W (E₀, []))
      (preInv_oodAt_W D mid Q Qpre E₀ hE hQ (calls_fit hb))).trans ?_
    unfold flagC0W
    exact le_self_add
  · exact prEvent_le_one.trans (one_le_flagC0W εC εP hb)

/-- **C1's flag of `badC0` at `T`** is at most `flagC0T`. -/
theorem prFlagC0_T (hV : GlueV tLayout PlainZkTable.N2T nqT) {εC εP : ℕ → ℕ → ℝ≥0∞}
    (hC : SimCoinsFree tLayout nqT goodT εC) (hP : SimCoinsPoint tLayout nqT goodT PofT εP) {σ : Type}
    (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Pr{let b ← (preOne tLayout true D mid >>= badCont tLayout false goodT D
        (flagOpen tLayout (badC0 tLayout) (qpo tLayout.n) (σ := σ))).run' (E₀, [])}[b = true] ≤
      flagC0T εC εP Q Qpre := by
  by_cases hb : Q < 2 ^ 124 ∧ Qpre < 2 ^ 192
  · refine (prFlagX_T_le_I false D mid (badC0 tLayout) (notDistinct0 tLayout) (OodAt tLayout)
      (flagBadStarXI_badC0 tLayout hV) hC hP Q Qpre E₀ hE hQ (prNotDistinct0_T (E₀, []))
      (preInv_oodAt_T D mid Q Qpre E₀ hE hQ (calls_fit hb))).trans ?_
    unfold flagC0T
    exact le_self_add
  · exact prEvent_le_one.trans (one_le_flagC0T εC εP hb)

/-! ## The coins' statements, proved -/

/-- `PostLam`'s error at `W` (`postLam_W`). -/
abbrev εpostW : ℕ → ℕ → ℝ≥0∞ := εpostL wLayout εGW

/-- `PostLam`'s error at `T` (`postLam_T`). -/
abbrev εpostT : ℕ → ℕ → ℝ≥0∞ := εpostL tLayout εGW

/-- `SimCoinsFree`'s error at `W`: `0 + εpre + εpost` (`simBridge_W`, `preLam_W`, `postLam_W`). -/
def εCW (Q Qpre : ℕ) : ℝ≥0∞ :=
  0 + (εz wLayout.n Qpre + εrootPre wLayout.n Qpre + εrest wLayout.n Q (Qpre + 2 ^ height wLayout.n + wLayout.n)) +
    εpostW Q Qpre

/-- `SimCoinsFree`'s error at `T`. -/
def εCT (Q Qpre : ℕ) : ℝ≥0∞ :=
  0 + (εz tLayout.n Qpre + εrootPre tLayout.n Qpre + εrest tLayout.n Q (Qpre + 2 ^ height tLayout.n + tLayout.n)) +
    εpostT Q Qpre

/-- `SimCoinsPoint`'s error at `W`: `0 + εpost`. -/
def εPW (Q Qpre : ℕ) : ℝ≥0∞ := 0 + εpostW Q Qpre

/-- `SimCoinsPoint`'s error at `T`. -/
def εPT (Q Qpre : ℕ) : ℝ≥0∞ := 0 + εpostT Q Qpre

theorem simCoinsFree_W : SimCoinsFree wLayout nqW goodW εCW :=
  simCoinsFree_of wLayout nqW goodW (simBridge_W nqW) (postLam_W nqW le_rfl) (preLam_W nqW goodW)

theorem simCoinsFree_T : SimCoinsFree tLayout nqT goodT εCT :=
  simCoinsFree_of tLayout nqT goodT (simBridge_T nqT) (postLam_T nqT le_rfl) (preLam_T nqT goodT)

theorem simCoinsPoint_W : SimCoinsPoint wLayout nqW goodW PofW εPW :=
  simCoinsPoint_of wLayout nqW goodW PofW (simBridge_W nqW) (postLam_W nqW le_rfl)

theorem simCoinsPoint_T : SimCoinsPoint tLayout nqT goodT PofT εPT :=
  simCoinsPoint_of tLayout nqT goodT PofT (simBridge_T nqT) (postLam_T nqT le_rfl)

/-! ## `CutCore`, `AdaptOne`, `StepT` -/

variable [SampleableType (Fin wLayout.maskDim → K)] [SampleableType (Fin tLayout.maskDim → K)] [Fintype Digest]

/-- **`CutCore` at `W`**: C0 ≈ C1 ≈ C2 ≈ C3. -/
theorem cutCore_W (hFl : FlagLeCutAll wLayout goodW) (hV : GlueV wLayout PlainZkTable.N2W nqW)
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree wLayout nqW goodW εC)
    (hP : SimCoinsPoint wLayout nqW goodW PofW εP) (Qpre : ℕ) :
    CutCore wLayout goodW (εcutW εC εP) Qpre := by
  intro σ E₀ D mid post Q₁ Q₂ Q hE hQ hmid hpost
  have h01 := V5z.CutChain.c0c1_W' D mid post E₀ Qpre hE hmid hpost (flagC0W εC εP Q₁ Qpre)
    ((hFl D mid post E₀).trans (prFlagC0_W hV hC hP D mid Q₁ Qpre E₀ hE hmid))
  have h12 := cutSwapR_W_final hC hP D mid post Q₁ Qpre E₀ hE hmid
  have h23 := c2c3_W D mid post E₀ Qpre hE
  refine Within.mono' ((h01.trans h12).trans h23) (le_trans ?_ (cutW_le_εcutW εC εP (q₁ := Q₁) (q := Q)
    (qp := Qpre) (by omega) le_rfl))
  unfold cutW
  gcongr
  omega

/-- **`CutCore` at `T`**: C0 ≈ C1 ≈ C2 ≈ C3. -/
theorem cutCore_T (hFl : FlagLeCutAll tLayout goodT) (hV : GlueV tLayout PlainZkTable.N2T nqT)
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree tLayout nqT goodT εC)
    (hP : SimCoinsPoint tLayout nqT goodT PofT εP) (Qpre : ℕ) :
    CutCore tLayout goodT (εcutT εC εP) Qpre := by
  intro σ E₀ D mid post Q₁ Q₂ Q hE hQ hmid hpost
  have h01 := V5z.CutChain.c0c1_T' D mid post E₀ Qpre hE hmid hpost (flagC0T εC εP Q₁ Qpre)
    ((hFl D mid post E₀).trans (prFlagC0_T hV hC hP D mid Q₁ Qpre E₀ hE hmid))
  have h12 := cutSwapR_T_final hC hP D mid post Q₁ Qpre E₀ hE hmid
  have h23 := c2c3_T D mid post E₀ Qpre hE
  refine Within.mono' ((h01.trans h12).trans h23) (le_trans ?_ (cutT_le_εcutT εC εP (q₁ := Q₁) (q := Q)
    (qp := Qpre) (by omega) le_rfl))
  unfold cutT
  gcongr
  omega

/-- **`AdaptOne`'s error at `W`**: the cut core's and `FlagStep`'s. -/
def εOneW (N : ℕ) : ℝ≥0∞ := εcutW εCW εPW N + V5z.FlagStep.εFlag wLayout N

/-- **`AdaptOne`'s error at `T`**. -/
def εOneT (N : ℕ) : ℝ≥0∞ := εcutT εCT εPT N + V5z.FlagStep.εFlag tLayout N

/-- **`AdaptOne` at `W`**, for every `Qpre`. -/
theorem adaptOne_W (hFl : FlagLeCutAll wLayout goodW) (hV : GlueV wLayout PlainZkTable.N2W nqW) (Qpre : ℕ) :
    AdaptOne wLayout goodW εOneW Qpre :=
  adaptOne_of_cut wLayout (cutCore_W hFl hV simCoinsFree_W simCoinsPoint_W Qpre)
    (V5z.FlagStep.flagStep_W goodW Qpre)

/-- **`AdaptOne` at `T`**, for every `Qpre`. -/
theorem adaptOne_T (hFl : FlagLeCutAll tLayout goodT) (hV : GlueV tLayout PlainZkTable.N2T nqT) (Qpre : ℕ) :
    AdaptOne tLayout goodT εOneT Qpre :=
  adaptOne_of_cut tLayout (cutCore_T hFl hV simCoinsFree_T simCoinsPoint_T Qpre)
    (V5z.FlagStep.flagStep_T goodT Qpre)

/-- **`StepT`**, given `WiringCheck5`: within `εOneT (4 Q + QrTW) + δT`. -/
theorem stepT_final (hW : C5.WiringCheck5) (hFl : FlagLeCutAll tLayout goodT)
    (hV : GlueV tLayout PlainZkTable.N2T nqT) :
    StepT fun Q ↦ εOneT (4 * Q + QrTW) + δT :=
  stepT_of_adaptOne_goodT hW (adaptOne_T hFl hV)

end

end V5z.Assemble

/-- info: 'V5z.Assemble.adaptOne_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Assemble.adaptOne_W

/-- info: 'V5z.Assemble.stepT_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Assemble.stepT_final
