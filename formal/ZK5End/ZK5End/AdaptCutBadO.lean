-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): `AdaptCutBad`'s coin bounds at the bad histories `badO` of
-- `AdaptCutRel` (the set `FrozenRel` is proved at).

import ZK5End.AdaptCutBad
import ZK5End.AdaptCutRel

/-!
# C1 ≈ C2 at the bad histories `badO`: `cutSwapO_W_closed`, `cutSwapO_T_closed`

`cutSwapO_W` (`_T`) leaves the two flags of `badO L rev` (`¬ GoodO`: where the commitment's point has `Surj`, Lemma
2's shift `ShiftAt` or the opened rows `RowsAt` fail at the answers so far). With `rev` such that `RowsAt` always
holds (`goodO_iff_shift`; here its direction `←`, the hypothesis `GoodOOfShift`), a bad history has `Surj z` and no
Lemma 2 shift, so `FlagBadStar` for `badO` is **`ShiftBadStar`**: a run of the opening with `Surj z` whose answers
have a prefix with no shift ends with prefix-bad coins (`BadProb.BadStar L p`, the static work's `hflag`)
(`flagBadStar_badO`). Then `AdaptCutBad`'s `prFlag_W_le`, `prFlag_T_le` give

* **`cutSwapO_W_closed`**: C1 ≈ C2 at `W` within `2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre) + 3 · 2^-128 + εzW Qpre`;
* **`cutSwapO_T_closed`**: the same at `T` with `εzT Qpre`,

from `GoodOOfShift`, `ShiftBadStar` and the simulated-world coin statements `SimCoinsFree`, `SimCoinsPoint`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout)

/-- **The shifted histories are good** (the opened rows always kept by `rev`; the direction `←` of
`goodO_iff_shift`, all that is used). -/
def GoodOOfShift (rev : RevF L) : Prop :=
  ∀ (w : SimPre) (c : Commitment) (claim : Claim) (h : List KeccakState),
    (Surj L w.z → ShiftAt L w c claim h) → GoodO L rev w c claim h

/-- **A run with no shift at some prefix ends with prefix-bad coins** (`hflag` at `ShiftAt`): at a claim on a
commitment to `w`'s root, `Surj` at its point, the claim's point the layout's at a data point `p` meeting `N2`, a run
of the opening some prefix of whose answers has no Lemma 2 shift ends with coins in `BadProb.BadStar L p`. -/
def ShiftBadStar (N2 : (Fin L.dv → E) → Prop) (nq Qp : ℕ) : Prop :=
  ∀ (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) (s : SimState) (p : Fin L.dv → E), c.root = w.root →
    Surj L w.z → N2 p → claim.point = List.ofFn (L.point p) →
    ∀ z ∈ support ((drv (nxtT L w c claim t) Qp []).run s), (∃ j ≤ z.1.2.length, ¬ ShiftAt L w c claim (z.1.2.take j)) →
      PlainZkTable.BadProb.BadStar L p (simCoins L nq (PlainZkTable.edgeF (z.2.1 ++ z.2.2)) w c claim t)

/-- **`FlagBadStar` at `badO`** from `ShiftBadStar`, the good histories the shifted ones. -/
theorem flagBadStar_badO (rev : RevF L) (hiff : GoodOOfShift L rev) (N2 : (Fin L.dv → E) → Prop) (nq Qp : ℕ)
    (h : ShiftBadStar L N2 nq Qp) : FlagBadStar L N2 (badO L rev) nq Qp := by
  intro w c claim t s p hc hN hpt z hz hb
  obtain ⟨j, hj, hbj⟩ := hb
  have hg : ¬ (Surj L w.z → ShiftAt L w c claim (z.1.2.take j)) := fun h' ↦ hbj (hiff w c claim _ h')
  push Not at hg
  exact h w c claim t s p hc hg.1 hN hpt z hz ⟨j, hj, hg.2⟩

/-- **C1 ≈ C2 at `W`, closed**, at the bad histories `badO`: within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre) + 3 · 2^-128 + εzW Qpre`. -/
theorem cutSwapO_W_closed (rev : RevF wLayout) (hiff : GoodOOfShift wLayout rev)
    (hS : ShiftBadStar wLayout PlainZkTable.N2W nqW (V5zCore.PlainZkTable.qpo wLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree wLayout nqW goodW εC) (hP : SimCoinsPoint wLayout nqW goodW PofW εP)
    {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Within (adaptHyb wLayout false goodW rev D mid post E₀) (adaptHyb wLayout true goodW rev D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)) := by
  have hF := flagBadStar_badO wLayout rev hiff _ _ _ hS
  have h := cutSwapO_W rev D mid post E₀ Qpre hE
  have hb := two_flags_le (b := 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)
    (prFlag_W_le false D mid _ hF hC hP Q Qpre E₀ hE hQ) (prFlag_W_le true D mid _ hF hC hP Q Qpre E₀ hE hQ)
  exact ⟨h.1.trans (add_le_add le_rfl hb), h.2.trans (add_le_add le_rfl hb)⟩

/-- **C1 ≈ C2 at `T`, closed**, at the bad histories `badO`: within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre) + 3 · 2^-128 + εzT Qpre`. -/
theorem cutSwapO_T_closed (rev : RevF tLayout) (hiff : GoodOOfShift tLayout rev)
    (hS : ShiftBadStar tLayout PlainZkTable.N2T nqT (V5zCore.PlainZkTable.qpo tLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree tLayout nqT goodT εC) (hP : SimCoinsPoint tLayout nqT goodT PofT εP)
    {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Within (adaptHyb tLayout false goodT rev D mid post E₀) (adaptHyb tLayout true goodT rev D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)) := by
  have hF := flagBadStar_badO tLayout rev hiff _ _ _ hS
  have h := cutSwapO_T rev D mid post E₀ Qpre hE
  have hb := two_flags_le (b := 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)
    (prFlag_T_le false D mid _ hF hC hP Q Qpre E₀ hE hQ) (prFlag_T_le true D mid _ hF hC hP Q Qpre E₀ hE hQ)
  exact ⟨h.1.trans (add_le_add le_rfl hb), h.2.trans (add_le_add le_rfl hb)⟩

/-! ### A bad set with a commitment-only part (`badO ∨ badV ∨ badR`) -/

open Classical in
/-- **A test of the commitment alone** (e.g. its level-0 digests not pairwise distinct). -/
def wTest (X : SimPre → Prop) {σ : Type} (w : SimPre) (_ : σ) (_ : Commitment) (_ : Claim) (_ : Array K) :
    StateT SimState ProbComp Bool :=
  pure (decide (X w))

/-- **A commitment-only bad continuation** is at most the event on the simulated commitment `simCommitPre`. -/
theorem prEvent_badCont_wTest_le (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (X : SimPre → Prop)
    (s₀ : SimState) :
    Pr{let b ← (preOne L true D mid >>= badCont L fake good D (wTest X (σ := σ))).run' s₀}[b = true] ≤
      Pr{let ws ← (simCommitPre L.n).run s₀}[X ws.1] := by
  classical
  have e : ∀ (w : SimPre) (s₁ : SimState), ¬ X w →
      innerSum L (badCont L fake good D (wTest X (σ := σ))) D mid w s₁ = 0 := by
    intro w s₁ hX
    have hX' : ¬ X ⟨w.ys, w.levels, w.root, w.z⟩ := hX
    unfold innerSum fibSum
    refine Finset.sum_eq_zero fun o _ ↦ ENNReal.tsum_eq_zero.2 fun y ↦ ?_
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ mul_eq_zero_of_right _ ?_)
    rcases y with ⟨e, s⟩
    unfold badCont
    by_cases hf : flagOf L good D (preOut L w r o e) = true
    · rw [if_pos hf]
      simp
    · rw [if_neg hf]
      rcases e with b' | ⟨st, c, claim⟩
      · simp [preOut]
      · simp only [preOut, wTest]
        simp [hX']
  rw [prob_preOne_true, prEvent_eq_tsum_ite]
  refine ENNReal.tsum_le_tsum fun ws ↦ ?_
  by_cases hX : X ws.1
  · rw [if_pos hX]
    exact mul_le_of_le_one_right' (innerSum_le_one L _ D mid ws.1 ws.2)
  · rw [if_neg hX, e ws.1 ws.2 hX, mul_zero]

/-- **A flagged opening ends with prefix-bad coins or a bad commitment** (`FlagBadStar` up to the commitment-only
event `X`). -/
def FlagBadStarX (N2 : (Fin L.dv → E) → Prop) (bad : SimPre → Commitment → Claim → List KeccakState → Prop)
    (X : SimPre → Prop) (nq Qp : ℕ) : Prop :=
  ∀ (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) (s : SimState) (p : Fin L.dv → E), c.root = w.root →
    N2 p → claim.point = List.ofFn (L.point p) →
    ∀ z ∈ support ((drv (nxtT L w c claim t) Qp []).run s), anyBad (bad w c claim) z.1.2 →
      PlainZkTable.BadProb.BadStar L p (simCoins L nq (PlainZkTable.edgeF (z.2.1 ++ z.2.2)) w c claim t) ∨ X w

/-- **The flag below the coins' test plus the commitment's test.** -/
theorem prEvent_badCont_flagX_le (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (X : SimPre → Prop) (nq : ℕ)
    (B : List E → OpenCoins L.n 1 nq → Prop) (Qp : ℕ)
    (hF : ∀ (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) (s : SimState), c.root = w.root →
      good claim.point → claim.point.length ≤ L.n →
      ∀ z ∈ support ((drv (nxtT L w c claim t) Qp []).run s), anyBad (bad w c claim) z.1.2 →
        B claim.point (simCoins L nq (PlainZkTable.edgeF (z.2.1 ++ z.2.2)) w c claim t) ∨ X w)
    (Y : StateT SimState ProbComp (PreOut L σ)) (s₀ : SimState) :
    Pr{let x ← (Y >>= badCont L fake good D (flagOpen L bad Qp (σ := σ))).run' s₀}[x = true] ≤
      Pr{let x ← (Y >>= badCont L fake good D (coinsTest L nq B Qp (σ := σ))).run' s₀}[x = true] +
        Pr{let x ← (Y >>= badCont L fake good D (wTest X (σ := σ))).run' s₀}[x = true] := by
  classical
  refine prEvent_badCont_le_add L fake good D _ _ _ (fun w st c claim t s hc hg hl ↦ ?_) Y s₀
  by_cases hX : X w
  · calc _ ≤ (1 : ℝ≥0∞) := prEvent_le_one _
      _ ≤ _ := le_add_left (by simp [wTest, hX])
  · refine le_add_right ?_
    unfold flagOpen coinsTest
    rw [run'_bind_eq, run'_bind_eq]
    refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz ↦ ?_
    have hB := hF w c claim t s hc hg hl z hz
    simp only [flagEnd, StateT.run'_eq, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]
    exact prEvent_pure_mono fun h ↦ by
      simp only [decide_eq_true_eq] at h ⊢
      exact (hB h).resolve_right hX

/-- **`W`'s bad continuation with a commitment-only part**, either hybrid: at most
`(Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + εX`, `εX` the commitment-only event's bound on `simCommitPre`. -/
theorem prFlagX_W_le (fake : Bool) {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (X : SimPre → Prop)
    (hF : FlagBadStarX wLayout PlainZkTable.N2W bad X nqW (V5zCore.PlainZkTable.qpo wLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree wLayout nqW goodW εC) (hP : SimCoinsPoint wLayout nqW goodW PofW εP)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    {εX : ℝ≥0∞} (hX : Pr{let ws ← (simCommitPre wLayout.n).run (E₀, [])}[X ws.1] ≤ εX) :
    Pr{let b ← (preOne wLayout true D mid >>= badCont wLayout fake goodW D
        (flagOpen wLayout bad (V5zCore.PlainZkTable.qpo wLayout.n) (σ := σ))).run' (E₀, [])}[b = true] ≤
      (Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + εX := by
  classical
  have hq : nqW + 1 < 2 ^ 8 := by rw [nqW, PlainZkTable.CoinsAlt.q0_26]; norm_num
  refine (prEvent_badCont_flagX_le wLayout fake goodW D bad X nqW BW _ (fun w c claim t s hc hg _ z hz hb ↦ ?_)
    _ _).trans (add_le_add ?_ ((prEvent_badCont_wTest_le wLayout fake goodW D mid X _).trans hX))
  · obtain ⟨p, hN, hpt⟩ := hg
    rcases hF w c claim t s p hc hN hpt z hz hb with hS | hX'
    · left
      unfold BW
      rw [hpt, PofW_ofFn]
      exact PlainZkTable.BadSplit.badStar_split_W hq p hN _ hS
    · exact Or.inr hX'
  · have hβ := PlainZkTable.BadSplit.badStarFree_W (nq := nqW) hq
    refine (prEvent_badCont_or_le wLayout fake goodW D nqW _ _ _ _ _).trans ?_
    calc _ ≤ ((Q + 1) * (10 / 2 ^ 128) + εC Q Qpre) + ((Q + 1) * (18 / 2 ^ 192) + εP Q Qpre) :=
          add_le_add (hC fake D mid Q Qpre E₀ hE hQ _ _ hβ) (hP fake D mid Q Qpre E₀ hE hQ)
      _ = (Q + 1) * (10 / 2 ^ 128 + 18 / 2 ^ 192) + εC Q Qpre + εP Q Qpre := by ring
      _ ≤ _ := by gcongr; exact free_add_point_le

/-- **`T`'s bad continuation with a commitment-only part**, either hybrid. -/
theorem prFlagX_T_le (fake : Bool) {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (X : SimPre → Prop)
    (hF : FlagBadStarX tLayout PlainZkTable.N2T bad X nqT (V5zCore.PlainZkTable.qpo tLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree tLayout nqT goodT εC) (hP : SimCoinsPoint tLayout nqT goodT PofT εP)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    {εX : ℝ≥0∞} (hX : Pr{let ws ← (simCommitPre tLayout.n).run (E₀, [])}[X ws.1] ≤ εX) :
    Pr{let b ← (preOne tLayout true D mid >>= badCont tLayout fake goodT D
        (flagOpen tLayout bad (V5zCore.PlainZkTable.qpo tLayout.n) (σ := σ))).run' (E₀, [])}[b = true] ≤
      (Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + εX := by
  classical
  have hq : nqT + 1 < 2 ^ 8 := by rw [nqT, PlainZkTable.CoinsAlt.q0_28]; norm_num
  refine (prEvent_badCont_flagX_le tLayout fake goodT D bad X nqT BT _ (fun w c claim t s hc hg _ z hz hb ↦ ?_)
    _ _).trans (add_le_add ?_ ((prEvent_badCont_wTest_le tLayout fake goodT D mid X _).trans hX))
  · obtain ⟨p, hN, hpt⟩ := hg
    rcases hF w c claim t s p hc hN hpt z hz hb with hS | hX'
    · left
      unfold BT
      rw [hpt, PofT_ofFn]
      exact PlainZkTable.BadSplit.badStar_split_T hq p hN _ hS
    · exact Or.inr hX'
  · have hβ := PlainZkTable.BadSplit.badStarFree_T (nq := nqT) hq
    refine (prEvent_badCont_or_le tLayout fake goodT D nqT _ _ _ _ _).trans ?_
    calc _ ≤ ((Q + 1) * (10 / 2 ^ 128) + εC Q Qpre) + ((Q + 1) * (18 / 2 ^ 192) + εP Q Qpre) :=
          add_le_add (hC fake D mid Q Qpre E₀ hE hQ _ _ hβ) (hP fake D mid Q Qpre E₀ hE hQ)
      _ = (Q + 1) * (10 / 2 ^ 128 + 18 / 2 ^ 192) + εC Q Qpre + εP Q Qpre := by ring
      _ ≤ _ := by gcongr; exact free_add_point_le

/-- **C1 ≈ C2 at `W`, closed, for any bad set `bad` with `FrozenRel`** whose flagged runs end with prefix-bad coins
or a bad commitment (`X`, of probability at most `εX` on `simCommitPre`): within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + εX) + 3 · 2^-128 + εzW Qpre`. -/
theorem cutSwapX_W_closed (rev : RevF wLayout) {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (t₀ : Array K)
    (hR : FrozenRel wLayout goodW rev D bad t₀) (X : SimPre → Prop)
    (hF : FlagBadStarX wLayout PlainZkTable.N2W bad X nqW (V5zCore.PlainZkTable.qpo wLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree wLayout nqW goodW εC) (hP : SimCoinsPoint wLayout nqW goodW PofW εP)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    {εX : ℝ≥0∞} (hX : Pr{let ws ← (simCommitPre wLayout.n).run (E₀, [])}[X ws.1] ≤ εX) :
    Within (adaptHyb wLayout false goodW rev D mid post E₀) (adaptHyb wLayout true goodW rev D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + εX) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)) := by
  have h := cutSwap_W rev D mid post bad t₀ hR E₀ Qpre hE
  have hb := two_flags_le (b := 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)
    (prFlagX_W_le false D mid bad X hF hC hP Q Qpre E₀ hE hQ hX)
    (prFlagX_W_le true D mid bad X hF hC hP Q Qpre E₀ hE hQ hX)
  exact ⟨h.1.trans (add_le_add le_rfl hb), h.2.trans (add_le_add le_rfl hb)⟩

/-- **C1 ≈ C2 at `T`, closed, for any bad set with `FrozenRel`**: within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + εX) + 3 · 2^-128 + εzT Qpre`. -/
theorem cutSwapX_T_closed (rev : RevF tLayout) {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (t₀ : Array K)
    (hR : FrozenRel tLayout goodT rev D bad t₀) (X : SimPre → Prop)
    (hF : FlagBadStarX tLayout PlainZkTable.N2T bad X nqT (V5zCore.PlainZkTable.qpo tLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree tLayout nqT goodT εC) (hP : SimCoinsPoint tLayout nqT goodT PofT εP)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    {εX : ℝ≥0∞} (hX : Pr{let ws ← (simCommitPre tLayout.n).run (E₀, [])}[X ws.1] ≤ εX) :
    Within (adaptHyb tLayout false goodT rev D mid post E₀) (adaptHyb tLayout true goodT rev D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + εX) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)) := by
  have h := cutSwap_T rev D mid post bad t₀ hR E₀ Qpre hE
  have hb := two_flags_le (b := 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)
    (prFlagX_T_le false D mid bad X hF hC hP Q Qpre E₀ hE hQ hX)
    (prFlagX_T_le true D mid bad X hF hC hP Q Qpre E₀ hE hQ hX)
  exact ⟨h.1.trans (add_le_add le_rfl hb), h.2.trans (add_le_add le_rfl hb)⟩

end

end V5z.StepWT

/-- info: 'V5z.StepWT.cutSwapO_W_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapO_W_closed

/-- info: 'V5z.StepWT.cutSwapO_T_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapO_T_closed

/-- info: 'V5z.StepWT.cutSwapX_W_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapX_W_closed

/-- info: 'V5z.StepWT.cutSwapX_T_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapX_T_closed
