-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): `AdaptCutBadO`'s and `AdaptCutBadR`'s closed forms with
-- `ShiftBadStar` replaced by the proved `ShiftBadStarO` and a statement of the prefix's states (`PreInv`).
import ZK5End.AdaptCutShift
import ZK5End.RevOpenBirthday

/-!
# C1 ≈ C2 at `revOpen` from `ShiftBadStarO`: `cutSwapR_W_ood`, `cutSwapR_T_ood`

`ShiftBadStar` (`AdaptCutBadO`) quantifies over every state `s` of the simulator; it holds only where the commitment's
point `w.z` is the opening's own out-of-domain point (`OodAt`, `AdaptCutShift`), which is what `ShiftBadStarO` proves.
The bad continuations are run after the prefix `preOne L true D mid` only, so it suffices that the prefix's reachable
states have `OodAt` (**`PreInv L (OodAt L) (preOne L true D mid) (E₀, [])`**: `w.z` was drawn from `w.root` through
the simulator's `π` by `simCommitPre`, and its edges stay).

* `prEvent_badCont_le_add_I`: `prEvent_badCont_le_add` with the hypothesis needed only at the prefix's reachable
  states where an invariant `I` holds;
* `FlagBadStarXI`, `prFlagX_W_le_I`, `_T_I`, `cutSwapX_W_closed_I`, `_T_I`: `AdaptCutBadO`'s `FlagBadStarX` chain under
  `I`;
* **`cutSwapR_W_ood`**, **`cutSwapR_T_ood`**: C1 ≈ C2 at `revOpen` within
  `2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + 2^-214) + 3 · 2^-128 + εzW Qpre` (`2^-210`, `εzT` at `T`), from
  `SimCoinsFree`, `SimCoinsPoint` and `PreInv … (OodAt …)`; no `ShiftBadStar` hypothesis.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout)

/-- **An invariant of the prefix's reachable states**: at every reachable output with a simulated commitment and a
claim on it (the claim's commitment of the same root), `I` of the mask-free commitment, the claim's commitment and the
state. -/
def PreInv {σ : Type} (I : SimPre → Commitment → SimState → Prop) (X : StateT SimState ProbComp (PreOut L σ))
    (s₀ : SimState) : Prop :=
  ∀ p ∈ support (X.run s₀), ∀ (μ : ℕ) (ys : Array (Array KeccakState)) (levels : List (Array Digest)) (z : List E)
    (st : σ) (c : Commitment) (claim : Claim), p.1.2.1.1 = Hd5.sim μ ys levels z → p.1.2.2 = .inr (st, c, claim) →
    c.root = p.1.2.1.2.root → I ⟨ys, levels, p.1.2.1.2.root, z⟩ c p.2

/-- **Bad continuations compared at the reachable states of an invariant.** -/
theorem prEvent_badCont_le_add_I (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (I : SimPre → Commitment → SimState → Prop)
    (b b₁ b₂ : SimPre → σ → Commitment → Claim → Array K → StateT SimState ProbComp Bool)
    (h : ∀ (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (t : Array K) (s : SimState), c.root = w.root →
      good claim.point → claim.point.length ≤ L.n → I w c s →
      Pr{let x ← (b w st c claim t).run' s}[x = true] ≤
        Pr{let x ← (b₁ w st c claim t).run' s}[x = true] + Pr{let x ← (b₂ w st c claim t).run' s}[x = true])
    (X : StateT SimState ProbComp (PreOut L σ)) (s₀ : SimState) (hX : PreInv L I X s₀) :
    Pr{let x ← (X >>= badCont L fake good D b).run' s₀}[x = true] ≤
      Pr{let x ← (X >>= badCont L fake good D b₁).run' s₀}[x = true] +
        Pr{let x ← (X >>= badCont L fake good D b₂).run' s₀}[x = true] := by
  rw [run'_bind_eq, run'_bind_eq, run'_bind_eq, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum,
    ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  rw [← mul_add]
  by_cases hp : p ∈ support (X.run s₀)
  swap
  · have h0 : Pr{let x ← X.run s₀}[x = p] = 0 :=
      (prEvent_eq_zero_iff _ _).2 fun y hy hyp ↦ hp (hyp ▸ hy)
    rw [h0, zero_mul, zero_mul]
  refine mul_le_mul' le_rfl ?_
  have hI := hX p hp
  rcases p with ⟨⟨r, ⟨hd, com⟩, e⟩, s⟩
  by_cases hf : flagOf L good D (r, (hd, com), e) = true
  · simp [badCont, hf]
  · rcases hd with ⟨tree, table⟩ | ⟨μ, ys, levels, z⟩ <;> rcases e with b' | ⟨st, c, claim⟩
    · simp [badCont, hf]
    · simp [badCont, hf]
    · simp [badCont, hf]
    · obtain ⟨hc, hg, hl⟩ := flagOf_false L good D r _ com st c claim hf
      simp only [badCont, hf, Bool.false_eq_true, ite_false]
      exact h _ st c claim _ s (by rw [hc]) hg hl (hI μ ys levels z st c claim rfl rfl (by rw [hc]))

/-- **`FlagBadStarX` at the states of an invariant.** -/
def FlagBadStarXI (N2 : (Fin L.dv → E) → Prop) (bad : SimPre → Commitment → Claim → List KeccakState → Prop)
    (X : SimPre → Prop) (I : SimPre → Commitment → SimState → Prop) (nq Qp : ℕ) : Prop :=
  ∀ (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) (s : SimState) (p : Fin L.dv → E), c.root = w.root →
    N2 p → claim.point = List.ofFn (L.point p) → I w c s →
    ∀ z ∈ support ((drv (nxtT L w c claim t) Qp []).run s), anyBad (bad w c claim) z.1.2 →
      PlainZkTable.BadProb.BadStar L p (simCoins L nq (PlainZkTable.edgeF (z.2.1 ++ z.2.2)) w c claim t) ∨ X w

/-- **The flag below the coins' test plus the commitment's test**, at the states of an invariant. -/
theorem prEvent_badCont_flagX_le_I (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (X : SimPre → Prop)
    (I : SimPre → Commitment → SimState → Prop) (nq : ℕ)
    (B : List E → OpenCoins L.n 1 nq → Prop) (Qp : ℕ)
    (hF : ∀ (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) (s : SimState), c.root = w.root →
      good claim.point → claim.point.length ≤ L.n → I w c s →
      ∀ z ∈ support ((drv (nxtT L w c claim t) Qp []).run s), anyBad (bad w c claim) z.1.2 →
        B claim.point (simCoins L nq (PlainZkTable.edgeF (z.2.1 ++ z.2.2)) w c claim t) ∨ X w)
    (Y : StateT SimState ProbComp (PreOut L σ)) (s₀ : SimState) (hY : PreInv L I Y s₀) :
    Pr{let x ← (Y >>= badCont L fake good D (flagOpen L bad Qp (σ := σ))).run' s₀}[x = true] ≤
      Pr{let x ← (Y >>= badCont L fake good D (coinsTest L nq B Qp (σ := σ))).run' s₀}[x = true] +
        Pr{let x ← (Y >>= badCont L fake good D (wTest X (σ := σ))).run' s₀}[x = true] := by
  classical
  refine prEvent_badCont_le_add_I L fake good D I _ _ _ (fun w st c claim t s hc hg hl hI ↦ ?_) Y s₀ hY
  by_cases hX : X w
  · calc _ ≤ (1 : ℝ≥0∞) := prEvent_le_one _
      _ ≤ _ := le_add_left (by simp [wTest, hX])
  · refine le_add_right ?_
    unfold flagOpen coinsTest
    rw [run'_bind_eq, run'_bind_eq]
    refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz ↦ ?_
    have hB := hF w c claim t s hc hg hl hI z hz
    simp only [flagEnd, StateT.run'_eq, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]
    exact prEvent_pure_mono fun h ↦ by
      simp only [decide_eq_true_eq] at h ⊢
      exact (hB h).resolve_right hX

/-- **`W`'s bad continuation with a commitment-only part**, at the states of an invariant. -/
theorem prFlagX_W_le_I (fake : Bool) {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (X : SimPre → Prop)
    (I : SimPre → Commitment → SimState → Prop)
    (hF : FlagBadStarXI wLayout PlainZkTable.N2W bad X I nqW (V5zCore.PlainZkTable.qpo wLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree wLayout nqW goodW εC) (hP : SimCoinsPoint wLayout nqW goodW PofW εP)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    {εX : ℝ≥0∞} (hX : Pr{let ws ← (simCommitPre wLayout.n).run (E₀, [])}[X ws.1] ≤ εX)
    (hI : PreInv wLayout I (preOne wLayout true D mid) (E₀, [])) :
    Pr{let b ← (preOne wLayout true D mid >>= badCont wLayout fake goodW D
        (flagOpen wLayout bad (V5zCore.PlainZkTable.qpo wLayout.n) (σ := σ))).run' (E₀, [])}[b = true] ≤
      (Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + εX := by
  classical
  have hq : nqW + 1 < 2 ^ 8 := by rw [nqW, PlainZkTable.CoinsAlt.q0_26]; norm_num
  refine (prEvent_badCont_flagX_le_I wLayout fake goodW D bad X I nqW BW _
    (fun w c claim t s hc hg _ hIs z hz hb ↦ ?_) _ _ hI).trans
    (add_le_add ?_ ((prEvent_badCont_wTest_le wLayout fake goodW D mid X _).trans hX))
  · obtain ⟨p, hN, hpt⟩ := hg
    rcases hF w c claim t s p hc hN hpt hIs z hz hb with hS | hX'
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

/-- **`T`'s bad continuation with a commitment-only part**, at the states of an invariant. -/
theorem prFlagX_T_le_I (fake : Bool) {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (X : SimPre → Prop)
    (I : SimPre → Commitment → SimState → Prop)
    (hF : FlagBadStarXI tLayout PlainZkTable.N2T bad X I nqT (V5zCore.PlainZkTable.qpo tLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree tLayout nqT goodT εC) (hP : SimCoinsPoint tLayout nqT goodT PofT εP)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    {εX : ℝ≥0∞} (hX : Pr{let ws ← (simCommitPre tLayout.n).run (E₀, [])}[X ws.1] ≤ εX)
    (hI : PreInv tLayout I (preOne tLayout true D mid) (E₀, [])) :
    Pr{let b ← (preOne tLayout true D mid >>= badCont tLayout fake goodT D
        (flagOpen tLayout bad (V5zCore.PlainZkTable.qpo tLayout.n) (σ := σ))).run' (E₀, [])}[b = true] ≤
      (Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + εX := by
  classical
  have hq : nqT + 1 < 2 ^ 8 := by rw [nqT, PlainZkTable.CoinsAlt.q0_28]; norm_num
  refine (prEvent_badCont_flagX_le_I tLayout fake goodT D bad X I nqT BT _
    (fun w c claim t s hc hg _ hIs z hz hb ↦ ?_) _ _ hI).trans
    (add_le_add ?_ ((prEvent_badCont_wTest_le tLayout fake goodT D mid X _).trans hX))
  · obtain ⟨p, hN, hpt⟩ := hg
    rcases hF w c claim t s p hc hN hpt hIs z hz hb with hS | hX'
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

/-- **`FlagBadStarXI` at `badRev` and `OodAt`**, from the proved `ShiftBadStarO`. -/
theorem flagBadStarXI_badRev (hadm : Whir.Admissible L.n logInvRate) {nq : ℕ} (hnq : WhirView.q0 L.n ≤ nq)
    (N2 : (Fin L.dv → E) → Prop) (Qp : ℕ) :
    FlagBadStarXI L N2 (badRev L) (notDistinct0 L) (OodAt L) nq Qp := by
  intro w c claim t s p hc hN hpt hI z hz hb
  obtain ⟨hs, hD | hsh⟩ := (anyBad_badRev L w c claim _).1 hb
  · exact Or.inr hD
  · exact Or.inl (shiftBadStarO L hadm hnq N2 Qp w c claim t s p hc hs hN hpt hI z hz hsh)

/-- **C1 ≈ C2 at `W`, the leaves the proof shows, from `ShiftBadStarO`**: within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + 2^-214) + 3 · 2^-128 + εzW Qpre`, given that the prefix's reachable states
have the commitment's point the opening's (`PreInv … (OodAt …)`). -/
theorem cutSwapR_W_ood
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree wLayout nqW goodW εC) (hP : SimCoinsPoint wLayout nqW goodW PofW εP)
    {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    (hO : PreInv wLayout (OodAt wLayout) (preOne wLayout true D mid) (E₀, [])) :
    Within (adaptHyb wLayout false goodW (revOpen wLayout) D mid post E₀)
      (adaptHyb wLayout true goodW (revOpen wLayout) D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + (2 ^ 214 : ℝ≥0∞)⁻¹) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)) := by
  have hF := flagBadStarXI_badRev wLayout adm_W' le_rfl PlainZkTable.N2W (V5zCore.PlainZkTable.qpo wLayout.n)
  have h := cutSwap_W (revOpen wLayout) D mid post (badRev wLayout) (zeroT wLayout)
    (frozenRel_revOpen wLayout (by rw [V5zCore.wLayout_n]; norm_num) goodW D _) E₀ Qpre hE
  have hb := two_flags_le (b := 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)
    (prFlagX_W_le_I false D mid _ _ _ hF hC hP Q Qpre E₀ hE hQ (prNotDistinct0_W (E₀, [])) hO)
    (prFlagX_W_le_I true D mid _ _ _ hF hC hP Q Qpre E₀ hE hQ (prNotDistinct0_W (E₀, [])) hO)
  exact ⟨h.1.trans (add_le_add le_rfl hb), h.2.trans (add_le_add le_rfl hb)⟩

/-- **C1 ≈ C2 at `T`, the leaves the proof shows, from `ShiftBadStarO`**: within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre + 2^-210) + 3 · 2^-128 + εzT Qpre`, given `PreInv … (OodAt …)`. -/
theorem cutSwapR_T_ood
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree tLayout nqT goodT εC) (hP : SimCoinsPoint tLayout nqT goodT PofT εP)
    {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q)
    (hO : PreInv tLayout (OodAt tLayout) (preOne tLayout true D mid) (E₀, [])) :
    Within (adaptHyb tLayout false goodT (revOpen tLayout) D mid post E₀)
      (adaptHyb tLayout true goodT (revOpen tLayout) D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre + (2 ^ 210 : ℝ≥0∞)⁻¹) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)) := by
  have hF := flagBadStarXI_badRev tLayout adm_T' le_rfl PlainZkTable.N2T (V5zCore.PlainZkTable.qpo tLayout.n)
  have h := cutSwap_T (revOpen tLayout) D mid post (badRev tLayout) (zeroT tLayout)
    (frozenRel_revOpen tLayout (by rw [V5zCore.tLayout_n]; norm_num) goodT D _) E₀ Qpre hE
  have hb := two_flags_le (b := 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)
    (prFlagX_T_le_I false D mid _ _ _ hF hC hP Q Qpre E₀ hE hQ (prNotDistinct0_T (E₀, [])) hO)
    (prFlagX_T_le_I true D mid _ _ _ hF hC hP Q Qpre E₀ hE hQ (prNotDistinct0_T (E₀, [])) hO)
  exact ⟨h.1.trans (add_le_add le_rfl hb), h.2.trans (add_le_add le_rfl hb)⟩

end

end V5z.StepWT

/-- info: 'V5z.StepWT.cutSwapR_W_ood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapR_W_ood

/-- info: 'V5z.StepWT.cutSwapR_T_ood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwapR_T_ood
