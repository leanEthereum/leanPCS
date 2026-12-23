-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): the two bad continuations of `cutSwap_W`, `cutSwap_T` bounded
-- through the opening's coins; the bad set split as `PlainZkTable.BadSplit` (`badStar_split_W`, `_T`, the shares
-- `badStarFree_W`, `_T`, `pointBad_share`), the coins read off the run's edges as `PlainZkTable.coinsOf`
-- (`WhirView.pathCoins` of `openTrace`).
import ZK5End.AdaptCutMid
import PlainZkTable.BadSplit
import PlainZkTable.CoinsAltNum

/-!
# C1 ≈ C2: the bad continuations through the opening's coins

`cutSwap_W` (`cutSwap_T`) leaves, for `fake = false` (C1) and `fake = true` (C2), the probability that the opening of
a kept claim, after the simulated prefix `preOne L true D mid`, has a bad prefix of answers
(`badCont L fake good D (flagOpen L bad (qpo L.n))`). Both are bounded here through **the opening's coins**:

* **`simCoins L nq F w c claim t`**: the coins of the opening of `t` on the committed levels of `w`, over a function
  `F` (`WhirView.pathCoins` of `openTrace`: `z` the commitment's point, `λ`, the six lane challenges, the query
  positions), as `PlainZkTable.coinsAt`; **`coinsTest`**: the opening driven as `flagOpen` drives it, then the coins
  read off the final state's edges (`edgeF`, the own edges before the programmed ones) tested against a set of the
  claim's point.
* **`FlagBadStar L N2 bad nq Qp`** (the `hflag` of the static theorems, `PlainZkTable.badProb_split_W`, for the
  simulated opening): a run of the opening whose answers have a bad prefix ends with coins prefix-bad at the claim's
  data point (`BadProb.BadStar L p`). It is a property of the history predicate `bad` alone (the bad coins read so
  far), to be shown with its definition.
* **`prEvent_badCont_flag_le`**: `FlagCoins … B → Pr[flag] ≤ Pr[coins in B]`; **`flagCoins_W`**, `_T`:
  `FlagBadStar` gives `FlagCoins` at `B = BadStarG Free ∪ PointBad (lane coordinates of the point)`
  (`badStar_split_W`, `_T`); **`prEvent_badCont_or_le`**: the union bound on the coins' test.
* **The coins in the simulated world, with the claim chosen after the commitment** (`SimCoinsFree`,
  `SimCoinsPoint`, open): the opening's coins after `preOne L true D mid` (`mid` of at most `Q` calls, from `E₀` of
  at most `Qpre` edges) are in a fixed set `B` of share `β` with probability at most `(Q + 1) β + εC Q Qpre`, and the
  lane challenges are bad at the claim's point (`PointBad`, `18 / 2^192` at every point) with probability at most
  `(Q + 1) 18 / 2^192 + εP Q Qpre`. The factor `Q + 1` is Fiat–Shamir grinding (`mid` may run the claim's sponge up
  to `λ` for several claims before it picks one); these are the simulated-world forms of
  `PlainZkTable.CoinsAdaptE₀Statement`.
* **`prFlag_W_le`**, **`prFlag_T_le`**: each bad continuation is at most
  `(Q + 1) (10 / 2^128 + 18 / 2^192) + εC Q Qpre + εP Q Qpre ≤ (Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre`;
  **`cutSwap_W_closed`**, **`cutSwap_T_closed`**: C1 ≈ C2 within
  `2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre) + 3 · 2^-128 + εzW Qpre` (`εzT`), from `FrozenRel`, `FlagBadStar` and
  the two coin statements.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient5 V5zCore
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout)

/-! ### The opening's coins -/

/-- **The coins of the simulated opening** of the table `t` (on the commitment `c`, the claim, the committed levels
of `w`) over the function `F`: the commitment's point `w.z`, then `λ`, the lane challenges and the query positions of
the opening's path (`WhirView.pathCoins` of `openTrace`, `nq` positions). -/
def simCoins (nq : ℕ) (F : KeccakState → KeccakState) (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) :
    OpenCoins L.n 1 nq :=
  WhirView.pathCoins L.n nq w.z
    (WhirView.openTrace F nonceFuel ⟨height L.n, stackWordFast L.n logInvRate t, w.levels.toArray⟩ t c claim)

open Classical in
/-- **The coins' test** of one opening: the opening driven `Qp` calls (as `flagOpen`), then its coins read off the
final state's edges (`edgeF`, the own edges before the programmed ones) tested against `B` at the claim's point. -/
def coinsTest (nq : ℕ) (B : List E → OpenCoins L.n 1 nq → Prop) (Qp : ℕ) {σ : Type} (w : SimPre) (_ : σ)
    (c : Commitment) (claim : Claim) (t : Array K) : StateT SimState ProbComp Bool :=
  drv (nxtT L w c claim t) Qp [] >>= fun _ ↦ get >>= fun s ↦
    pure (decide (B claim.point (simCoins L nq (PlainZkTable.edgeF (s.1 ++ s.2)) w c claim t)))

/-- **A flagged opening ends with coins in `B`**: from any state, at a good claim of at most `L.n` coordinates on a
commitment to `w`'s root, a run of the opening whose answers have a bad prefix ends with coins (read off its final
edges) in `B` at the claim's point. -/
def FlagCoins (good : List E → Prop) (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (nq : ℕ)
    (B : List E → OpenCoins L.n 1 nq → Prop) (Qp : ℕ) : Prop :=
  ∀ (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) (s : SimState), c.root = w.root →
    good claim.point → claim.point.length ≤ L.n →
    ∀ z ∈ support ((drv (nxtT L w c claim t) Qp []).run s), anyBad (bad w c claim) z.1.2 →
      B claim.point (simCoins L nq (PlainZkTable.edgeF (z.2.1 ++ z.2.2)) w c claim t)

/-- **A flagged opening ends with prefix-bad coins** (`hflag` for the simulated opening): at a claim on a commitment to
`w`'s root whose point is the layout's point at a data point `p` meeting `N2`, a run of the opening whose answers
have a bad prefix ends with coins in `BadProb.BadStar L p`. -/
def FlagBadStar (N2 : (Fin L.dv → E) → Prop) (bad : SimPre → Commitment → Claim → List KeccakState → Prop)
    (nq Qp : ℕ) : Prop :=
  ∀ (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) (s : SimState) (p : Fin L.dv → E), c.root = w.root →
    N2 p → claim.point = List.ofFn (L.point p) →
    ∀ z ∈ support ((drv (nxtT L w c claim t) Qp []).run s), anyBad (bad w c claim) z.1.2 →
      PlainZkTable.BadProb.BadStar L p (simCoins L nq (PlainZkTable.edgeF (z.2.1 ++ z.2.2)) w c claim t)

/-! ### The bad continuations compared -/

/-- At a kept claim: the claim is on the commitment, good, of at most `L.n` coordinates. -/
theorem flagOf_false {σ : Type} (good : List E → Prop) (D : Fin L.dataDim → K) (r : Fin L.maskDim → K) (hd : Hd5)
    (com : Commitment) (st : σ) (c : Commitment) (claim : Claim)
    (hf : ¬ flagOf L good D (r, (hd, com), .inr (st, c, claim)) = true) :
    c = com ∧ good claim.point ∧ claim.point.length ≤ L.n := by
  classical
  simp only [flagOf, BadOne, BadOpen, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hf
  push Not at hf
  exact ⟨hf.1.1, hf.1.2.2, hf.2⟩

/-- **Bad continuations compared**: if at every kept claim one opening test is below the sum of two others, so are
the bad continuations after any prefix. -/
theorem prEvent_badCont_le_add (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (b b₁ b₂ : SimPre → σ → Commitment → Claim → Array K → StateT SimState ProbComp Bool)
    (h : ∀ (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (t : Array K) (s : SimState), c.root = w.root →
      good claim.point → claim.point.length ≤ L.n →
      Pr{let x ← (b w st c claim t).run' s}[x = true] ≤
        Pr{let x ← (b₁ w st c claim t).run' s}[x = true] + Pr{let x ← (b₂ w st c claim t).run' s}[x = true])
    (X : StateT SimState ProbComp (PreOut L σ)) (s₀ : SimState) :
    Pr{let x ← (X >>= badCont L fake good D b).run' s₀}[x = true] ≤
      Pr{let x ← (X >>= badCont L fake good D b₁).run' s₀}[x = true] +
        Pr{let x ← (X >>= badCont L fake good D b₂).run' s₀}[x = true] := by
  rw [run'_bind_eq, run'_bind_eq, run'_bind_eq, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum,
    ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p ↦ ?_
  rw [← mul_add]
  refine mul_le_mul' le_rfl ?_
  rcases p with ⟨⟨r, ⟨hd, com⟩, e⟩, s⟩
  by_cases hf : flagOf L good D (r, (hd, com), e) = true
  · simp [badCont, hf]
  · rcases hd with ⟨tree, table⟩ | ⟨μ, ys, levels, z⟩ <;> rcases e with b' | ⟨st, c, claim⟩
    · simp [badCont, hf]
    · simp [badCont, hf]
    · simp [badCont, hf]
    · obtain ⟨hc, hg, hl⟩ := flagOf_false L good D r _ com st c claim hf
      simp only [badCont, hf, Bool.false_eq_true, ite_false]
      exact h _ st c claim _ s (by rw [hc]) hg hl

/-- **Bad continuations compared**, one against one. -/
theorem prEvent_badCont_le (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (b b₁ : SimPre → σ → Commitment → Claim → Array K → StateT SimState ProbComp Bool)
    (h : ∀ (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (t : Array K) (s : SimState), c.root = w.root →
      good claim.point → claim.point.length ≤ L.n →
      Pr{let x ← (b w st c claim t).run' s}[x = true] ≤ Pr{let x ← (b₁ w st c claim t).run' s}[x = true])
    (X : StateT SimState ProbComp (PreOut L σ)) (s₀ : SimState) :
    Pr{let x ← (X >>= badCont L fake good D b).run' s₀}[x = true] ≤
      Pr{let x ← (X >>= badCont L fake good D b₁).run' s₀}[x = true] := by
  have e : Pr{let x ← (X >>= badCont L fake good D (fun _ _ _ _ _ ↦ (pure false :
      StateT SimState ProbComp Bool))).run' s₀}[x = true] = 0 := by
    rw [run'_bind_eq, prEvent_bind_eq_tsum]
    refine ENNReal.tsum_eq_zero.2 fun p ↦ ?_
    rcases p with ⟨⟨r, ⟨hd, com⟩, e⟩, s⟩
    by_cases hf : flagOf L good D (r, (hd, com), e) = true
    · simp [badCont, hf]
    · rcases hd with ⟨tree, table⟩ | ⟨μ, ys, levels, z⟩ <;> rcases e with b' | ⟨st, c, claim⟩ <;>
        simp [badCont, hf]
  have := prEvent_badCont_le_add L fake good D b b₁ (fun _ _ _ _ _ ↦ pure false)
    (fun w st c claim t s hc hg hl ↦ (h w st c claim t s hc hg hl).trans (by simp)) X s₀
  rwa [e, add_zero] at this

/-- **A flagged opening is below its coins' test**, given `FlagCoins`. -/
theorem prEvent_flagOpen_le (good : List E → Prop) (bad : SimPre → Commitment → Claim → List KeccakState → Prop)
    (nq : ℕ) (B : List E → OpenCoins L.n 1 nq → Prop) (Qp : ℕ) (hF : FlagCoins L good bad nq B Qp) {σ : Type}
    (w : SimPre) (st : σ) (c : Commitment) (claim : Claim) (t : Array K) (s : SimState) (hc : c.root = w.root)
    (hg : good claim.point) (hl : claim.point.length ≤ L.n) :
    Pr{let x ← (flagOpen L bad Qp w st c claim t).run' s}[x = true] ≤
      Pr{let x ← (coinsTest L nq B Qp w st c claim t).run' s}[x = true] := by
  classical
  unfold flagOpen coinsTest
  rw [run'_bind_eq, run'_bind_eq]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz ↦ ?_
  have hB := hF w c claim t s hc hg hl z hz
  simp only [flagEnd, StateT.run'_eq, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]
  exact prEvent_pure_mono fun h ↦ by simp only [decide_eq_true_eq] at h ⊢; exact hB h

/-- **The flag below the coins' test**, after any prefix. -/
theorem prEvent_badCont_flag_le (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (nq : ℕ) (B : List E → OpenCoins L.n 1 nq → Prop)
    (Qp : ℕ) (hF : FlagCoins L good bad nq B Qp) (X : StateT SimState ProbComp (PreOut L σ)) (s₀ : SimState) :
    Pr{let x ← (X >>= badCont L fake good D (flagOpen L bad Qp (σ := σ))).run' s₀}[x = true] ≤
      Pr{let x ← (X >>= badCont L fake good D (coinsTest L nq B Qp (σ := σ))).run' s₀}[x = true] :=
  prEvent_badCont_le L fake good D _ _
    (fun w st c claim t s hc hg hl ↦ prEvent_flagOpen_le L good bad nq B Qp hF w st c claim t s hc hg hl) X s₀

/-- **The union bound on the coins' test.** -/
theorem prEvent_badCont_or_le (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K) (nq : ℕ)
    (B₁ B₂ : List E → OpenCoins L.n 1 nq → Prop) (Qp : ℕ) (X : StateT SimState ProbComp (PreOut L σ))
    (s₀ : SimState) :
    Pr{let x ← (X >>= badCont L fake good D
        (coinsTest L nq (fun pt co ↦ B₁ pt co ∨ B₂ pt co) Qp (σ := σ))).run' s₀}[x = true] ≤
      Pr{let x ← (X >>= badCont L fake good D (coinsTest L nq B₁ Qp (σ := σ))).run' s₀}[x = true] +
        Pr{let x ← (X >>= badCont L fake good D (coinsTest L nq B₂ Qp (σ := σ))).run' s₀}[x = true] := by
  classical
  refine prEvent_badCont_le_add L fake good D _ _ _ (fun w st c claim t s _ _ _ ↦ ?_) X s₀
  unfold coinsTest
  rw [run'_bind_eq, run'_bind_eq, run'_bind_eq, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum,
    ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun z ↦ ?_
  rw [← mul_add]
  refine mul_le_mul' le_rfl ?_
  simp only [StateT.run'_eq, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, map_pure]
  rw [prEvent_pure_prop, prEvent_pure_prop, prEvent_pure_prop]
  split_ifs <;> simp_all

/-! ### The coins in the simulated world -/

open Classical in
/-- **The opening's coins in a fixed set, the claim chosen after the commitment, in the simulated world**: after
`preOne L true D mid` from `E₀` (at most `Qpre` edges), `mid` of at most `Q` calls, in either hybrid, the kept
claim's opening has coins in a set `B` of share `β` with probability at most `(Q + 1) β + εC Q Qpre` (Fiat–Shamir
grinding: `mid` may run the claim's sponge up to `λ` for several claims before it picks one). -/
def SimCoinsFree (nq : ℕ) (good : List E → Prop) (εC : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (fake : Bool) (D : Fin L.dataDim → K) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (Q Qpre : ℕ)
    (E₀ : Edges), E₀.length ≤ Qpre → (∀ c, QueryCostAtMost (mid c) permutationCallCost Q) →
    ∀ (B : OpenCoins L.n 1 nq → Prop) (β : ℝ≥0∞),
      ((Finset.univ.filter B).card : ℝ≥0∞) ≤ β * Fintype.card (OpenCoins L.n 1 nq) →
      Pr{let x ← (preOne L true D mid >>= badCont L fake good D
          (coinsTest L nq (fun _ co ↦ B co) (V5zCore.PlainZkTable.qpo L.n) (σ := σ))).run' (E₀, [])}[x = true] ≤
        (Q + 1) * β + εC Q Qpre

/-- **The lane challenges at the claim's point, in the simulated world**: after `preOne L true D mid` as in
`SimCoinsFree`, the kept claim's opening has lane challenges conjugate to the claim's lane coordinates
(`PointBad (Pof claim.point)`, `18 / 2^192` of the coins at every point) with probability at most
`(Q + 1) 18 / 2^192 + εP Q Qpre`. -/
def SimCoinsPoint (nq : ℕ) (good : List E → Prop) (Pof : List E → Fin 6 → E) (εP : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (fake : Bool) (D : Fin L.dataDim → K) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim))) (Q Qpre : ℕ)
    (E₀ : Edges), E₀.length ≤ Qpre → (∀ c, QueryCostAtMost (mid c) permutationCallCost Q) →
      Pr{let x ← (preOne L true D mid >>= badCont L fake good D
          (coinsTest L nq (fun pt co ↦ MaskBad.PointBad (Pof pt) co) (V5zCore.PlainZkTable.qpo L.n) (σ := σ))).run'
            (E₀, [])}[x = true] ≤
        (Q + 1) * (18 / 2 ^ 192) + εP Q Qpre

open Classical in
/-- **A bad continuation from the coins**: `FlagCoins` at `B₁ ∪ PointBad`, `B₁` of share `β`, and the two coin
statements bound the bad continuation by `(Q + 1) (β + 18 / 2^192) + εC Q Qpre + εP Q Qpre`. -/
theorem prFlag_le (fake : Bool) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (nq : ℕ) (B₁ : OpenCoins L.n 1 nq → Prop)
    (β : ℝ≥0∞) (hβ : ((Finset.univ.filter B₁).card : ℝ≥0∞) ≤ β * Fintype.card (OpenCoins L.n 1 nq))
    (Pof : List E → Fin 6 → E)
    (hF : FlagCoins L good bad nq (fun pt co ↦ B₁ co ∨ MaskBad.PointBad (Pof pt) co) (V5zCore.PlainZkTable.qpo L.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree L nq good εC) (hP : SimCoinsPoint L nq good Pof εP)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Pr{let b ← (preOne L true D mid >>= badCont L fake good D
        (flagOpen L bad (V5zCore.PlainZkTable.qpo L.n) (σ := σ))).run' (E₀, [])}[b = true] ≤
      (Q + 1) * (β + 18 / 2 ^ 192) + εC Q Qpre + εP Q Qpre := by
  refine (prEvent_badCont_flag_le L fake good D bad nq _ _ hF _ _).trans
    ((prEvent_badCont_or_le L fake good D nq _ _ _ _ _).trans ?_)
  calc _ ≤ ((Q + 1) * β + εC Q Qpre) + ((Q + 1) * (18 / 2 ^ 192) + εP Q Qpre) :=
        add_le_add (hC fake D mid Q Qpre E₀ hE hQ B₁ β hβ) (hP fake D mid Q Qpre E₀ hE hQ)
    _ = _ := by ring

/-! ### The deployed layouts -/

/-- **`W`'s claim point's lane coordinates**, read off the point (`MaskBad.wP` at `wShape1`). -/
def PofW (pt : List E) : Fin 6 → E := fun i ↦ pt.getD (MaskBad.wShape1.lane i) 0

/-- **`T`'s claim point's lane coordinates**, read off the point (`MaskBad.tP` at `tShape1`). -/
def PofT (pt : List E) : Fin 6 → E := fun i ↦ pt.getD (MaskBad.tShape1.lane i) 0

theorem getD_ofFn {n : ℕ} (f : Fin n → E) (i : Fin n) : (List.ofFn f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem PofW_ofFn (p : Fin wLayout.dv → E) : PofW (List.ofFn (wLayout.point p)) = MaskBad.wP MaskBad.wShape1 p := by
  funext i
  exact getD_ofFn (wLayout.point p) (MaskBad.wShape1.lane i)

theorem PofT_ofFn (p : Fin tLayout.dv → E) : PofT (List.ofFn (tLayout.point p)) = MaskBad.tP MaskBad.tShape1 p := by
  funext i
  exact getD_ofFn (tLayout.point p) (MaskBad.tShape1.lane i)

/-- `W`'s opening coins: `q0 26` positions. -/
abbrev nqW : ℕ := WhirView.q0 26

/-- `T`'s opening coins: `q0 28` positions. -/
abbrev nqT : ℕ := WhirView.q0 28

/-- **`W`'s bad set at the claim's point**: point-free prefix-bad coins, or bad lane challenges at the point. -/
def BW (pt : List E) (co : OpenCoins wLayout.n 1 nqW) : Prop :=
  PlainZkTable.BadSplit.BadStarG PlainZkTable.BadSplit.FreeW co ∨ MaskBad.PointBad (PofW pt) co

/-- **`T`'s bad set at the claim's point.** -/
def BT (pt : List E) (co : OpenCoins tLayout.n 1 nqT) : Prop :=
  PlainZkTable.BadSplit.BadStarG PlainZkTable.BadSplit.FreeT co ∨ MaskBad.PointBad (PofT pt) co

/-- **`FlagCoins` at `W`** from `FlagBadStar` (`badStar_split_W`). -/
theorem flagCoins_W (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (Qp : ℕ)
    (h : FlagBadStar wLayout PlainZkTable.N2W bad nqW Qp) : FlagCoins wLayout goodW bad nqW BW Qp := by
  intro w c claim t s hc hg _ z hz hb
  obtain ⟨p, hN, hpt⟩ := hg
  have hS := h w c claim t s p hc hN hpt z hz hb
  have hq : nqW + 1 < 2 ^ 8 := by rw [nqW, PlainZkTable.CoinsAlt.q0_26]; norm_num
  unfold BW
  rw [hpt, PofW_ofFn]
  exact PlainZkTable.BadSplit.badStar_split_W hq p hN _ hS

/-- **`FlagCoins` at `T`** from `FlagBadStar` (`badStar_split_T`). -/
theorem flagCoins_T (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (Qp : ℕ)
    (h : FlagBadStar tLayout PlainZkTable.N2T bad nqT Qp) : FlagCoins tLayout goodT bad nqT BT Qp := by
  intro w c claim t s hc hg _ z hz hb
  obtain ⟨p, hN, hpt⟩ := hg
  have hS := h w c claim t s p hc hN hpt z hz hb
  have hq : nqT + 1 < 2 ^ 8 := by rw [nqT, PlainZkTable.CoinsAlt.q0_28]; norm_num
  unfold BT
  rw [hpt, PofT_ofFn]
  exact PlainZkTable.BadSplit.badStar_split_T hq p hN _ hS

/-- `10 / 2^128 + 18 / 2^192 ≤ 2^-124`. -/
theorem free_add_point_le : (10 / 2 ^ 128 + 18 / 2 ^ 192 : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ 124)⁻¹ := by
  have e6 : (6 : ℝ≥0∞) / 2 ^ 128 = 6 * 2 ^ 64 / 2 ^ 192 := by
    rw [show (2 : ℝ≥0∞) ^ 192 = 2 ^ 128 * 2 ^ 64 by rw [← pow_add],
      ENNReal.mul_div_mul_right _ _ (by simp) (by simp)]
  have h1 : (18 / 2 ^ 192 : ℝ≥0∞) ≤ 6 / 2 ^ 128 := by
    rw [e6]
    exact ENNReal.div_le_div_right (by norm_num) _
  calc (10 / 2 ^ 128 + 18 / 2 ^ 192 : ℝ≥0∞) ≤ 10 / 2 ^ 128 + 6 / 2 ^ 128 := by gcongr
    _ = 16 / 2 ^ 128 := by rw [ENNReal.div_add_div_same]; norm_num
    _ = ((2 : ℝ≥0∞) ^ 124)⁻¹ := by
        rw [show (128 : ℕ) = 4 + 124 from rfl, pow_add, show (16 : ℝ≥0∞) = 2 ^ 4 * 1 by norm_num,
          ENNReal.mul_div_mul_left _ _ (by simp) (by simp), one_div]

/-- **`W`'s bad continuation**, either hybrid: at most `(Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre`. -/
theorem prFlag_W_le (fake : Bool) {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop)
    (hF : FlagBadStar wLayout PlainZkTable.N2W bad nqW (V5zCore.PlainZkTable.qpo wLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree wLayout nqW goodW εC) (hP : SimCoinsPoint wLayout nqW goodW PofW εP)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Pr{let b ← (preOne wLayout true D mid >>= badCont wLayout fake goodW D
        (flagOpen wLayout bad (V5zCore.PlainZkTable.qpo wLayout.n) (σ := σ))).run' (E₀, [])}[b = true] ≤
      (Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre := by
  have hβ := PlainZkTable.BadSplit.badStarFree_W (nq := nqW) (by rw [nqW, PlainZkTable.CoinsAlt.q0_26]; norm_num)
  refine (prFlag_le wLayout fake goodW D mid bad nqW _ (10 / 2 ^ 128) hβ PofW (flagCoins_W bad _ hF) hC hP Q Qpre
    E₀ hE hQ).trans ?_
  gcongr
  exact free_add_point_le

/-- **`T`'s bad continuation**, either hybrid: at most `(Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre`. -/
theorem prFlag_T_le (fake : Bool) {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop)
    (hF : FlagBadStar tLayout PlainZkTable.N2T bad nqT (V5zCore.PlainZkTable.qpo tLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree tLayout nqT goodT εC) (hP : SimCoinsPoint tLayout nqT goodT PofT εP)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Pr{let b ← (preOne tLayout true D mid >>= badCont tLayout fake goodT D
        (flagOpen tLayout bad (V5zCore.PlainZkTable.qpo tLayout.n) (σ := σ))).run' (E₀, [])}[b = true] ≤
      (Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre := by
  have hβ := PlainZkTable.BadSplit.badStarFree_T (nq := nqT) (by rw [nqT, PlainZkTable.CoinsAlt.q0_28]; norm_num)
  refine (prFlag_le tLayout fake goodT D mid bad nqT _ (10 / 2 ^ 128) hβ PofT (flagCoins_T bad _ hF) hC hP Q Qpre
    E₀ hE hQ).trans ?_
  gcongr
  exact free_add_point_le

theorem two_flags_le {x y a b : ℝ≥0∞} (hx : x ≤ a) (hy : y ≤ a) : x + y + b ≤ 2 * a + b := by
  rw [two_mul]; gcongr

/-- **C1 ≈ C2 at `W`, closed**: from `FrozenRel`, `FlagBadStar` and the two coin statements, within
`2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre) + 3 · 2^-128 + εzW Qpre`. -/
theorem cutSwap_W_closed (rev : RevF wLayout) {σ : Type} (D : Fin wLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (t₀ : Array K)
    (hR : FrozenRel wLayout goodW rev D bad t₀)
    (hF : FlagBadStar wLayout PlainZkTable.N2W bad nqW (V5zCore.PlainZkTable.qpo wLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree wLayout nqW goodW εC) (hP : SimCoinsPoint wLayout nqW goodW PofW εP)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Within (adaptHyb wLayout false goodW rev D mid post E₀) (adaptHyb wLayout true goodW rev D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)) := by
  have h := cutSwap_W rev D mid post bad t₀ hR E₀ Qpre hE
  have hb := two_flags_le (b := 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzW Qpre)
    (prFlag_W_le false D mid bad hF hC hP Q Qpre E₀ hE hQ) (prFlag_W_le true D mid bad hF hC hP Q Qpre E₀ hE hQ)
  exact ⟨h.1.trans (add_le_add le_rfl hb), h.2.trans (add_le_add le_rfl hb)⟩

/-- **C1 ≈ C2 at `T`, closed**: within `2 ((Q + 1) 2^-124 + εC Q Qpre + εP Q Qpre) + 3 · 2^-128 + εzT Qpre`. -/
theorem cutSwap_T_closed (rev : RevF tLayout) {σ : Type} (D : Fin tLayout.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
    (bad : SimPre → Commitment → Claim → List KeccakState → Prop) (t₀ : Array K)
    (hR : FrozenRel tLayout goodT rev D bad t₀)
    (hF : FlagBadStar tLayout PlainZkTable.N2T bad nqT (V5zCore.PlainZkTable.qpo tLayout.n))
    {εC εP : ℕ → ℕ → ℝ≥0∞} (hC : SimCoinsFree tLayout nqT goodT εC) (hP : SimCoinsPoint tLayout nqT goodT PofT εP)
    (Q Qpre : ℕ) (E₀ : Edges) (hE : E₀.length ≤ Qpre) (hQ : ∀ c, QueryCostAtMost (mid c) permutationCallCost Q) :
    Within (adaptHyb tLayout false goodT rev D mid post E₀) (adaptHyb tLayout true goodT rev D mid post E₀)
      (2 * ((Q + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC Q Qpre + εP Q Qpre) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)) := by
  have h := cutSwap_T rev D mid post bad t₀ hR E₀ Qpre hE
  have hb := two_flags_le (b := 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzT Qpre)
    (prFlag_T_le false D mid bad hF hC hP Q Qpre E₀ hE hQ) (prFlag_T_le true D mid bad hF hC hP Q Qpre E₀ hE hQ)
  exact ⟨h.1.trans (add_le_add le_rfl hb), h.2.trans (add_le_add le_rfl hb)⟩

end

end V5z.StepWT

/-- info: 'V5z.StepWT.prFlag_W_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prFlag_W_le

/-- info: 'V5z.StepWT.prFlag_T_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prFlag_T_le

/-- info: 'V5z.StepWT.cutSwap_W_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwap_W_closed

/-- info: 'V5z.StepWT.cutSwap_T_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.cutSwap_T_closed
