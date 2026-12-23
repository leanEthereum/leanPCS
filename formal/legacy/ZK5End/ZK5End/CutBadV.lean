-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1): `badV` below `BadStar`, the opening-only analogue of `PlainZkTable`'s
-- `pf_qfree` (`FlagProver.lean`, on `runA_congr` not strictly) and of `ProverFacts.reveal`.
import ZK5End.AdaptCutOod
import ZK5End.CutGoodV

/-!
# `badV` below the coins' bad set: `flagBadStarXI_badV`

At the run's coins (`simCoins … F … t`, `F` answering the run of `t`, the commitment's point the opening's,
`OodAt`) off `BadStar`, with distinct level-0 digests (`Distinct0`), every prefix of the run's answers is in
`GoodV` at `revOpen`. Every table's opening on the feed `W` of `F`'s answers to `t`'s run has the shape of `t`'s
(`WhirView.runFrom_shape`): `W.length` calls, then an output with a proof or none as `t`'s (`feed_out`), and with a
proof its first `q0 n` openings are the table's at `openQ` of the run's path (`WhirView.runFrom_reach0`).

* **Before the output** (or at an output with no proof): the moves depend on the table only through its view
  **without rows**: at the coins `withQ (simCoins …) Q'` for any `Q'` the same calls (`feed_qfree`,
  `WhirView.openF_corr_view` not strictly, level 0's rows reaching no call, `q0Ok_pcsOpening`). `¬ ScalarBad` gives,
  for each leaf `i`, `Q'` missing `i` with `Good (withQ … Q')`, hence (V5) at `i`.
* **At an output with a proof**: every table outputs a proof whose first openings are at the run's query positions,
  so `revOpen` of any table's output holds every leaf of `simCoins … .Q`; a leaf it does not reveal is off the
  queries, (V5) at it from `Good`, and the run's coins refine the classes (`view_cls`).

**`flagBadStarXI_badV`**, at `W` and `T`: **`flagBadStarXI_badV_W`**, **`flagBadStarXI_badV_T`**.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore
open V5zCore.PlainZkTable (head advance)

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

variable (L : V5zCore.Layout)

/-- Two runs with one feed state have the same head before their calls end. -/
theorem heads_eq {α : Type} (R R' : α × WhirView.FS) (k : ℕ) (hs : R.2 = R'.2) (hk : k < R.2.2.length) :
    (if h : k < R.2.2.length then (Sum.inl (R.2.2[k]) : KeccakState ⊕ α) else Sum.inr R.1) =
      (if h : k < R'.2.2.length then (Sum.inl (R'.2.2[k]) : KeccakState ⊕ α) else Sum.inr R'.1) := by
  obtain ⟨o, s⟩ := R
  obtain ⟨o', s'⟩ := R'
  dsimp only at hs hk ⊢
  subst hs
  simp only [hk, dite_true]

/-- **The opening on the feed of `F`'s answers to `t₀`'s run**, as the run of its second part. -/
theorem run_openC_feed (F : KeccakState → KeccakState) (w : SimPre) (c : Commitment) (claim : Claim)
    (t₀ a : Array K) :
    (simulateQ PlainZkTable.fimpl (openC L w c claim a)).run
        ((PlainZkTable.callsF F (openC L w c claim t₀)).map F, []) =
      ((((runFrom WhirView.fpop nonceFuel
          (verifyStackedOpening claim.point.length logInvRate
            (pcsStackClaims (PlainZkTable.valF F (preOC c claim (rootO L w))).2 c claim))
          (some (pcsOpeningScript claim.point.length a (PlainZkTable.valF F (preOC c claim (rootO L w))).2 c claim))
          (PlainZkTable.valF F (preOC c claim (rootO L w))).1 [treeO L w a]).run
          ((PlainZkTable.callsF F (restOC (treeO L w t₀) t₀ c claim
              (PlainZkTable.valF F (preOC c claim (rootO L w))))).map F,
            [] ++ PlainZkTable.callsF F (preOC c claim (rootO L w)))).1.map
          fun u ↦ (⟨(digestScalars (treeO L w a).root).1 :: (digestScalars (treeO L w a).root).2 :: u.1, u.2⟩ :
            Compile.Proof)),
        ((runFrom WhirView.fpop nonceFuel
          (verifyStackedOpening claim.point.length logInvRate
            (pcsStackClaims (PlainZkTable.valF F (preOC c claim (rootO L w))).2 c claim))
          (some (pcsOpeningScript claim.point.length a (PlainZkTable.valF F (preOC c claim (rootO L w))).2 c claim))
          (PlainZkTable.valF F (preOC c claim (rootO L w))).1 [treeO L w a]).run
          ((PlainZkTable.callsF F (restOC (treeO L w t₀) t₀ c claim
              (PlainZkTable.valF F (preOC c claim (rootO L w))))).map F,
            [] ++ PlainZkTable.callsF F (preOC c claim (rootO L w)))).2) := by
  rw [run_openC L F w c claim a t₀, simulateQ_restOC, StateT.run_map]
  rfl

/-- **Every table's path on the feed is `t₀`'s**, the path over `F`. -/
theorem trace_feed (F : KeccakState → KeccakState) (w : SimPre) (c : Commitment) (claim : Claim) (t₀ a : Array K) :
    WhirView.traceF nonceFuel
        (verifyStackedOpening claim.point.length logInvRate
          (pcsStackClaims (PlainZkTable.valF F (preOC c claim (rootO L w))).2 c claim))
        (some (pcsOpeningScript claim.point.length a (PlainZkTable.valF F (preOC c claim (rootO L w))).2 c claim))
        (PlainZkTable.valF F (preOC c claim (rootO L w))).1 [treeO L w a]
        ((PlainZkTable.callsF F (restOC (treeO L w t₀) t₀ c claim
            (PlainZkTable.valF F (preOC c claim (rootO L w))))).map F,
          [] ++ PlainZkTable.callsF F (preOC c claim (rootO L w))) =
      WhirView.openTrace F nonceFuel (treeO L w t₀) t₀ c claim := by
  obtain ⟨q₀, hq₀⟩ : ∃ q, PlainZkTable.valF F (preOC c claim (rootO L w)) = q := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R, PlainZkTable.callsF F (restOC (treeO L w t₀) t₀ c claim q₀) = R := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C, PlainZkTable.callsF F (preOC c claim (rootO L w)) = C := ⟨_, rfl⟩
  rw [hq₀, hR₀, hC₀]
  have hq : q₀ = (WhirView.openSponge F (rootO L w) c claim, WhirView.oodPoint F claim.point.length c) := by
    rw [← hq₀]; exact valF_preOC F c claim _
  have hs : WhirView.traceF nonceFuel
      (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
      (some (pcsOpeningScript claim.point.length a q₀.2 c claim)) q₀.1 [treeO L w a] (R₀.map F, [] ++ C₀) =
    WhirView.traceF nonceFuel
      (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
      (some (pcsOpeningScript claim.point.length t₀ q₀.2 c claim)) q₀.1 [treeO L w t₀] (R₀.map F, [] ++ C₀) :=
    (WhirView.runFrom_shape nonceFuel false _ _ _ _ q₀.1 q₀.1 [treeO L w a] [treeO L w t₀]
      (R₀.map F, [] ++ C₀) (R₀.map F, [] ++ C₀)
      (WhirView.ts_pcsOpening _ _ _ _ _ _ _) (WhirView.ss_pcsOpeningScript _ _ _ _ _ _ _ _ _) ⟨rfl, rfl⟩
      (by rw [List.length_singleton, List.length_singleton]) rfl).2.2.2
  rw [hs]
  have hcr : R₀ = PlainZkTable.callsF F (runFrom callS nonceFuel
        (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
        (some (pcsOpeningScript claim.point.length t₀ q₀.2 c claim)) q₀.1 [treeO L w t₀]) := by
    rw [← hR₀]; exact PlainZkTable.callsF_map F _ _
  have hb := trace_bridge F nonceFuel
    (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
    (some (pcsOpeningScript claim.point.length t₀ q₀.2 c claim)) q₀.1 [treeO L w t₀] [] ([] ++ C₀)
  rw [List.append_nil] at hb
  rw [hcr, hb, hq]
  simp only [WhirView.openTrace, WhirView.openProgram, WhirView.openScript, treeO_root]

/-- **The shape of every table's opening on the feed**: `W.length` calls, an output with a proof or none as `t₀`'s,
and with a proof its first `q0 n` openings at `openQ` of the run's path. -/
theorem feed_out (hadm : Whir.Admissible L.n logInvRate) (w : SimPre) (c : Commitment) (claim : Claim)
    (hn : claim.point.length = L.n) (F : KeccakState → KeccakState) (t₀ : Array K) (W : List KeccakState)
    (hW : (PlainZkTable.callsF F (openC L w c claim t₀)).map F = W) (τ₀ : List WhirView.TEv)
    (hτ₀ : WhirView.openTrace F nonceFuel (treeO L w t₀) t₀ c claim = τ₀) :
    (∀ a : Array K, ((simulateQ PlainZkTable.fimpl (openC L w c claim a)).run (W, [])).2.2.length = W.length) ∧
    (∀ a : Array K, ((simulateQ PlainZkTable.fimpl (openC L w c claim a)).run (W, [])).1.isNone =
      ((simulateQ PlainZkTable.fimpl (openC L w c claim t₀)).run (W, [])).1.isNone) ∧
    (∀ (a : Array K) (pr : Compile.Proof),
      ((simulateQ PlainZkTable.fimpl (openC L w c claim a)).run (W, [])).1 = some pr →
      (WhirView.openQ τ₀).length = WhirView.q0 L.n ∧
        ∃ rest, pr.openings = (WhirView.openQ τ₀).map (treeO L w a).opening ++ rest) := by
  subst hW hτ₀
  have h64 : L.n ≤ 64 := by have := hadm.2.1; simp only [Whir.maxLogStack] at this; omega
  have hadm' : Whir.Admissible claim.point.length logInvRate := by rw [hn]; exact hadm
  have h64' : claim.point.length ≤ 64 := by rw [hn]; exact h64
  obtain ⟨q₀, hq₀⟩ : ∃ q, PlainZkTable.valF F (preOC c claim (rootO L w)) = q := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s : WhirView.FS, ((PlainZkTable.callsF F (restOC (treeO L w t₀) t₀ c claim q₀)).map F,
      [] ++ PlainZkTable.callsF F (preOC c claim (rootO L w))) = s := ⟨_, rfl⟩
  have hR := fun a ↦ run_openC_feed L F w c claim t₀ a
  have htr := fun a ↦ trace_feed L F w c claim t₀ a
  simp only [hq₀, hs₀] at hR htr
  have hsh : ∀ a : Array K,
      ((runFrom WhirView.fpop nonceFuel
        (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
        (some (pcsOpeningScript claim.point.length a q₀.2 c claim)) q₀.1 [treeO L w a]).run s₀).1.isNone =
        ((runFrom WhirView.fpop nonceFuel
        (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
        (some (pcsOpeningScript claim.point.length t₀ q₀.2 c claim)) q₀.1 [treeO L w t₀]).run s₀).1.isNone ∧
      ((runFrom WhirView.fpop nonceFuel
        (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
        (some (pcsOpeningScript claim.point.length a q₀.2 c claim)) q₀.1 [treeO L w a]).run s₀).2.2.length =
        ((runFrom WhirView.fpop nonceFuel
        (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
        (some (pcsOpeningScript claim.point.length t₀ q₀.2 c claim)) q₀.1 [treeO L w t₀]).run s₀).2.2.length := by
    intro a
    obtain ⟨-, h2, h3, -⟩ := WhirView.runFrom_shape nonceFuel false
      (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
      (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
      (some (pcsOpeningScript claim.point.length a q₀.2 c claim))
      (some (pcsOpeningScript claim.point.length t₀ q₀.2 c claim)) q₀.1 q₀.1 [treeO L w a] [treeO L w t₀]
      s₀ s₀ (WhirView.ts_pcsOpening _ _ _ _ _ _ _) (WhirView.ss_pcsOpeningScript _ _ _ _ _ _ _ _ _) ⟨rfl, rfl⟩
      (by rw [List.length_singleton, List.length_singleton]) rfl
    exact ⟨h2, by omega⟩
  have hself : ((simulateQ PlainZkTable.fimpl (openC L w c claim t₀)).run
      ((PlainZkTable.callsF F (openC L w c claim t₀)).map F, [])).2.2 =
      PlainZkTable.callsF F (openC L w c claim t₀) := by
    have h := PlainZkTable.feed_bridge F (openC L w c claim t₀) [] []
    rw [List.append_nil] at h
    rw [h, List.nil_append]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a pr hpr ↦ ?_⟩
  · have e1 : ((simulateQ PlainZkTable.fimpl (openC L w c claim a)).run
        ((PlainZkTable.callsF F (openC L w c claim t₀)).map F, [])).2.2.length =
        ((simulateQ PlainZkTable.fimpl (openC L w c claim t₀)).run
        ((PlainZkTable.callsF F (openC L w c claim t₀)).map F, [])).2.2.length := by
      rw [hR a, hR t₀]
      exact (hsh a).2
    rw [e1, hself, List.length_map]
  · simp only [hR a, hR t₀, Option.isNone_map]
    exact (hsh a).1
  · simp only [hR a] at hpr
    obtain ⟨⟨str, ops⟩, h1, h2⟩ := WhirView.option_map_some hpr
    obtain ⟨hl, rest, hops⟩ := WhirView.runFrom_reach0 nonceFuel _ _ _ _ _ _ (treeO L w a)
      (WhirView.reach0_verifyStackedOpening _ _ hadm' h64') rfl str ops h1
    rw [htr a, hn] at hl
    rw [htr a] at hops
    refine ⟨hl, rest, ?_⟩
    rw [← h2]
    exact hops

/-- **Before the output, the moves read no rows**: at the run's coins with any query positions, two tables with one
view leave the same feed state (the same calls). -/
theorem feed_qfree (hadm : Whir.Admissible L.n logInvRate) {nq : ℕ} (w : SimPre) (c : Commitment) (claim : Claim)
    (hn : claim.point.length = L.n) (P : Fin L.n → E) (hP : List.ofFn P = claim.point)
    (F : KeccakState → KeccakState) (hood : WhirView.oodPoint F L.n c = w.z) (t₀ : Array K)
    (Q' : Fin nq → Fin (2 ^ (L.n - 5))) (t t' : Table L.n)
    (hv : view (PlainZkTable.BadProb.withQ (simCoins L nq F w c claim t₀) Q') P t =
      view (PlainZkTable.BadProb.withQ (simCoins L nq F w c claim t₀) Q') P t') :
    ((simulateQ PlainZkTable.fimpl (openC L w c claim t.toArray)).run
        ((PlainZkTable.callsF F (openC L w c claim t₀)).map F, [])).2 =
      ((simulateQ PlainZkTable.fimpl (openC L w c claim t'.toArray)).run
        ((PlainZkTable.callsF F (openC L w c claim t₀)).map F, [])).2 := by
  rw [run_openC_feed L F w c claim t₀ t.toArray, run_openC_feed L F w c claim t₀ t'.toArray]
  have htr := fun a ↦ trace_feed L F w c claim t₀ a
  obtain ⟨q₀, hq₀⟩ : ∃ q, PlainZkTable.valF F (preOC c claim (rootO L w)) = q := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s : WhirView.FS, ((PlainZkTable.callsF F (restOC (treeO L w t₀) t₀ c claim q₀)).map F,
      [] ++ PlainZkTable.callsF F (preOC c claim (rootO L w))) = s := ⟨_, rfl⟩
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ, WhirView.openTrace F nonceFuel (treeO L w t₀) t₀ c claim = τ := ⟨_, rfl⟩
  simp only [hq₀, hs₀, hτ₀] at htr ⊢
  have hq : q₀ = (WhirView.openSponge F (rootO L w) c claim, WhirView.oodPoint F claim.point.length c) := by
    rw [← hq₀]; exact valF_preOC F c claim _
  have hwz : w.z = WhirView.oodPoint F claim.point.length c := by rw [hn]; exact hood.symm
  have hco : simCoins L nq F w c claim t₀ = WhirView.pathCoins L.n nq w.z τ₀ := by rw [← hτ₀]; rfl
  rw [hco] at hv
  have hadm' : Whir.Admissible claim.point.length logInvRate := by rw [hn]; exact hadm
  have hαl : 6 ≤ (WhirView.openAlpha τ₀).length := by
    rw [← hτ₀]; exact WhirView.openAlpha_length F nonceFuel _ _ _ _ hadm'
  have hCorr : WhirView.CorrF nonceFuel false
      (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
      (some (pcsOpeningScript claim.point.length t.toArray q₀.2 c claim))
      (some (pcsOpeningScript claim.point.length t'.toArray q₀.2 c claim)) q₀.1 [treeO L w t.toArray]
      [treeO L w t'.toArray] s₀ := by
    refine WhirView.openF_corr_view nonceFuel false _ _ t t' q₀.2 c claim hn hadm q₀.1 _
      (PlainZkTable.BadProb.withQ (WhirView.pathCoins L.n nq w.z τ₀) Q') P hP ?_ ?_ ?_
      (congrArg View.rounds hv) (congrArg View.f₁ hv) (fun h ↦ by cases h)
      (fun _ ↦ WhirView.q0Ok_pcsOpening _ _ _ _ _ _)
    · rw [hq]
      show List.ofFn (fun i : Fin L.n ↦ w.z.getD i 0) = _
      rw [hwz]
      exact ofFn_getD_eq L.n _ (by rw [WhirView.length_oodPoint, hn])
    · rw [htr]
      rfl
    · rw [htr]
      refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
      simp only [List.length_ofFn] at h₁
      simp only [List.getElem_ofFn, PlainZkTable.BadProb.withQ, WhirView.pathCoins, List.getElem_take,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (WhirView.openAlpha τ₀).length by omega),
        Option.getD_some]
  exact (WhirView.runFrom_corrF nonceFuel false _ _ _ _ _ _ _ hCorr).1

/-- The move after `W.take k` on the feed `W`, from the run on the feed. -/
theorem nxtT_feed (w : SimPre) (c : Commitment) (claim : Claim) (a : Array K) (W : List KeccakState) (k : ℕ)
    (hk : k ≤ W.length) :
    nxtT L w c claim a (W.take k) =
      if h : ([] : List KeccakState).length + k <
          ((simulateQ PlainZkTable.fimpl (openC L w c claim a)).run (W, [])).2.2.length then
        .inl (((simulateQ PlainZkTable.fimpl (openC L w c claim a)).run (W, [])).2.2[([] : List KeccakState).length + k])
      else .inr ((simulateQ PlainZkTable.fimpl (openC L w c claim a)).run (W, [])).1 :=
  PlainZkTable.head_advance_run (openC L w c claim a) W [] k hk

/-- **Off `BadStar`, with distinct level-0 digests, every prefix of the run hides the unrevealed leaves**
(`GoodV` at `revOpen`), the commitment's point the opening's (`OodAt`): `FlagBadStarXI` at `badV`, for every
admissible layout, `q0 n` query positions. -/
theorem flagBadStarXI_badV (hadm : Whir.Admissible L.n logInvRate) (N2 : (Fin L.dv → E) → Prop) (Qp : ℕ) :
    FlagBadStarXI L N2 (badV L (revOpen L)) (notDistinct0 L) (OodAt L) (WhirView.q0 L.n) Qp := by
  classical
  intro w c claim t s p _ _ hpt hood z hz hb
  by_cases hD : Distinct0 (treeH L) w.levels.toArray
  swap
  · exact Or.inr hD
  refine Or.inl (Classical.byContradiction fun hB ↦ ?_)
  obtain ⟨j, hj, hbj⟩ := hb
  have hbj' : ¬ GoodV L (revOpen L) w c claim (z.1.2.take j) := hbj
  refine hbj' ?_
  obtain ⟨-, hm, hc⟩ := drv_support (nxtT L w c claim t) Qp [] s z hz
  set F := PlainZkTable.edgeF (z.2.1 ++ z.2.2)
  have hF : ∀ x y, forwardLookup (z.2.1 ++ z.2.2) x = some y → F x = y := fun x y h ↦ by
    simp [F, PlainZkTable.edgeF, h]
  have hood' := hood F fun x y h ↦ hF x y (hm x y h)
  have hC : ∀ j (hj : j < z.1.2.length), ∃ x, nxtT L w c claim t (z.1.2.take j) = .inl x ∧ F x = z.1.2[j] := by
    intro j hj
    obtain ⟨x, hx, hl⟩ := hc j hj (Nat.zero_le _)
    exact ⟨x, hx, hF _ _ hl⟩
  have hG : PlainZkTable.BadProb.Good L p (simCoins L (WhirView.q0 L.n) F w c claim t) :=
    Classical.byContradiction fun h ↦ hB (Or.inl h)
  have hS : ¬ PlainZkTable.BadProb.ScalarBad L p (simCoins L (WhirView.q0 L.n) F w c claim t) :=
    fun h ↦ hB (Or.inr h)
  have hn : claim.point.length = L.n := by rw [hpt, List.length_ofFn]
  have hzl : w.z.length = L.n := by rw [← hood', WhirView.length_oodPoint]
  have h64 : L.n ≤ 64 := by have := hadm.2.1; simp only [Whir.maxLogStack] at this; omega
  have h6 : 6 ≤ L.n := by have := hadm.1; simp only [Whir.minLogStack] at this; omega
  have he : height L.n = L.n - 5 := by simp only [height, PcsQuotient.laneFold, logInvRate]; omega
  obtain ⟨hle, hys⟩ := PlainZkTable.calls_prefix F (openC L w c claim t) z.1.2 hC
  obtain ⟨W, hW⟩ : ∃ W, (PlainZkTable.callsF F (openC L w c claim t)).map F = W := ⟨_, rfl⟩
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ, WhirView.openTrace F nonceFuel (treeO L w t) t c claim = τ := ⟨_, rfl⟩
  rw [hW] at hys
  have hlW : z.1.2.length ≤ W.length := by rw [← hW, List.length_map]; exact hle
  have hjW : j ≤ W.length := hj.trans hlW
  have hh : z.1.2.take j = W.take j := by rw [hys, List.take_take, min_eq_left hj]
  obtain ⟨hlen, hnone, hopen⟩ := feed_out L hadm w c claim hn F t W hW τ₀ hτ₀
  have hout : ∀ a : Array K, nxtT L w c claim a W =
      .inr ((simulateQ PlainZkTable.fimpl (openC L w c claim a)).run (W, [])).1 := by
    intro a
    have e := nxtT_feed L w c claim a W W.length le_rfl
    rw [List.take_length] at e
    rw [e]
    simp [hlen a]
  rw [hh]
  intro u i hi
  by_cases hpr : j = W.length ∧
      ∃ pr, ((simulateQ PlainZkTable.fimpl (openC L w c claim t)).run (W, [])).1 = some pr
  · -- an output with a proof: the run's coins
    obtain ⟨hjW', pr, hpr⟩ := hpr
    obtain ⟨pru, hpru⟩ : ∃ pru,
        ((simulateQ PlainZkTable.fimpl (openC L w c claim u.toArray)).run (W, [])).1 = some pru := by
      have h := hnone u.toArray
      rw [hpr] at h
      rcases e : ((simulateQ PlainZkTable.fimpl (openC L w c claim u.toArray)).run (W, [])).1 with _ | pru
      · rw [e] at h; simp at h
      · exact ⟨pru, rfl⟩
    obtain ⟨hl, rest, hops⟩ := hopen u.toArray pru hpru
    rw [hjW', List.take_length, hout u.toArray, hpru] at hi
    refine ⟨p, 1, WhirView.q0 L.n, simCoins L (WhirView.q0 L.n) F w c claim t,
      hG.2 ⟨i.val, i.isLt⟩ fun j' hj' ↦ hi ?_, fun t₁ t₂ hv ↦ ?_⟩
    · have hjl : j'.val < (WhirView.openQ τ₀).length := by rw [hl]; exact j'.isLt
      have hq0 : (WhirView.openQ (WhirView.openTrace F nonceFuel (treeO L w t) t c claim)).getD j'.val 0 %
          2 ^ (L.n - 5) = i.val := congrArg Fin.val hj'
      rw [hτ₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some] at hq0
      show i ∈ revOpen L w.levels.toArray (c, claim) (some pru)
      have hcond : Whir.Admissible claim.point.length logInvRate ∧ claim.point.length ≤ 64 :=
        ⟨by rw [hn]; exact hadm, by rw [hn]; exact h64⟩
      simp only [revOpen]
      rw [if_pos hcond]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (treeO L w u.toArray).opening (WhirView.openQ τ₀)[j'.val], ?_, ?_⟩
      · rw [hops, hn, List.take_left' (by rw [List.length_map, hl])]
        exact List.mem_map.2 ⟨_, List.getElem_mem hjl, rfl⟩
      · show pathAt (height L.n) w.levels.toArray ((WhirView.openQ τ₀)[j'.val] % 2 ^ height L.n) =
          pathAt (height L.n) w.levels.toArray i.val
        rw [he, hq0]
    · obtain ⟨h1, h2⟩ := view_cls L hadm le_rfl p w c claim hpt F hood' t z.1.2 hC j hj t₁ t₂ hv
      rw [hh] at h2
      have e : clsV L w c claim (W.take j) t₁ = clsV L w c claim (W.take j) t₂ := by
        unfold clsV
        rw [h1, h2]
      rw [e]
  · -- before the output, or an output with no proof: coins with query positions missing `i`
    obtain ⟨Q', hQ', hGQ⟩ : ∃ Q' : Fin (WhirView.q0 L.n) → Fin (2 ^ (L.n - 5)), (∀ j, Q' j ≠ ⟨i.val, i.isLt⟩) ∧
        PlainZkTable.BadProb.Good L p
          (PlainZkTable.BadProb.withQ (simCoins L (WhirView.q0 L.n) F w c claim t) Q') := by
      by_contra hne
      exact hS ⟨⟨i.val, i.isLt⟩, fun Q hQ hg ↦ hne ⟨Q, hQ, hg⟩⟩
    refine ⟨p, 1, WhirView.q0 L.n, PlainZkTable.BadProb.withQ (simCoins L (WhirView.q0 L.n) F w c claim t) Q',
      hGQ.2 ⟨i.val, i.isLt⟩ hQ', fun t₁ t₂ hv ↦ ?_⟩
    have hst := feed_qfree L hadm w c claim hn (L.point p) hpt.symm F hood' t Q' t₁ t₂ hv
    rw [hW] at hst
    have e : clsV L w c claim (W.take j) t₁ = clsV L w c claim (W.take j) t₂ := by
      unfold clsV
      refine Prod.ext ?_ ?_
      · have ha := congrArg (fun v ↦ v.answers 0) hv
        simp only [view] at ha
        have hz0 : (PlainZkTable.BadProb.withQ (simCoins L (WhirView.q0 L.n) F w c claim t) Q').z 0 =
            fun i : Fin L.n ↦ w.z.getD i 0 := rfl
        rw [hz0] at ha
        show tableEval t₁.toArray w.z = tableEval t₂.toArray w.z
        rw [PlainZkTable.tableEval_eq_eval _ w.z hzl, PlainZkTable.tableEval_eq_eval _ w.z hzl]
        exact ha
      · show clsO L w c claim t₁.toArray (W.take j) = clsO L w c claim t₂.toArray (W.take j)
        unfold clsO
        refine movesAlong_congr _ _ _ fun k hk ↦ ?_
        have hkj : k ≤ j := by rw [List.length_take] at hk; omega
        rw [List.take_take, min_eq_left hkj]
        rcases Nat.lt_or_ge k W.length with hlt | hge
        · rw [nxtT_feed L w c claim _ W k hlt.le, nxtT_feed L w c claim _ W k hlt.le]
          exact heads_eq _ _ _ hst (by rw [hlen]; simpa using hlt)
        · have hkW : k = W.length := le_antisymm (hkj.trans hjW) hge
          have hjW' : j = W.length := le_antisymm hjW (hkW ▸ hkj)
          rw [hkW, List.take_length, hout, hout]
          have h0 : ((simulateQ PlainZkTable.fimpl (openC L w c claim t)).run (W, [])).1 = none := by
            rcases e : ((simulateQ PlainZkTable.fimpl (openC L w c claim t)).run (W, [])).1 with _ | pr
            · rfl
            · exact (hpr ⟨hjW', pr, e⟩).elim
          have hn0 : ∀ a : Array K, ((simulateQ PlainZkTable.fimpl (openC L w c claim a)).run (W, [])).1 = none :=
            fun a ↦ Option.isNone_iff_eq_none.1 (by rw [hnone a, h0]; rfl)
          rw [hn0, hn0]
    rw [e]

/-- **`FlagBadStarXI` at `badV` at `W`.** -/
theorem flagBadStarXI_badV_W :
    FlagBadStarXI wLayout PlainZkTable.N2W (badV wLayout (revOpen wLayout)) (notDistinct0 wLayout)
      (OodAt wLayout) nqW (V5zCore.PlainZkTable.qpo wLayout.n) :=
  flagBadStarXI_badV wLayout adm_W' _ _

/-- **`FlagBadStarXI` at `badV` at `T`.** -/
theorem flagBadStarXI_badV_T :
    FlagBadStarXI tLayout PlainZkTable.N2T (badV tLayout (revOpen tLayout)) (notDistinct0 tLayout)
      (OodAt tLayout) nqT (V5zCore.PlainZkTable.qpo tLayout.n) :=
  flagBadStarXI_badV tLayout adm_T' _ _

end

end V5z.StepWT

/-- info: 'V5z.StepWT.flagBadStarXI_badV_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.flagBadStarXI_badV_W

/-- info: 'V5z.StepWT.flagBadStarXI_badV_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.flagBadStarXI_badV_T
