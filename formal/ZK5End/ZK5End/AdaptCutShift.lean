-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s middle step C1 ≈ C2): Lemma 2's shift along the simulated opening from good coins, the
-- opening-only analogue of `PlainZkTable`'s `pf_full` (`FlagProver.lean`, on `runA_congr`, `FlagFacts.lean`) and
-- `badStar_of_runFacts` (`FlagWhir.lean`).
import ZK5End.AdaptCutBadO
import PlainZkTable.FlagFacts

/-!
# `ShiftBadStar` from the coins: good coins give Lemma 2's shift at every prefix of the run

**The opening on a feed** (`open_full`): the opening `openC` of a table on the committed levels of `w` is its
first part (`preOC`: the opening's sponge and its out-of-domain point, read off the commitment and the claim only)
and its run (`restOC`). Let `F` answer the run of `t₀` (`ys` its answers), and let the coins be the run's
(`simCoins … F … t₀`), their point `w.z` the opening's own out-of-domain point over `F`. Then two tables with one
view at these coins make the same moves at every prefix of `ys`: on the feed of `F`'s answers the first part is
common, the path of every table's run is `t₀`'s (`runFrom_shape`), which is `openTrace F` (`trace_bridge`), and the
view gives `openF_corr_view`'s hypotheses, so the runs are one (`runFrom_corrF`).

**Lemma 2 at every prefix** (`shiftAt_of_good`): at good coins (`BadProb.Good`: `Cancels` with the out-of-domain
point among the coins' points, and (V5)), data with equal values at the claim's point have a mask `ρ` with
`view (D' − D + ρ) = 0`; its answer at `w.z` is the shift's (`V(ρ)(z) = D(z) − D'(z)`) and the shift keeps the view,
hence the moves: `ShiftAt`.

**`ShiftBadStar` needs the commitment's point to be the opening's.** The opening draws its out-of-domain point from
the root through `π` (`proveClaimWith`'s `oodPointWith`); the coins' point is `w.z`. At a state `s` whose edges do
not answer the root's hash with `w.z` the two differ and no statement about the coins at `w.z` controls the moves, so
`ShiftBadStar` is stated here with **`OodAt L w c s`** (every function agreeing with `s`'s edges draws `w.z` from
`c`): `ShiftBadStarO`, proved for every layout (`shiftBadStarO`), at `W` and `T` (`shiftBadStarO_W`, `_T`). In the
hybrids `w.z` is drawn by `simCommitPre` through the simulator's `π` from `w.root = c.root`, whose edges stay.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open PcsQuotient PcsQuotient5 V5zCore
open V5zCore.PlainZkTable (head advance)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

/-! ### Runs over a function, on a feed -/

section Bridge

variable (F : KeccakState → KeccakState)

theorem simulateQ_fimpl_callS (x : KeccakState) : simulateQ PlainZkTable.fimpl (callS x) = WhirView.fpop x := by
  simp [callS, PlainZkTable.fimpl]

theorem fimpl_callS_fun : (fun x ↦ (simHom PlainZkTable.fimpl).app (callS x)) = WhirView.fpop :=
  funext simulateQ_fimpl_callS

theorem idImpl_callS_fun :
    (fun x ↦ (simHom (PlainZkTable.idImpl F)).app (callS x)) = (F : KeccakState → Id KeccakState) :=
  funext fun x ↦ by simp [simHom, callS, PlainZkTable.idImpl]

theorem run_bind_logImpl {α β : Type} (X : OracleComp (KeccakState →ₒ KeccakState) α)
    (f : α → OracleComp (KeccakState →ₒ KeccakState) β) :
    (simulateQ (PlainZkTable.logImpl F) (X >>= f)).run [] =
      (PlainZkTable.valF F (f (PlainZkTable.valF F X)),
        PlainZkTable.callsF F X ++ PlainZkTable.callsF F (f (PlainZkTable.valF F X))) := by
  rw [simulateQ_bind, StateT.run_bind, PlainZkTable.run_logImpl, List.nil_append]
  exact PlainZkTable.run_logImpl F _ _

theorem callsF_bind {α β : Type} (X : OracleComp (KeccakState →ₒ KeccakState) α)
    (f : α → OracleComp (KeccakState →ₒ KeccakState) β) :
    PlainZkTable.callsF F (X >>= f) =
      PlainZkTable.callsF F X ++ PlainZkTable.callsF F (f (PlainZkTable.valF F X)) :=
  congrArg Prod.snd (run_bind_logImpl F X f)

theorem valF_bind {α β : Type} (X : OracleComp (KeccakState →ₒ KeccakState) α)
    (f : α → OracleComp (KeccakState →ₒ KeccakState) β) :
    PlainZkTable.valF F (X >>= f) = PlainZkTable.valF F (f (PlainZkTable.valF F X)) := by
  show ((simulateQ (PlainZkTable.logImpl F) (X >>= f)).run []).1 = _
  rw [run_bind_logImpl]

end Bridge

section Lawful

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n] (φ : MH m n)
  (G : KeccakState → m KeccakState)

/-- **The traced run** (`runFromTH`) through a monad morphism. -/
theorem runFromTH_hom (fuel : ℕ) {α β : Type} (P : Prog α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List Tree),
      φ.app (WhirView.runFromTH (keccak256With G) G fuel P S sp cs) =
        WhirView.runFromTH (keccak256With fun x ↦ φ.app (G x)) (fun x ↦ φ.app (G x)) fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; simp only [WhirView.runFromTH, φ.app_pure]
  | fail => intro S sp cs; simp only [WhirView.runFromTH, φ.app_pure]
  | read k ih =>
    intro S sp cs
    simp only [WhirView.runFromTH, φ.app_bind, φ.app_pure, absorb_hom, ih]
  | sample k ih =>
    intro S sp cs
    simp only [WhirView.runFromTH, φ.app_bind, φ.app_pure, squeeze_hom, ih]
  | grind bits k ih =>
    intro S sp cs
    simp only [WhirView.runFromTH, φ.app_bind, findNonceM_hom]
    congr 1; funext o
    cases o with
    | none => simp only [φ.app_pure]
    | some x => simp only [φ.app_bind, φ.app_pure, powStepM_hom, ih]
  | commit ht w k ih =>
    intro S sp cs
    simp only [WhirView.runFromTH, φ.app_bind, φ.app_pure, ← buildTreeM_eq_withHash, buildTreeM_hom, absorb_hom,
      ih]
  | query i ps k ih =>
    intro S sp cs
    simp only [WhirView.runFromTH]
    split
    · simp only [φ.app_pure]
    · simp only [φ.app_bind, φ.app_pure, ih]

end Lawful

/-- **The path on the feed of `F`'s answers is the path over `F`.** -/
theorem trace_bridge (F : KeccakState → KeccakState) (fuel : ℕ) {α β : Type} (P : Prog α)
    (S : Option (Script β)) (sp : Sponge) (cs : List Tree) (R L : List KeccakState) :
    WhirView.traceF fuel P S sp cs ((PlainZkTable.callsF F (runFrom callS fuel P S sp cs)).map F ++ R, L) =
      WhirView.traceRun F fuel P S sp cs := by
  have hc : PlainZkTable.callsF F (runFrom callS fuel P S sp cs) =
      PlainZkTable.callsF F (WhirView.runFromTH (keccak256With callS) callS fuel P S sp cs) := by
    rw [runFrom_eq_withHash, ← WhirView.fst_runFromTH, PlainZkTable.callsF_map]
  have hfeed : simulateQ PlainZkTable.fimpl (WhirView.runFromTH (keccak256With callS) callS fuel P S sp cs) =
      WhirView.runFromTH (keccak256With WhirView.fpop) WhirView.fpop fuel P S sp cs := by
    have h := runFromTH_hom (simHom PlainZkTable.fimpl) callS fuel P S sp cs
    rw [fimpl_callS_fun] at h
    exact h
  have hid : PlainZkTable.valF F (WhirView.runFromTH (keccak256With callS) callS fuel P S sp cs) =
      WhirView.runFromTH (m := Id) (keccak256With (m := Id) F) F fuel P S sp cs := by
    rw [PlainZkTable.valF_eq]
    have h := runFromTH_hom (simHom (PlainZkTable.idImpl F)) callS fuel P S sp cs
    rw [idImpl_callS_fun] at h
    exact h
  rw [hc, ← WhirView.snd_runFromTH_feed, ← hfeed, PlainZkTable.feed_bridge, hid]
  exact WhirView.snd_runFromTH_id F fuel P S sp cs

/-! ### The opening in two parts -/

variable (L : V5zCore.Layout)

/-- The opening's tree of the table `t` on the committed levels of `w`. -/
def treeO (w : SimPre) (t : Array K) : Tree := ⟨height L.n, stackWordFast L.n logInvRate t, w.levels.toArray⟩

/-- Its root, read off the levels. -/
def rootO (w : SimPre) : Digest := (⟨height L.n, fun _ ↦ [], w.levels.toArray⟩ : Tree).root

theorem treeO_root (w : SimPre) (t : Array K) : (treeO L w t).root = rootO L w := rfl

/-- **The opening's first part**: its sponge and its out-of-domain point (no table read). -/
def preOC (c : Commitment) (claim : Claim) (root : Digest) :
    OracleComp (KeccakState →ₒ KeccakState) (Sponge × List E) := do
  let sp ← pcsSpongeWith callS c claim
  let sp ← Compile.absorb callS sp (digestScalars root).1 dsObserve
  let sp ← Compile.absorb callS sp (digestScalars root).2 dsObserve
  let z ← oodPointWith callS claim.point.length c.root
  pure (sp, z)

/-- **The opening's run** from its first part. -/
def restOC (tree : Tree) (t : Array K) (c : Commitment) (claim : Claim) (q : Sponge × List E) :
    OracleComp (KeccakState →ₒ KeccakState) (Option Compile.Proof) :=
  (fun r ↦ r.map fun u ↦ (⟨(digestScalars tree.root).1 :: (digestScalars tree.root).2 :: u.1, u.2⟩ :
      Compile.Proof)) <$>
    runFrom callS nonceFuel (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q.2 c claim))
      (some (pcsOpeningScript claim.point.length t q.2 c claim)) q.1 [tree]

theorem openC_split (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) :
    openC L w c claim t = preOC c claim (rootO L w) >>= restOC (treeO L w t) t c claim := by
  simp only [openC, proveClaimWith, preOC, restOC, bind_assoc, bind_map_left, pure_bind, bind_pure_comp]
  rfl

theorem valF_preOC (F : KeccakState → KeccakState) (c : Commitment) (claim : Claim) (root : Digest) :
    PlainZkTable.valF F (preOC c claim root) =
      (WhirView.openSponge F root c claim, WhirView.oodPoint F claim.point.length c) := by
  rw [PlainZkTable.valF_eq]
  show (simHom (PlainZkTable.idImpl F)).app (preOC c claim root) = _
  simp only [preOC, (simHom (PlainZkTable.idImpl F)).app_bind, (simHom (PlainZkTable.idImpl F)).app_pure,
    pcsSpongeWith_hom, absorb_hom, oodPointWith_hom, idImpl_callS_fun]
  rfl

/-- **The opening on the feed of `F`'s answers to `t₀`'s run**: the first part read off, then the run. -/
theorem run_openC (F : KeccakState → KeccakState) (w : SimPre) (c : Commitment) (claim : Claim) (t t₀ : Array K) :
    (simulateQ PlainZkTable.fimpl (openC L w c claim t)).run
        ((PlainZkTable.callsF F (openC L w c claim t₀)).map F, []) =
      (simulateQ PlainZkTable.fimpl (restOC (treeO L w t) t c claim
          (PlainZkTable.valF F (preOC c claim (rootO L w))))).run
        ((PlainZkTable.callsF F (restOC (treeO L w t₀) t₀ c claim
          (PlainZkTable.valF F (preOC c claim (rootO L w))))).map F,
          [] ++ PlainZkTable.callsF F (preOC c claim (rootO L w))) := by
  rw [openC_split, openC_split, callsF_bind, List.map_append, simulateQ_bind, StateT.run_bind,
    PlainZkTable.feed_bridge]
  rfl

theorem simulateQ_restOC (tree : Tree) (t : Array K) (c : Commitment) (claim : Claim) (q : Sponge × List E) :
    simulateQ PlainZkTable.fimpl (restOC tree t c claim q) =
      (fun r ↦ r.map fun u ↦ (⟨(digestScalars tree.root).1 :: (digestScalars tree.root).2 :: u.1, u.2⟩ :
        Compile.Proof)) <$>
      runFrom WhirView.fpop nonceFuel (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q.2 c claim))
        (some (pcsOpeningScript claim.point.length t q.2 c claim)) q.1 [tree] := by
  have h := runFrom_hom (simHom PlainZkTable.fimpl) callS nonceFuel
    (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q.2 c claim))
    (some (pcsOpeningScript claim.point.length t q.2 c claim)) q.1 [tree]
  rw [fimpl_callS_fun] at h
  rw [restOC, simulateQ_map]
  exact congrArg _ h

theorem ofFn_getD_eq (n : ℕ) (Z : List E) (hZ : Z.length = n) : List.ofFn (fun i : Fin n ↦ Z.getD i 0) = Z := by
  subst hZ
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

/-! ### The prefix congruence of the opening -/

/-- **Two tables with one view at the run's coins make the same moves** at every prefix of the run's answers, the
coins' point the opening's own out-of-domain point over `F`. -/
theorem open_full (hadm : Whir.Admissible L.n logInvRate) {nq : ℕ} (hnq : WhirView.q0 L.n ≤ nq) (w : SimPre)
    (c : Commitment) (claim : Claim) (hn : claim.point.length = L.n) (P : Fin L.n → E)
    (hP : List.ofFn P = claim.point) (F : KeccakState → KeccakState) (hood : WhirView.oodPoint F L.n c = w.z)
    (t₀ : Array K) (ys : List KeccakState)
    (hC : ∀ j (hj : j < ys.length), ∃ x, nxtT L w c claim t₀ (ys.take j) = .inl x ∧ F x = ys[j])
    (t t' : Table L.n) (hv : view (simCoins L nq F w c claim t₀) P t = view (simCoins L nq F w c claim t₀) P t') :
    ∀ k ≤ ys.length, nxtT L w c claim t.toArray (ys.take k) = nxtT L w c claim t'.toArray (ys.take k) := by
  obtain ⟨hle, hys⟩ := PlainZkTable.calls_prefix F (openC L w c claim t₀) ys hC
  -- the run's quantities, kept opaque (no computation of `π`'s answers)
  obtain ⟨W, hW⟩ : ∃ W, (PlainZkTable.callsF F (openC L w c claim t₀)).map F = W := ⟨_, rfl⟩
  obtain ⟨q₀, hq₀⟩ : ∃ q, PlainZkTable.valF F (preOC c claim (rootO L w)) = q := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R, PlainZkTable.callsF F (restOC (treeO L w t₀) t₀ c claim q₀) = R := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C, PlainZkTable.callsF F (preOC c claim (rootO L w)) = C := ⟨_, rfl⟩
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ, WhirView.openTrace F nonceFuel (treeO L w t₀) t₀ c claim = τ := ⟨_, rfl⟩
  rw [hW] at hys
  intro k hk
  have e : ys.take k = W.take k := by rw [hys, List.take_take, min_eq_left hk]
  have hkW : k ≤ W.length := by
    have : ys.length ≤ W.length := by rw [← hW, List.length_map]; exact hle
    omega
  have hq : q₀ = (WhirView.openSponge F (rootO L w) c claim, WhirView.oodPoint F claim.point.length c) := by
    rw [← hq₀]; exact valF_preOC F c claim _
  have hwz : w.z = WhirView.oodPoint F claim.point.length c := by rw [hn]; exact hood.symm
  have hco : simCoins L nq F w c claim t₀ = WhirView.pathCoins L.n nq w.z τ₀ := by rw [← hτ₀]; rfl
  rw [hco] at hv
  -- the path of every table's run on the feed is `t₀`'s, the path over `F`
  have htr : ∀ a : Array K, WhirView.traceF nonceFuel
      (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
      (some (pcsOpeningScript claim.point.length a q₀.2 c claim)) q₀.1 [treeO L w a] (R₀.map F, [] ++ C₀) = τ₀ := by
    intro a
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
    rw [hcr, hb, ← hτ₀, hq]
    simp only [WhirView.openTrace, WhirView.openProgram, WhirView.openScript, treeO_root]
  have h64 : L.n ≤ 64 := by have := hadm.2.1; simp only [Whir.maxLogStack] at this; omega
  have h6 : 6 ≤ L.n := by have := hadm.1; simp only [Whir.minLogStack] at this; omega
  have hadm' : Whir.Admissible claim.point.length logInvRate := by rw [hn]; exact hadm
  have hαl : 6 ≤ (WhirView.openAlpha τ₀).length := by
    rw [← hτ₀]; exact WhirView.openAlpha_length F nonceFuel _ _ _ _ hadm'
  have hCorr : WhirView.CorrF nonceFuel true
      (verifyStackedOpening claim.point.length logInvRate (pcsStackClaims q₀.2 c claim))
      (some (pcsOpeningScript claim.point.length t.toArray q₀.2 c claim))
      (some (pcsOpeningScript claim.point.length t'.toArray q₀.2 c claim)) q₀.1 [treeO L w t.toArray]
      [treeO L w t'.toArray] (R₀.map F, [] ++ C₀) := by
    refine WhirView.openF_corr_view nonceFuel true _ _ t t' q₀.2 c claim hn hadm q₀.1 _
      (WhirView.pathCoins L.n nq w.z τ₀) P hP ?_ ?_ ?_ (congrArg View.rounds hv) (congrArg View.f₁ hv) ?_
      (fun h ↦ by cases h)
    · rw [hq]
      show List.ofFn (fun i : Fin L.n ↦ w.z.getD i 0) = _
      rw [hwz]
      exact ofFn_getD_eq L.n _ (by rw [WhirView.length_oodPoint, hn])
    · rw [htr]
      rfl
    · rw [htr]
      refine List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_
      simp only [List.length_ofFn] at h₁
      simp only [List.getElem_ofFn, WhirView.pathCoins, List.getElem_take, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < (WhirView.openAlpha τ₀).length by omega), Option.getD_some]
    · intro _ ps hps
      rw [htr, ← hτ₀] at hps
      rw [WhirView.queriesAt_openTrace F nonceFuel _ _ _ _ ps hps, hτ₀]
      refine List.map_congr_left fun q' hq' ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq'
      have hjl : j < nq := lt_of_lt_of_le hj (by
        rw [← hτ₀]; exact (WhirView.openQ_length F nonceFuel _ _ _ _).trans (by rw [hn]; exact hnq))
      have hrow : leaf t ((WhirView.openQ τ₀)[j] % 2 ^ (L.n - 5)) =
          leaf t' ((WhirView.openQ τ₀)[j] % 2 ^ (L.n - 5)) := by
        have h2 := congrFun (congrArg View.rows hv) ⟨j, hjl⟩
        rw [view, view] at h2
        simp only [WhirView.pathCoins, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
          Option.getD_some] at h2
        exact h2
      unfold treeO
      refine PlainZkTable.opening_word _ _ _ _ _ ?_
      rw [WhirView.stackWordFast_table h64, WhirView.stackWordFast_table h64]
      have he : height L.n = L.n - 5 := by simp only [height, PcsQuotient.laneFold, logInvRate]; omega
      rw [he]
      exact WhirView.stackWord_eq_of_leaf t t' _ hrow
  have hrf := (WhirView.runFrom_corrF nonceFuel true _ _ _ _ _ _ _ hCorr).2.2.1 rfl
  have hrun : (simulateQ PlainZkTable.fimpl (openC L w c claim t.toArray)).run (W, []) =
      (simulateQ PlainZkTable.fimpl (openC L w c claim t'.toArray)).run (W, []) := by
    rw [← hW, run_openC L F w c claim t.toArray t₀, run_openC L F w c claim t'.toArray t₀, hq₀, hR₀, hC₀,
      simulateQ_restOC, simulateQ_restOC, StateT.run_map, StateT.run_map, hrf, treeO_root, treeO_root]
  rw [e]
  show head (advance (openC L w c claim t.toArray) (W.take k)) =
    head (advance (openC L w c claim t'.toArray) (W.take k))
  rw [PlainZkTable.head_advance_run _ W [] k hkW, PlainZkTable.head_advance_run _ W [] k hkW, hrun]


/-! ### Lemma 2 at every prefix from good coins -/

/-- **Good coins give Lemma 2's shift at every prefix of the run's answers.** -/
theorem shiftAt_of_good (hadm : Whir.Admissible L.n logInvRate) {nq : ℕ} (hnq : WhirView.q0 L.n ≤ nq)
    (p : Fin L.dv → E) (w : SimPre) (c : Commitment) (claim : Claim) (hpt : claim.point = List.ofFn (L.point p))
    (F : KeccakState → KeccakState) (hood : WhirView.oodPoint F L.n c = w.z) (t₀ : Array K) (ys : List KeccakState)
    (hC : ∀ j (hj : j < ys.length), ∃ x, nxtT L w c claim t₀ (ys.take j) = .inl x ∧ F x = ys[j])
    (hG : PlainZkTable.BadProb.Good L p (simCoins L nq F w c claim t₀)) (j : ℕ) (hj : j ≤ ys.length) :
    ShiftAt L w c claim (ys.take j) := by
  intro D D' hDD
  have hn : claim.point.length = L.n := by rw [hpt, List.length_ofFn]
  have hzl : w.z.length = L.n := by rw [← hood, WhirView.length_oodPoint]
  have hval : L.dataValue (D' - D) p = 0 := by
    unfold Layout.dataValue
    rw [← PlainZkTable.tableEval_ofFn, ← hpt]
    show V5z.Solve.tabEvalLin L.n claim.point (L.dataOf (D' - D)) = 0
    rw [map_sub, map_sub]
    show tableEval (L.dataOf D').toArray claim.point - tableEval (L.dataOf D).toArray claim.point = 0
    rw [hDD, sub_self]
  obtain ⟨ρ, hρ⟩ := hG.1 (D' - D) hval
  refine ⟨ρ, ?_, fun r ↦ ?_⟩
  · have ha := congrArg (fun v ↦ v.answers 0) hρ
    simp only [view] at ha
    have hz0 : (simCoins L nq F w c claim t₀).z 0 = fun i : Fin L.n ↦ w.z.getD i 0 := rfl
    rw [hz0, ← PlainZkTable.tableEval_eq_eval _ w.z hzl] at ha
    have hl : V5z.Solve.tabEvalLin L.n w.z (L.dataOf (D' - D) + L.maskOf ρ) = 0 := ha
    rw [map_add, map_sub, map_sub] at hl
    change tableEval (L.dataOf D').toArray w.z - tableEval (L.dataOf D).toArray w.z +
      tableEval (L.maskOf ρ).toArray w.z = 0 at hl
    linear_combination hl
  · unfold clsO
    refine movesAlong_congr _ _ _ fun j' hj' ↦ ?_
    have hv : view (simCoins L nq F w c claim t₀) (L.point p) (L.table D' (r + ρ)) =
        view (simCoins L nq F w c claim t₀) (L.point p) (L.table D r) := by
      have e : L.table D' (r + ρ) = L.table D r + (L.dataOf (D' - D) + L.maskOf ρ) := by
        simp only [Layout.table, map_add, map_sub]
        abel
      rw [e, PlainView.view_add, hρ, add_zero]
    have hjj : (ys.take j).take j' = ys.take (min j' j) := by rw [List.take_take]
    rw [hjj]
    exact open_full L hadm hnq w c claim hn (L.point p) hpt.symm F hood t₀ ys hC _ _ hv _
      ((min_le_right _ _).trans hj)

/-- **The run's coins refine the opening's classes with the out-of-domain answer** (`GoodV`'s classes, the pair of
the answer at `w.z` and the moves along a prefix of the run): two tables with one view at the coins have one class.
With `BadProb.Good`'s (V5) part (`BlockFree` at every leaf off the coins' query positions) this is the commitment
step's `GoodV` at the leaves off the queries. -/
theorem view_cls (hadm : Whir.Admissible L.n logInvRate) {nq : ℕ} (hnq : WhirView.q0 L.n ≤ nq)
    (p : Fin L.dv → E) (w : SimPre) (c : Commitment) (claim : Claim) (hpt : claim.point = List.ofFn (L.point p))
    (F : KeccakState → KeccakState) (hood : WhirView.oodPoint F L.n c = w.z) (t₀ : Array K) (ys : List KeccakState)
    (hC : ∀ j (hj : j < ys.length), ∃ x, nxtT L w c claim t₀ (ys.take j) = .inl x ∧ F x = ys[j])
    (j : ℕ) (hj : j ≤ ys.length) (t t' : Table L.n)
    (hv : view (simCoins L nq F w c claim t₀) (L.point p) t = view (simCoins L nq F w c claim t₀) (L.point p) t') :
    tableEval t.toArray w.z = tableEval t'.toArray w.z ∧
      clsO L w c claim t.toArray (ys.take j) = clsO L w c claim t'.toArray (ys.take j) := by
  have hn : claim.point.length = L.n := by rw [hpt, List.length_ofFn]
  have hzl : w.z.length = L.n := by rw [← hood, WhirView.length_oodPoint]
  refine ⟨?_, ?_⟩
  · have ha := congrArg (fun v ↦ v.answers 0) hv
    simp only [view] at ha
    have hz0 : (simCoins L nq F w c claim t₀).z 0 = fun i : Fin L.n ↦ w.z.getD i 0 := rfl
    rw [hz0] at ha
    rw [PlainZkTable.tableEval_eq_eval _ w.z hzl, PlainZkTable.tableEval_eq_eval _ w.z hzl]
    exact ha
  · unfold clsO
    refine movesAlong_congr _ _ _ fun j' _ ↦ ?_
    have hjj : (ys.take j).take j' = ys.take (min j' j) := by rw [List.take_take]
    rw [hjj]
    exact open_full L hadm hnq w c claim hn (L.point p) hpt.symm F hood t₀ ys hC _ _ hv _
      ((min_le_right _ _).trans hj)

/-! ### The simulator's `π` along a run -/

theorem simPerm_run (x : KeccakState) (s : SimState) :
    (simPerm x).run s = (fun q ↦ (q.1, (q.2, s.2))) <$> (MerkleHide.permWith s.2 (.forward x)).run s.1 := by
  simp [simPerm, queryPermutation, progOracle]

/-- **A call of the simulator's `π` records its answer** and keeps every answer recorded. -/
theorem simPerm_support (x : KeccakState) (s : SimState) (q : KeccakState × SimState)
    (hq : q ∈ support ((simPerm x).run s)) :
    forwardLookup (q.2.1 ++ q.2.2) x = some q.1 ∧
      ∀ x' y', forwardLookup (s.1 ++ s.2) x' = some y' → forwardLookup (q.2.1 ++ q.2.2) x' = some y' := by
  rw [simPerm_run] at hq
  rcases hfl : forwardLookup (s.1 ++ s.2) x with _ | y
  · simp only [MerkleHide.permWith, StateT.run_mk, hfl, Functor.map_map, support_map, Set.mem_image] at hq
    obtain ⟨y, -, rfl⟩ := hq
    refine ⟨?_, fun x' y' h ↦ ?_⟩
    · show forwardLookup ((x, y) :: (s.1 ++ s.2)) x = some y
      simp [forwardLookup]
    · have hx : x ≠ x' := fun e ↦ by rw [e, h] at hfl; cases hfl
      show forwardLookup ((x, y) :: (s.1 ++ s.2)) x' = some y'
      simp only [forwardLookup, hx, if_false]
      exact h
  · simp only [MerkleHide.permWith, StateT.run_mk, hfl, map_pure, support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨hfl, fun _ _ h ↦ h⟩

/-- **The run of a move function through the simulator's `π`**: its answers extend the start's, its edges keep the
start's answers, and after the start each answer is the recorded answer to the move's call. -/
theorem drv_support {Out : Type} (nxt : List KeccakState → KeccakState ⊕ Out) :
    ∀ (k : ℕ) (h : List KeccakState) (s : SimState) (z : (Option Out × List KeccakState) × SimState),
      z ∈ support ((drv nxt k h).run s) →
      (∃ u, z.1.2 = h ++ u) ∧
      (∀ x y, forwardLookup (s.1 ++ s.2) x = some y → forwardLookup (z.2.1 ++ z.2.2) x = some y) ∧
      ∀ j (hj : j < z.1.2.length), h.length ≤ j →
        ∃ x, nxt (z.1.2.take j) = .inl x ∧ forwardLookup (z.2.1 ++ z.2.2) x = some z.1.2[j] := by
  intro k
  induction k with
  | zero =>
    intro h s z hz
    rw [drv_zero, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨⟨[], by simp⟩, fun _ _ h ↦ h, fun j hj hj' ↦ absurd hj (by simp; omega)⟩
  | succ k ih =>
    intro h s z hz
    rcases hn : nxt h with x | o
    · rw [drv_succ_call nxt k h x hn, StateT.run_bind] at hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨q, hq, hz⟩ := hz
      obtain ⟨hq1, hq2⟩ := simPerm_support x s q hq
      obtain ⟨⟨u, hu⟩, hm, hc⟩ := ih _ _ _ hz
      refine ⟨⟨q.1 :: u, by rw [hu]; simp⟩, fun x' y' h' ↦ hm _ _ (hq2 _ _ h'), fun j hj hj' ↦ ?_⟩
      rcases Nat.lt_or_ge j (h.length + 1) with hlt | hge
      · have hjh : j = h.length := by omega
        subst hjh
        refine ⟨x, ?_, ?_⟩
        · rw [hu, List.append_assoc, List.take_left' rfl]
          exact hn
        · have e : z.1.2[h.length] = q.1 := by
            simp only [hu, List.append_assoc, List.singleton_append]
            simp
          rw [e]
          exact hm _ _ hq1
      · exact hc j hj (by simp; omega)
    · rw [drv_succ_out nxt k h o hn, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨⟨[], by simp⟩, fun _ _ h ↦ h, fun j hj hj' ↦ absurd hj (by simp; omega)⟩

/-! ### `ShiftBadStar` at the opening's own out-of-domain point -/

/-- **The commitment's point is the opening's** at the state `s`: every function agreeing with `s`'s recorded
answers draws `w.z` from the commitment (`oodPointWith` over it, as the opening does). -/
def OodAt (w : SimPre) (c : Commitment) (s : SimState) : Prop :=
  ∀ F : KeccakState → KeccakState, (∀ x y, forwardLookup (s.1 ++ s.2) x = some y → F x = y) →
    WhirView.oodPoint F L.n c = w.z

/-- **`ShiftBadStar` at states where the commitment's point is the opening's** (`OodAt`). -/
def ShiftBadStarO (N2 : (Fin L.dv → E) → Prop) (nq Qp : ℕ) : Prop :=
  ∀ (w : SimPre) (c : Commitment) (claim : Claim) (t : Array K) (s : SimState) (p : Fin L.dv → E), c.root = w.root →
    Surj L w.z → N2 p → claim.point = List.ofFn (L.point p) → OodAt L w c s →
    ∀ z ∈ support ((drv (nxtT L w c claim t) Qp []).run s), (∃ j ≤ z.1.2.length, ¬ ShiftAt L w c claim (z.1.2.take j)) →
      PlainZkTable.BadProb.BadStar L p (simCoins L nq (PlainZkTable.edgeF (z.2.1 ++ z.2.2)) w c claim t)

/-- **`ShiftBadStarO` for every admissible layout**, `q0 n` query positions or more. -/
theorem shiftBadStarO (hadm : Whir.Admissible L.n logInvRate) {nq : ℕ} (hnq : WhirView.q0 L.n ≤ nq)
    (N2 : (Fin L.dv → E) → Prop) (Qp : ℕ) : ShiftBadStarO L N2 nq Qp := by
  intro w c claim t s p _ _ _ hpt hood z hz hb
  obtain ⟨j, hj, hbj⟩ := hb
  obtain ⟨-, hm, hc⟩ := drv_support (nxtT L w c claim t) Qp [] s z hz
  set F := PlainZkTable.edgeF (z.2.1 ++ z.2.2)
  have hF : ∀ x y, forwardLookup (z.2.1 ++ z.2.2) x = some y → F x = y := fun x y h ↦ by
    simp [F, PlainZkTable.edgeF, h]
  have hood' := hood F fun x y h ↦ hF x y (hm x y h)
  have hC : ∀ j (hj : j < z.1.2.length), ∃ x, nxtT L w c claim t (z.1.2.take j) = .inl x ∧ F x = z.1.2[j] := by
    intro j hj
    obtain ⟨x, hx, hl⟩ := hc j hj (Nat.zero_le _)
    exact ⟨x, hx, hF _ _ hl⟩
  by_contra hB
  have hG : PlainZkTable.BadProb.Good L p (simCoins L nq F w c claim t) :=
    Classical.byContradiction fun h ↦ hB (Or.inl h)
  exact hbj (shiftAt_of_good L hadm hnq p w c claim hpt F hood' t z.1.2 hC hG j hj)

/-- `2^26` words are admissible at rate `1/2`. -/
theorem adm_W' : Whir.Admissible wLayout.n PcsQuotient.logInvRate := by decide +kernel

/-- `2^28` words are admissible at rate `1/2`. -/
theorem adm_T' : Whir.Admissible tLayout.n PcsQuotient.logInvRate := by decide +kernel

/-- **`ShiftBadStarO` at `W`.** -/
theorem shiftBadStarO_W (Qp : ℕ) : ShiftBadStarO wLayout PlainZkTable.N2W nqW Qp :=
  shiftBadStarO wLayout adm_W' le_rfl _ Qp

/-- **`ShiftBadStarO` at `T`.** -/
theorem shiftBadStarO_T (Qp : ℕ) : ShiftBadStarO tLayout PlainZkTable.N2T nqT Qp :=
  shiftBadStarO tLayout adm_T' le_rfl _ Qp

end

end V5z.StepWT

/-- info: 'V5z.StepWT.shiftBadStarO_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.shiftBadStarO_W

/-- info: 'V5z.StepWT.shiftBadStarO_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.shiftBadStarO_T
