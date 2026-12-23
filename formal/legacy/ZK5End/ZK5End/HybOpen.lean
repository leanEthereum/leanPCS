-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1, `CutChain.HybOpenEq`): the cut game run in the simulator's order
-- (`EdgeOrder.openImpl`) is the middle hybrid `adaptHyb L false`, in leanerVM `mumbai`'s random-permutation model
-- (6175f1a0, MIT OR Apache-2.0); the replay follows `CutGame.run_cutG`.
import ZK5End.CutChain

/-!
# The cut game in the simulator's order is `adaptHyb L false` (`hybOpenEq`)

`CutChain.HybOpenEq L good rev D mid post E₀`: the cut game `cutTG` run against `EdgeOrder.openImpl` (the mask
uniform, uniform chain answers `ys`; the revealed leaves' chains, `openChains`, behind the permutation's own edges
once the opening has output, none before) outputs `true` as often as `adaptHyb L false` (the simulated commitment
`simCommit` with the table's own answer, the real table opened by mumbai's prover with the committed levels, then
`programOpened` on `revList` of the same leaves).

* **The game's run against `openImpl`** (`run_cutG_open`): as `CutGame.run_cutG`, the fixed edges `[]` until the
  opening has output (`run_driveSV`, `run_driveGV`), then `post` in the simulator's model with the opened leaves'
  chains programmed (`run_liftComp_worldImpl_prog`): `cutRefO`.
* **`adaptHyb` mask and answers first** (`adaptHyb_eq_body`): the mask (`sampP`) and `simCommit`'s answers
  (`FlagStep.ysP`) leave the edges alone, the rest `bodyO`.
* **`bodyO` at `encYs ys` is `cutRefO`** (`body_eq`): the core and `mid` with no programmed edge are the model's,
  the cut is `badOne_table` (masks invisible at good points), the opening over `simPerm` is `lazyFwd`'s
  (`run_simImpl_nil`), and `programOpened` on `revList` programs `openChains` (`chains_eq`, `stackWordFast_rowOf`,
  `ysAt_encYs`).
* **`hybOpenEq`**, for `6 ≤ n ≤ 64` and masks invisible at the good points; **`hybOpenEq_W`**, **`hybOpenEq_T`** at
  `goodW`, `goodT` (any `rev`, so `revOpen`).
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Prover (Tree levelsWithHash leafDigestsWithHash stackWordFast)
open PcsQuotient E2ECompleteness.Pcs V5zCore
open V5zCore.PlainZkTable (ADQ ADA ASpec rstep driveA adataQ adaptG lazyFwd implP implR advance head feed
  qpc qpo nLeaves rowOf sampP TGame)
open V5z.FlagStep (Lv coreP coreM pubOf coreM_eq queryCost_coreP)
open V5z.CutGame
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.HybOpen

noncomputable section

/-! ## WP-H's world with fixed edges depending on the state -/

section World

variable {Ω DS DQ DA : Type} {N : ℕ} (D : DataOracle Ω DS DQ DA N) (ω : Ω)
  (V : DS → PermutationEdges KeccakState)

/-- A call of the model's oracles at a state with no fixed edge is the model's. -/
theorem worldImpl_inl_run_of (t : RandomPermutationOracles.Domain) (Es : PermutationEdges KeccakState) (ds : DS)
    (hV : V ds = []) :
    (worldImpl D ω V (Sum.inl t)).run (Es, ds) =
      (fun p ↦ (p.1, (p.2, ds))) <$> (lazyRandomPermutationOracles t).run Es := by
  rw [← worldImpl_inl_run D ω t Es ds]
  rcases t with n | q
  · rfl
  · simp only [worldImpl, StateT.run_mk, hV]
    congr

/-- The simulator's oracle keeps the programmed edges. -/
theorem progOracle_run_snd (t : RandomPermutationOracles.Domain) (s : SimState) :
    (progOracle t).run s = (fun p ↦ (p.1, (p.2.1, s.2))) <$> (progOracle t).run s := by
  rcases t with n | q <;> simp [progOracle, Functor.map_map]

/-- **A model computation in WP-H's world with fixed edges `V`** is its run in the simulator's model with `V ds`
programmed, the data oracle's state kept. -/
theorem run_liftComp_worldImpl_prog {α : Type} (oa : OracleComp RandomPermutationOracles α)
    (Es : PermutationEdges KeccakState) (ds : DS) :
    (simulateQ (worldImpl D ω V) (liftComp oa (GSpec KeccakState DQ DA))).run (Es, ds) =
      (fun p ↦ (p.1, (p.2.1, ds))) <$> (simulateQ progOracle oa).run (Es, V ds) := by
  induction oa using OracleComp.inductionOn generalizing Es with
  | pure x => simp
  | query_bind t k ih =>
    have hq : liftComp (liftM (RandomPermutationOracles.query t) : OracleComp RandomPermutationOracles _)
        (GSpec KeccakState DQ DA) =
        (liftM ((GSpec KeccakState DQ DA).query (Sum.inl t)) : OracleComp (GSpec KeccakState DQ DA) _) := by
      rw [liftComp_liftM_query]
      rcases t with n | q <;> rfl
    have ht : (worldImpl D ω V (Sum.inl t)).run (Es, ds) =
        (fun p ↦ (p.1, (p.2.1, ds))) <$> (progOracle t).run (Es, V ds) := by
      rcases t with n | q <;> simp [worldImpl, progOracle, Functor.map_map]
    rw [liftComp_bind, simulateQ_bind, hq, simulateQ_spec_query, StateT.run_bind, ht, bind_map_left,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    conv_rhs => rw [progOracle_run_snd t (Es, V ds)]
    rw [bind_map_left, map_bind]
    exact bind_congr fun p ↦ ih p.1 p.2.1

theorem run'_liftComp_worldImpl_prog {α : Type} (oa : OracleComp RandomPermutationOracles α)
    (Es : PermutationEdges KeccakState) (ds : DS) :
    (simulateQ (worldImpl D ω V) (liftComp oa (GSpec KeccakState DQ DA))).run' (Es, ds) =
      (simulateQ progOracle oa).run' (Es, V ds) := by
  rw [StateT.run'_eq, run_liftComp_worldImpl_prog, Functor.map_map, StateT.run'_eq]

/-- With no fixed edge at the state, a model computation is the model's run. -/
theorem run_liftComp_worldImpl_of {α : Type} (oa : OracleComp RandomPermutationOracles α)
    (Es : PermutationEdges KeccakState) (ds : DS) (hV : V ds = []) :
    (simulateQ (worldImpl D ω V) (liftComp oa (GSpec KeccakState DQ DA))).run (Es, ds) =
      (fun p ↦ (p.1, (p.2, ds))) <$> (simulateQ lazyRandomPermutationOracles oa).run Es := by
  rw [run_liftComp_worldImpl_prog, hV, V5z.StepWT.run_simulateQ_progOracle, Functor.map_map]

end World

/-! ## Driving one phase, with fixed edges depending on the state -/

section Drive

variable {Ω DS I P Out : Type} {N : ℕ}

/-- `CutGame.run_driveS` with fixed edges `V`, none at the phase's running states. -/
theorem run_driveSV (D : DataOracle Ω DS (ADQ N I) (ADA P Out) N) (ω : Ω) (V : DS → PermutationEdges KeccakState)
    {β : Type} (c : OracleComp (KeccakState →ₒ KeccakState) β) (g : β → P ⊕ Out) (run : List KeccakState → DS)
    (stop : β → DS) (hV : ∀ h, V (run h) = [])
    (hstep : ∀ h y, D.step ω (run h) (.inr (.inl y)) = rstep (advance c (h ++ [y])) g (run (h ++ [y])) stop) :
    ∀ (c' : OracleComp (KeccakState →ₒ KeccakState) β) (k : ℕ), QueryCostAtMost c' (fun _ ↦ 1) k →
      ∀ (h : List KeccakState) (Es : PermutationEdges KeccakState), advance c h = c' →
        (simulateQ (worldImpl D ω V) (driveA (N := N) (I := I) k (rstep c' g (run h) stop).1)).run
            (Es, (rstep c' g (run h) stop).2) =
          (fun p ↦ (some (g p.1), (p.2, stop p.1))) <$> (simulateQ lazyFwd c').run Es := by
  intro c'
  induction c' using OracleComp.inductionOn with
  | pure b =>
    intro k _ h Es _
    cases k <;> simp [rstep, V5zCore.PlainZkTable.head_pure, driveA]
  | query_bind t κ ih =>
    intro k hk h Es hc
    rw [isWeightBound_query_bind_iff] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk2 : ∀ u, QueryCostAtMost (κ u) (fun _ ↦ 1) k := fun u ↦ by simpa using hk.2 u
    have hr : rstep ((liftM ((KeccakState →ₒ KeccakState).query t) : OracleComp (KeccakState →ₒ KeccakState)
        KeccakState) >>= κ) g (run h) stop = (.inl t, run h) := rfl
    rw [hr]
    simp only [driveA, fwd]
    rw [run_query_bind, run_query_bind]
    erw [worldImpl_inl_run_of D ω V _ Es (run h) (hV h)]
    rw [bind_map_left, map_bind]
    refine bind_congr fun p ↦ ?_
    simp only [adataQ]
    rw [run_query_bind]
    have hadv : advance c (h ++ [(show KeccakState from p.1)]) = κ p.1 := by
      rw [V5zCore.PlainZkTable.advance_concat, hc, V5zCore.PlainZkTable.feed_query_bind]
    have hd : (worldImpl D ω V (Sum.inr (Sum.inr (Sum.inl p.1)))).run (p.2, run h) =
        pure ((D.step ω (run h) (.inr (.inl p.1))).1, (p.2, (D.step ω (run h) (.inr (.inl p.1))).2)) := rfl
    rw [hd, pure_bind, hstep, hadv]
    exact ih p.1 k (hk2 p.1) (h ++ [(show KeccakState from p.1)]) p.2 hadv

/-- `CutGame.run_driveG` with fixed edges `V`, none at the phase's running states; the stop state read through
`F`, which reads only the output (`W`). -/
theorem run_driveGV (D : DataOracle Ω DS (ADQ N I) (ADA P Out) N) (ω : Ω) (V : DS → PermutationEdges KeccakState)
    {β γ : Type} (c : OracleComp (KeccakState →ₒ KeccakState) β) (g : β → P ⊕ Out) (run : List KeccakState → DS)
    (stop : List KeccakState → β → DS) (F : DS → γ) (W : β → γ) (hV : ∀ h, V (run h) = [])
    (hF : ∀ h b, F (stop h b) = W b)
    (hstep : ∀ h y, D.step ω (run h) (.inr (.inl y)) =
      rstep (advance c (h ++ [y])) g (run (h ++ [y])) (stop (h ++ [y]))) :
    ∀ (c' : OracleComp (KeccakState →ₒ KeccakState) β) (k : ℕ), QueryCostAtMost c' (fun _ ↦ 1) k →
      ∀ (h : List KeccakState) (Es : PermutationEdges KeccakState), advance c h = c' →
        (fun p ↦ (p.1, p.2.1, F p.2.2)) <$> (simulateQ (worldImpl D ω V)
            (driveA (N := N) (I := I) k (rstep c' g (run h) (stop h)).1)).run
            (Es, (rstep c' g (run h) (stop h)).2) =
          (fun p ↦ (some (g p.1), p.2, W p.1)) <$> (simulateQ lazyFwd c').run Es := by
  intro c'
  induction c' using OracleComp.inductionOn with
  | pure b =>
    intro k _ h Es _
    cases k <;> simp [rstep, V5zCore.PlainZkTable.head_pure, driveA, hF]
  | query_bind t κ ih =>
    intro k hk h Es hc
    rw [isWeightBound_query_bind_iff] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk2 : ∀ u, QueryCostAtMost (κ u) (fun _ ↦ 1) k := fun u ↦ by simpa using hk.2 u
    have hr : rstep ((liftM ((KeccakState →ₒ KeccakState).query t) : OracleComp (KeccakState →ₒ KeccakState)
        KeccakState) >>= κ) g (run h) (stop h) = (.inl t, run h) := rfl
    rw [hr]
    simp only [driveA, fwd]
    rw [run_query_bind, run_query_bind]
    erw [worldImpl_inl_run_of D ω V _ Es (run h) (hV h)]
    rw [bind_map_left, map_bind, map_bind]
    refine bind_congr fun p ↦ ?_
    simp only [adataQ]
    rw [run_query_bind]
    have hadv : advance c (h ++ [(show KeccakState from p.1)]) = κ p.1 := by
      rw [V5zCore.PlainZkTable.advance_concat, hc, V5zCore.PlainZkTable.feed_query_bind]
    have hd : (worldImpl D ω V (Sum.inr (Sum.inr (Sum.inl p.1)))).run (p.2, run h) =
        pure ((D.step ω (run h) (.inr (.inl p.1))).1, (p.2, (D.step ω (run h) (.inr (.inl p.1))).2)) := rfl
    rw [hd, pure_bind, hstep, hadv]
    exact ih p.1 k (hk2 p.1) (h ++ [(show KeccakState from p.1)]) p.2 hadv

end Drive

variable (L : V5zCore.Layout) (good : List E → Prop) (D : Fin L.dataDim → K) (rev : V5z.StepWT.RevF L)

/-! ## The cut game's run against `openImpl` -/

theorem openChains_empty {S Row Dg : Type} {N M : ℕ} (c : Chain S Row Dg M) (row : Fin N → Row) (ys : Ys N M S) :
    V5z.LeafProg.openChains c row ys ∅ = [] := by
  simp [V5z.LeafProg.openChains]

theorem Wc_of_crev (ω : Fin L.maskDim → K) (ys : Ys (nLeaves L) 3 KeccakState) (ds : CDS L)
    (h : crev L rev ds = ∅) : V5z.CutChain.Wc L rev D ω ys ds = [] := by
  unfold V5z.CutChain.Wc
  rw [h, openChains_empty]

/-- **The reference run against `openImpl`**: the core and `mid` against the permutation, the cut or the opening,
then `post` in the simulator's model with the opened leaves' chains programmed. -/
def cutRefO {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (ω : Fin L.maskDim → K)
    (ys : Ys (nLeaves L) 3 KeccakState) (dg : Fin (nLeaves L) → Digest) (Es : PermutationEdges KeccakState) :
    ProbComp Bool :=
  (simulateQ lazyFwd (coreP L dg)).run Es >>= fun p ↦
    (simulateQ lazyRandomPermutationOracles (mid (pubOf L (L.table D ω) p.1))).run p.2 >>= fun q ↦
      match q.1 with
      | .inl b => pure b
      | .inr (st, i) =>
        if cutD L good D (pubOf L (L.table D ω) p.1) i = true then pure false
        else (simulateQ lazyFwd (openT L p.1 i (L.table D ω))).run q.2 >>= fun u ↦
          (simulateQ progOracle (post st u.1)).run' (u.2,
            V5z.LeafProg.openChains keccakChain (rowOf L D ω) ys (rev p.1.1.toArray i u.1))

/-- **The cut game's run against `openImpl`** is `cutRefO`. -/
theorem run_cutG_open {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (ω : Fin L.maskDim → K)
    (ys : Ys (nLeaves L) 3 KeccakState) (dg : Fin (nLeaves L) → Digest) (Es : PermutationEdges KeccakState) :
    (simulateQ (worldImpl (cutOracle L good rev D) ω (V5z.CutChain.Wc L rev D ω ys)) (cutG L mid post dg)).run'
        (Es, cs₀ L) = cutRefO L good D rev mid post ω ys dg Es := by
  set Dc := cutOracle L good rev D
  set Vw := V5z.CutChain.Wc L rev D ω ys
  set t := L.table D ω
  have h1 := run_driveSV Dc ω Vw (coreP L dg) (fun a ↦ (Sum.inl (pubOf L t a) : Commitment ⊕ COut))
    (fun h ↦ ((dg, CPh.commit h) : CDS L)) (fun a ↦ ((dg, CPh.asked a (pubOf L t a)) : CDS L))
    (fun h ↦ Wc_of_crev L D rev ω ys _ rfl)
    (fun h y ↦ cstep_commit L good D t dg h y) (coreP L dg) (qpc L.n) (queryCost_coreP L dg) [] Es rfl
  unfold cutG adaptG
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind]
  simp only [adataQ]
  rw [simulateQ_spec_query]
  change Prod.fst <$> (pure ((Dc.step ω (cs₀ L) (.inl dg)).1, (Es, (Dc.step ω (cs₀ L) (.inl dg)).2)) >>= _) = _
  rw [pure_bind]
  change Prod.fst <$> ((simulateQ (worldImpl Dc ω Vw) (driveA (qpc L.n) (rstep (coreP L dg)
    (fun a ↦ (Sum.inl (pubOf L t a) : Commitment ⊕ COut)) ((dg, CPh.commit []) : CDS L)
    fun a ↦ ((dg, CPh.asked a (pubOf L t a)) : CDS L)).1 >>= _)).run (Es, (rstep (coreP L dg)
    (fun a ↦ (Sum.inl (pubOf L t a) : Commitment ⊕ COut)) ((dg, CPh.commit []) : CDS L)
    fun a ↦ ((dg, CPh.asked a (pubOf L t a)) : CDS L)).2)) = _
  rw [simulateQ_bind, StateT.run_bind, h1, bind_map_left, map_bind]
  unfold cutRefO
  refine bind_congr fun p ↦ ?_
  simp only
  rw [simulateQ_bind, StateT.run_bind]
  erw [run_liftComp_worldImpl_of Dc ω Vw _ _ _ (Wc_of_crev L D rev ω ys _ rfl)]
  rw [bind_map_left, map_bind]
  refine bind_congr fun q ↦ ?_
  obtain ⟨e, E₂⟩ := q
  rcases e with b | ⟨st, i⟩
  · simp
  · simp only
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    change Prod.fst <$> (pure ((Dc.step ω (dg, .asked p.1 (pubOf L t p.1)) (.inr (.inr i))).1,
      (E₂, (Dc.step ω (dg, .asked p.1 (pubOf L t p.1)) (.inr (.inr i))).2)) >>= _) = _
    rw [pure_bind]
    by_cases hc : cutD L good D (pubOf L t p.1) i = true
    · have hs : Dc.step ω (dg, .asked p.1 (pubOf L t p.1)) (.inr (.inr i)) =
          (.inr (.inr none), (dg, .cut p.1 (pubOf L t p.1) i)) := by
        simp [Dc, cutOracle, cstep, hc]
      rw [hs, ite_eq_left_of_eq_true _ _ (eq_true hc)]
      simp [driveA, postC]
    · have hs : Dc.step ω (dg, .asked p.1 (pubOf L t p.1)) (.inr (.inr i)) =
          rstep (openT L p.1 i t) (fun o ↦ (Sum.inr (some o) : Commitment ⊕ COut))
            ((dg, CPh.opening p.1 (pubOf L t p.1) i []) : CDS L)
            (fun o ↦ ((dg, CPh.done p.1 (pubOf L t p.1) i [] o) : CDS L)) := by
        simp [Dc, cutOracle, cstep, hc]
        rfl
      rw [hs, ite_eq_right_of_eq_false _ _ (eq_false hc)]
      have h2 := run_driveGV Dc ω Vw (openT L p.1 i t) (fun o ↦ (Sum.inr (some o) : Commitment ⊕ COut))
        (fun h ↦ ((dg, CPh.opening p.1 (pubOf L t p.1) i h) : CDS L))
        (fun h o ↦ ((dg, CPh.done p.1 (pubOf L t p.1) i h o) : CDS L)) Vw
        (fun o ↦ V5z.LeafProg.openChains keccakChain (rowOf L D ω) ys (rev p.1.1.toArray i o))
        (fun h ↦ Wc_of_crev L D rev ω ys _ rfl) (fun h o ↦ rfl)
        (fun h y ↦ cstep_opening L good D t dg p.1 (pubOf L t p.1) i h y) (openT L p.1 i t) (qpo L.n)
        (queryCost_openT L good D p.1 (pubOf L t p.1) i t (by simpa using hc)) [] E₂ rfl
      let Kc : Option (Commitment ⊕ COut) × PermutationEdges KeccakState × PermutationEdges KeccakState →
          ProbComp Bool := fun r ↦
        match r.1 with
        | some (.inr o) => (simulateQ progOracle (postC post st o)).run' (r.2.1, r.2.2)
        | _ => pure false
      have e : ((simulateQ lazyFwd (openT L p.1 i t)).run E₂ >>= fun u ↦
          (simulateQ progOracle (post st u.1)).run' (u.2,
            V5z.LeafProg.openChains keccakChain (rowOf L D ω) ys (rev p.1.1.toArray i u.1))) =
          ((fun u ↦ (some (Sum.inr (some u.1) : Commitment ⊕ COut), u.2,
            V5z.LeafProg.openChains keccakChain (rowOf L D ω) ys (rev p.1.1.toArray i u.1))) <$>
            (simulateQ lazyFwd (openT L p.1 i t)).run E₂) >>= Kc := by
        rw [bind_map_left]
        rfl
      rw [e, ← h2, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]
      refine bind_congr fun r ↦ ?_
      rcases r with ⟨_ | c | o, E', ds⟩
      · simp
      · simp
      · rw [← StateT.run'_eq]
        exact run'_liftComp_worldImpl_prog Dc ω Vw _ E' ds

/-! ## `adaptHyb`: the mask and the chain answers first -/

/-- A run of the simulator's model, from no programmed edge, of a computation that draws coins only. -/
theorem run'_liftSim_coins {β γ : Type} {X : OracleComp RandomPermutationOracles β} {P : ProbComp β}
    (h : V5z.FlagStep.CoinsOnly X P) (f : β → StateT SimState ProbComp γ) (Es : Edges) :
    (liftSim X >>= f).run' (Es, []) = P >>= fun w ↦ (f w).run' (Es, []) := by
  rw [V5z.StepWT.run'_bind_eq]
  unfold liftSim
  rw [V5z.StepWT.run_simulateQ_progOracle, h Es, Functor.map_map, bind_map_left]

theorem coinsOnly_sampleWords (M : ℕ) : V5z.FlagStep.CoinsOnly (sampleWords M) (sampP M) := by
  have e : sampleWords M = (fun w : List UInt64 ↦ fun j : Fin M ↦ K.ofLane (w.getD j.val 0)) <$>
      (List.range M).mapM fun _ ↦ coinWord := by
    simp only [sampleWords, map_eq_bind_pure_comp]
    rfl
  rw [e, sampP]
  exact V5z.FlagStep.coinsOnly_map (fun Es ↦ V5zCore.PlainZkTable.run_mapM_coinWord Es _) _

theorem run_liftSim_nil {α : Type} (X : OracleComp RandomPermutationOracles α) (Es : Edges) :
    (liftSim X).run (Es, []) = (fun p ↦ (p.1, (p.2, ([] : PermutationEdges KeccakState)))) <$>
      (simulateQ lazyRandomPermutationOracles X).run Es :=
  V5z.StepWT.run_simulateQ_progOracle X Es

/-- **`adaptHyb` after the mask and the chain answers**: the core, `mid`, the hybrid's continuation. -/
def bodyO {σ : Type} (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Es : Edges)
    (ω : Fin L.maskDim → K) (ys' : Array (Array KeccakState)) : ProbComp Bool :=
  (liftSim (coreM L (V5z.digestsOf ys')) >>= fun a ↦ liftSim (mid (pubOf L (L.table D ω) a)) >>= fun e ↦
    V5z.StepWT.hybCont L false good rev D post (ω, (Hd5.sim L.n ys' a.1 a.2, pubOf L (L.table D ω) a), e)).run'
      (Es, [])

theorem adaptHyb_eq_body (hn6 : 6 ≤ L.n) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Es : Edges) :
    V5z.StepWT.adaptHyb L false good rev D mid post Es =
      sampP L.maskDim >>= fun ω ↦ V5z.FlagStep.ysP (nLeaves L) >>= fun ys' ↦
        bodyO L good D rev mid post Es ω ys' := by
  have hht : 2 ^ height L.n = nLeaves L := by
    unfold height nLeaves
    congr 1
    simp only [laneFold, logInvRate]
    omega
  have key : (V5z.StepWT.preOne L true D mid >>= V5z.StepWT.hybCont L false good rev D post) =
      liftSim (sampleWords L.maskDim) >>= fun ω ↦ liftSim (sampleYs (nLeaves L)) >>= fun ys' ↦
        liftSim (coreM L (V5z.digestsOf ys')) >>= fun a ↦ liftSim (mid (pubOf L (L.table D ω) a)) >>= fun e ↦
          V5z.StepWT.hybCont L false good rev D post (ω, (Hd5.sim L.n ys' a.1 a.2, pubOf L (L.table D ω) a), e) := by
    unfold V5z.StepWT.preOne
    simp only [V5z.StepWT.oneCommit, ite_true, simCommit, liftSim, simulateQ_bind, bind_assoc, pure_bind, coreM,
      simQ_levelsM, simQ_oodPointWith, simulateQ_pure, hht]
    rfl
  unfold V5z.StepWT.adaptHyb
  rw [key, run'_liftSim_coins (coinsOnly_sampleWords _)]
  refine bind_congr fun ω ↦ ?_
  rw [run'_liftSim_coins (V5z.FlagStep.coinsOnly_sampleYs _)]
  rfl

/-! ## `bodyO` at the encoded answers is `cutRefO` -/

theorem ysAt_encYs {N : ℕ} (ys : Ys N 3 KeccakState) (i : Fin N) : ysAt (V5z.FlagStep.encYs ys) i.val = ys i := by
  funext k
  simp [ysAt, V5z.FlagStep.encYs, Array.getD_eq_getD_getElem?]
  fin_cases k <;> rfl

/-- **`programOpened` on `revList` programs `openChains`.** -/
theorem chains_eq (hn : L.n ≤ 64) (ω : Fin L.maskDim → K) (ys : Ys (nLeaves L) 3 KeccakState)
    (R : Finset (Fin (nLeaves L))) :
    (revList L R).flatMap (fun i ↦ keccakChain.edges (stackWordFast L.n logInvRate (L.table D ω).toArray i)
      (ysAt (V5z.FlagStep.encYs ys) i)) = V5z.LeafProg.openChains keccakChain (rowOf L D ω) ys R := by
  unfold revList V5z.LeafProg.openChains
  rw [List.flatMap_map]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [V5zCore.PlainZkTable.stackWordFast_rowOf L hn D ω i, ysAt_encYs]

theorem run'_programOpened_bind {γ : Type} (word : Compile.Word) (ys : Array (Array KeccakState)) (R : List ℕ)
    (f : Unit → StateT SimState ProbComp γ) (Es : Edges) :
    (programOpened word ys R >>= f).run' (Es, []) =
      (f ()).run' (Es, R.flatMap (fun i ↦ keccakChain.edges (word i) (ysAt ys i))) := by
  simp [programOpened]

/-- mumbai's prover over the simulator's `π`, from no programmed edge, is `lazyFwd`'s. -/
theorem run_simImpl_nil {α : Type} (X : OracleComp (KeccakState →ₒ KeccakState) α) (Es : Edges) :
    (simulateQ V5z.StepWT.simImpl X).run (Es, []) =
      (fun p ↦ (p.1, (p.2, ([] : PermutationEdges KeccakState)))) <$> (simulateQ lazyFwd X).run Es := by
  induction X using OracleComp.inductionOn generalizing Es with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have ht : (V5z.StepWT.simImpl t).run (Es, []) =
        (fun p ↦ (p.1, (p.2, ([] : PermutationEdges KeccakState)))) <$> (lazyFwd t).run Es := by
      show (simulateQ progOracle (queryPermutation t)).run (Es, []) = _
      rw [V5z.StepWT.run_simulateQ_progOracle]
      congr 1
      simp only [queryPermutation, simulateQ_spec_query]
      rfl
    rw [ht, bind_map_left, map_bind]
    exact bind_congr fun p ↦ ih p.1 p.2

theorem body_eq (hn : L.n ≤ 64) (hvis : V5z.StepWT.MasksInvisibleAt L good) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (Es : Edges)
    (ω : Fin L.maskDim → K) (ys : Ys (nLeaves L) 3 KeccakState) :
    bodyO L good D rev mid post Es ω (V5z.FlagStep.encYs ys) =
      cutRefO L good D rev mid post ω ys (keccakChain.digests ys) Es := by
  unfold bodyO cutRefO
  rw [V5z.StepWT.run'_bind_eq, run_liftSim_nil, bind_map_left, V5z.FlagStep.digestsOf_encYs, ← coreM_eq,
    V5zCore.PlainZkTable.simulateQ_implR]
  refine bind_congr fun p ↦ ?_
  dsimp only
  rw [V5z.StepWT.run'_bind_eq, run_liftSim_nil, bind_map_left]
  refine bind_congr fun q ↦ ?_
  obtain ⟨e, E₂⟩ := q
  rcases e with b | ⟨st, c, claim⟩
  · simp [V5z.StepWT.hybCont, V5z.StepWT.flagOf]
  · dsimp only
    have hcut : V5z.StepWT.flagOf L good D (ω, (Hd5.sim L.n (V5z.FlagStep.encYs ys) p.1.1 p.1.2,
        pubOf L (L.table D ω) p.1), (Sum.inr (st, c, claim) : Bool ⊕ (σ × Commitment × Claim))) =
        cutD L good D (pubOf L (L.table D ω) p.1) (c, claim) := by
      simp only [V5z.StepWT.flagOf]
      exact badOne_table L good D hvis ω _ c claim
    by_cases hc : cutD L good D (pubOf L (L.table D ω) p.1) (c, claim) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      simp [V5z.StepWT.hybCont, hcut, hc]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
      simp only [V5z.StepWT.hybCont, hcut, hc, Bool.false_eq_true, ite_false, V5z.StepWT.hybOpen,
        V5z.StepWT.hybTable_false, bind_assoc, pure_bind]
      rw [show proveClaimWith simPerm nonceFuel ⟨height L.n, stackWordFast L.n logInvRate (L.table D ω).toArray,
          p.1.1.toArray⟩ (L.table D ω).toArray c claim =
          simulateQ V5z.StepWT.simImpl (openT L p.1 (c, claim) (L.table D ω)) from
        V5z.StepWT.proveClaimWith_simImpl _ _ _ _]
      rw [V5z.StepWT.run'_bind_eq, run_simImpl_nil, bind_map_left]
      refine bind_congr fun u ↦ ?_
      rw [run'_programOpened_bind, chains_eq L D hn]
      rfl

/-! ## `HybOpenEq` -/

variable [SampleableType (Fin L.maskDim → K)]

/-- **The cut game's output in the simulator's order is `adaptHyb L false`'s** (`CutChain.HybOpenEq`), for
`6 ≤ n ≤ 64` and masks invisible at the good points. -/
theorem hybOpenEq (hn6 : 6 ≤ L.n) (hn : L.n ≤ 64) (hvis : V5z.StepWT.MasksInvisibleAt L good) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : PermutationEdges KeccakState) :
    V5z.CutChain.HybOpenEq L good rev D mid post E₀ := by
  unfold V5z.CutChain.HybOpenEq
  have e1 : (Prod.snd <$> V5z.EdgeOrder.openExpW ((cutTG L good rev D mid post).toGame.setup D (V5z.CutChain.pc L))
      ((cutTG L good rev D mid post).toGame.G (V5z.CutChain.pc L) V5z.CutChain.Ac) E₀ (cs₀ L)
      ($ᵗ (Fin L.maskDim → K))) =
      (($ᵗ (Fin L.maskDim → K) : ProbComp _) >>= fun ω ↦
        ($ᵗ (Ys (nLeaves L) 3 KeccakState) : ProbComp _) >>= fun ys ↦
          cutRefO L good D rev mid post ω ys (keccakChain.digests ys) E₀) := by
    unfold V5z.EdgeOrder.openExpW
    simp only [map_bind, Functor.map_map, id_map']
    refine bind_congr fun ω ↦ bind_congr fun ys ↦ ?_
    exact run_cutG_open L good D rev mid post ω ys _ E₀
  have hL : Pr{let z ← (V5z.EdgeOrder.openExpW ((cutTG L good rev D mid post).toGame.setup D (V5z.CutChain.pc L))
      ((cutTG L good rev D mid post).toGame.G (V5z.CutChain.pc L) V5z.CutChain.Ac) E₀ (cs₀ L)
      ($ᵗ (Fin L.maskDim → K)))}[z.2 = true] =
      Pr{let b ← (($ᵗ (Fin L.maskDim → K) : ProbComp _) >>= fun ω ↦
        ($ᵗ (Ys (nLeaves L) 3 KeccakState) : ProbComp _) >>= fun ys ↦
          cutRefO L good D rev mid post ω ys (keccakChain.digests ys) E₀)}[b = true] := by
    rw [← e1, prEvent_map]
  rw [hL, adaptHyb_eq_body L good D rev hn6 mid post E₀]
  symm
  refine EvalDistEq.prEvent_eq ?_ _
  refine EvalDistEq.bind (V5zCore.PlainZkTable.sampP_uniform L.maskDim) fun ω ↦ ?_
  refine (EvalDistEq.bind (V5z.FlagStep.ysP_uniform _) fun ys' ↦ EvalDistEq.refl _).trans ?_
  rw [bind_map_left]
  refine EvalDistEq.bind (EvalDistEq.refl _) fun ys ↦ ?_
  rw [body_eq L good D rev hn hvis mid post E₀ ω ys]

/-- **`HybOpenEq` at `W`** (good points `goodW`). -/
theorem hybOpenEq_W [SampleableType (Fin wLayout.maskDim → K)] (rev : V5z.StepWT.RevF wLayout)
    (D : Fin wLayout.dataDim → K) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : PermutationEdges KeccakState) :
    V5z.CutChain.HybOpenEq wLayout V5z.StepWT.goodW rev D mid post E₀ :=
  hybOpenEq wLayout V5z.StepWT.goodW D rev (by rw [V5zCore.wLayout_n]; norm_num)
    (by rw [V5zCore.wLayout_n]; norm_num) V5z.StepWT.masksInvisibleAt_W mid post E₀

/-- **`HybOpenEq` at `T`** (good points `goodT`). -/
theorem hybOpenEq_T [SampleableType (Fin tLayout.maskDim → K)] (rev : V5z.StepWT.RevF tLayout)
    (D : Fin tLayout.dataDim → K) {σ : Type}
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool) (E₀ : PermutationEdges KeccakState) :
    V5z.CutChain.HybOpenEq tLayout V5z.StepWT.goodT rev D mid post E₀ :=
  hybOpenEq tLayout V5z.StepWT.goodT D rev (by rw [V5zCore.tLayout_n]; norm_num)
    (by rw [V5zCore.tLayout_n]; norm_num) V5z.StepWT.masksInvisibleAt_T mid post E₀

end

end V5z.HybOpen

/-- info: 'V5z.HybOpen.hybOpenEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.HybOpen.hybOpenEq

/-- info: 'V5z.HybOpen.hybOpenEq_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.HybOpen.hybOpenEq_W

/-- info: 'V5z.HybOpen.hybOpenEq_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.HybOpen.hybOpenEq_T
