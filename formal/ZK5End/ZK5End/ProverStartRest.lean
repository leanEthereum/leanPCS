-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `ProverStartT`, `ZK5End.NoConfStart`): `T`'s opening with its table-free prefix moved before the
-- fake table (`AdaptGlueT.run_swap`); the prefix's edges met by a leaf's first block with mass `|E| · c64^17` each.
import ZK5End.ProverStartPat
import ZK5End.RankFirstMsg

/-!
# `ProverStartT` from the opening's rest

`tOpenRun_split` (`ZK5End.ProverStart`) writes `T`'s opening before its leaves as the fake table, then the
opening's prefix up to `λ` (`prefixP`, which reads no table), then the rest (`restRun`, the tracked program
`restF` run over the simulator's `π`). The fake table reads no state, so it commutes with the prefix
(`run_swap`). After the prefix, from its state `s'`:

* **an edge of `s'`** (the start's, or one the prefix made) is met by a leaf's first block with mass
  `|E| · c64^17` (`prEvent_tabT_fixed`, the fake table's mask uniform on its fibre, `blockFreeT`), at most `Lb` of
  them on all `2^23` leaves;
* **a new edge of the rest**: **`RestStartT δr`**, the statement about `restRun` alone, from any state of at most
  `Lb` edges and any sponge after `λ` (its queue empty), the table drawn first.

**`proverStartT_of_rest : RestStartT δr → ProverStartT (δP δr)`**, `δP δr Lb = Lb · 2^23 · |E| · c64^17 + δr Lb`.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.Protocol.Compile (Sponge)
open PcsQuotient PcsQuotient5 V5zCore
open PcsQuotient.EndToEnd (c64)
open PcsQuotient.EndToEnd.FProg (interpWith interpWith_bind)
open MerkleHide.KeccakLeaf (keccakChain)
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT.GlueW

noncomputable section

/-! ### The fake table and the rest -/

/-- **`T`'s fake table on the mask draw `r`**: the fake data with the claim's value, the mask moved onto the
answer `cT.ood` at `T`'s out-of-domain point `th.2.2`. -/
def tabT (th : TH) (cT : Commitment) (clT : Claim) (r : Fin tLayout.maskDim → K) : Array K :=
  tbT (fakeData tLayout clT.point clT.value) th.2.2 cT.ood r

/-- **The opening after `λ`** on the table `table`, from the prefix's output `pre`: the tracked rest over the
simulator's `π`. -/
def restRun (th : TH) (cT : Commitment) (clT : Claim) (pre : Sponge × List E × E) (table : Array K) :
    StateT SimState ProbComp (Option Compile.Proof) :=
  interpWith simPerm (V5z.Tracked.restF simPerm nonceFuel (treeT th table) table cT clT pre)

/-- **The rest's event** from the state `s`, the mask draw `r`: the run ends with at most `Lb` edges, and an
opened leaf's first input is a new edge's input. -/
def RestEvent (th : TH) (cT : Commitment) (clT : Claim) (s : SimState) (Lb : ℕ)
    (r : Fin tLayout.maskDim → K) (z : Option Compile.Proof × SimState) : Prop :=
  (z.2.1 ++ z.2.2).length ≤ Lb ∧
    ∃ i ∈ revList tLayout (revOpen tLayout th.2.1.toArray (cT, clT) z.1),
    ∃ e ∈ z.2.1 ++ z.2.2, e ∉ s.1 ++ s.2 ∧
      keccakChain.start (stackWordFast tLayout.n logInvRate (tabT th cT clT r) i) = e.1

/-- **The rest's start is good**: the queue empty after `λ`; the claim on `28` coordinates at a good point
(`goodT`); `T`'s out-of-domain point `th.2.2` (where the fake table's mask is moved onto the answer) away from the
rank lemma's degenerate set (`GT2`), and the opening's out-of-domain point `pre.2.1` that same point. These are what
the first message's rank lemma (`rank_firstMsg_hyb_T`) needs. -/
def GoodPre (th : TH) (cT : Commitment) (clT : Claim) (pre : Sponge × List E × E) : Prop :=
  pre.1.pending = [] ∧ clT.point.length = tLayout.n ∧ goodT clT.point ∧ GT2 th.2.2 ∧ pre.2.1 = th.2.2

/-- **`T`'s opening starts well from `s`**: the claim on `28` coordinates at a good point, `T`'s out-of-domain point
outside `GT2`'s degenerate set, and the opening's prefix (its out-of-domain point recomputed from the root,
`oodPointWith`) returns that point from `s` on its whole support (the commitment's calls are edges of `s`). -/
def GoodTH (th : TH) (cT : Commitment) (clT : Claim) (s : SimState) : Prop :=
  clT.point.length = tLayout.n ∧ goodT clT.point ∧ GT2 th.2.2 ∧
    ∀ w ∈ support ((V5z.Tracked.prefixP simPerm (rootT th) cT clT).run s), w.1.2.1 = th.2.2

/-- **`ProverStartT` from a good start** (`GoodTH`): the same bound, for the starts where `T`'s opening is
well-formed. -/
def ProverStartT' (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ (th : TH) (cT : Commitment) (clT : Claim) (s : SimState) (Lb : ℕ), GoodTH th cT clT s →
    (s.1 ++ s.2).length ≤ Lb →
    Pr{let z ← (tOpenRun th cT clT).run s}[(z.2.1 ++ z.2.2).length ≤ Lb ∧
      ∃ i ∈ revList tLayout (revOpen tLayout th.2.1.toArray (cT, clT) z.1.2),
      ∃ e ∈ z.2.1 ++ z.2.2, e ∉ s.1 ++ s.2 ∧
        keccakChain.start (stackWordFast tLayout.n logInvRate z.1.1 i) = e.1] ≤ δ Lb

/-- **The rest does not make an opened leaf's first input** (what is left of `ProverStartT`): from any state of at
most `Lb` edges and any good start after `λ` (`GoodPre`), the fake table's mask drawn, then the rest, the event
`RestEvent` has probability at most `δr Lb`. -/
def RestStartT (δr : ℕ → ℝ≥0∞) : Prop :=
  ∀ (th : TH) (cT : Commitment) (clT : Claim) (pre : Sponge × List E × E) (s : SimState) (Lb : ℕ),
    GoodPre th cT clT pre → (s.1 ++ s.2).length ≤ Lb →
    Pr{let rz ← (do
        let r ← wordsDist tLayout.maskDim
        let z ← (restRun th cT clT pre (tabT th cT clT r)).run s
        pure (r, z))}[RestEvent th cT clT s Lb rz.1 rz.2] ≤ δr Lb

/-! ### The pieces' facts -/

theorem run_fakeTable_tab (th : TH) (cT : Commitment) (clT : Claim) (s : SimState) :
    (liftSim (fakeTable tLayout clT th.2.2 cT.ood)).run s = (fun r ↦ (tabT th cT clT r, s)) <$>
      wordsDist tLayout.maskDim :=
  run_fakeTable tLayout clT th.2.2 cT.ood s

theorem fakeTable_indep (th : TH) (cT : Commitment) (clT : Claim) :
    PcsQuotient.EndToEnd.StateIndep (liftSim (fakeTable tLayout clT th.2.2 cT.ood))
      (tabT th cT clT <$> wordsDist tLayout.maskDim) := fun s ↦ by
  rw [run_fakeTable_tab, Functor.map_map]

theorem runFrom_simPerm (fuel : ℕ) {α β : Type} (P : Compile.Prog α) (S : Option (Script β)) (sp : Sponge)
    (cs : List Tree) :
    runFrom simPerm fuel P S sp cs = liftSim (runFrom queryPermutation fuel P S sp cs) :=
  (V5z.StepWT.runFrom_hom (simHom progOracle) queryPermutation fuel P S sp cs).symm

/-- **The rest is a model computation run in the simulator's model**, so it only adds edges of its own. -/
theorem restRun_grow (th : TH) (cT : Commitment) (clT : Claim) (pre : Sponge × List E × E) (table : Array K)
    (s : SimState) :
    ∀ z ∈ support ((restRun th cT clT pre table).run s), s.1 <:+ z.2.1 ∧ z.2.2 = s.2 := by
  intro z hz
  unfold restRun V5z.Tracked.restF at hz
  rw [interpWith_bind, V5z.Tracked.interpWith_runF, runFrom_simPerm] at hz
  simp only [PcsQuotient.EndToEnd.FProg.interpWith, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact liftSim_grow _ s w hw

/-- **A squeeze empties the queue.** -/
theorem squeeze_pending (P : KeccakState → StateT SimState ProbComp KeccakState) (sp : Sponge) (s : SimState) :
    ∀ p ∈ support ((Compile.squeeze P sp).run s), p.1.2.pending = [] := by
  intro p hp
  simp only [Compile.squeeze, Compile.duplex, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hp
  obtain ⟨a, ⟨x, -, rfl⟩, rfl⟩ := hp
  rfl

/-- **The prefix ends with the queue empty.** -/
theorem prefixP_pending (root : Digest) (cT : Commitment) (clT : Claim) (s : SimState) :
    ∀ w ∈ support ((V5z.Tracked.prefixP simPerm root cT clT).run s), w.1.1.pending = [] := by
  intro w hw
  simp only [V5z.Tracked.prefixP, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨a1, -, a2, -, a3, -, a4, -, a5, ha5, rfl⟩ := hw
  exact squeeze_pending simPerm _ _ a5 ha5

/-- **The edges `l` against the fake table**: some leaf's first input is one's input with probability at most
`|l| · 2^23 · |E| · c64^17`. -/
theorem prEvent_tabT_fixed (th : TH) (cT : Commitment) (clT : Claim) (l : List (KeccakState × KeccakState)) :
    Pr{let r ← wordsDist tLayout.maskDim}[∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ e ∈ l,
      keccakChain.start (stackWordFast tLayout.n logInvRate (tabT th cT clT r) i) = e.1] ≤
      l.length * ((2 ^ height tLayout.n : ℕ) * (Fintype.card E * c64 ^ 17)) := by
  unfold tabT tbT
  calc _ ≤ ∑ i ∈ Finset.range (2 ^ height tLayout.n), Pr{let r ← wordsDist tLayout.maskDim}[∃ e ∈ l,
          keccakChain.start (stackWordFast tLayout.n logInvRate (tLayout.table (fakeData tLayout clT.point clT.value)
            (fixMask tLayout (fakeData tLayout clT.point clT.value) th.2.2 cT.ood r)).toArray i) = e.1] :=
        prEvent_exists_finset_le _ _ _
    _ ≤ ∑ _i ∈ Finset.range (2 ^ height tLayout.n), (l.length : ℝ≥0∞) * (Fintype.card E * c64 ^ 17) := by
        refine Finset.sum_le_sum fun i hi ↦ prEvent_exists_mem_list_le _ _ _ fun e _ ↦ ?_
        have hi' : i < V5zCore.PlainZkTable.nLeaves tLayout := by
          rw [nLeaves_T]
          exact Finset.mem_range.1 hi
        exact prEvent_start_le tLayout tLayout_n_le _ th.2.2 cT.ood hi'
          (V5zCore.PlainZkTable.blockFreeT ⟨i, hi'⟩) e.1
    _ = l.length * ((2 ^ height tLayout.n : ℕ) * (Fintype.card E * c64 ^ 17)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ### `ProverStartT` from the rest -/

/-- **`ProverStartT`'s bound from the rest's**: the prefix's state, at most `Lb` edges, against the `2^23` leaves'
first blocks, and the rest's own (`δr Lb`). -/
def δP (δr : ℕ → ℝ≥0∞) (Lb : ℕ) : ℝ≥0∞ :=
  Lb * ((2 ^ height tLayout.n : ℕ) * (Fintype.card E * c64 ^ 17)) + δr Lb

theorem δP_mono {δr : ℕ → ℝ≥0∞} (h : Monotone δr) : Monotone (δP δr) := fun a b hab ↦ by
  unfold δP
  gcongr
  exact h hab

/-- The rest's run after the mask draw, as `RestStartT` has it, mapped onto `tOpenRun`'s outcome. -/
theorem rest_after_mask (th : TH) (cT : Commitment) (clT : Claim) (pre : Sponge × List E × E) (s : SimState) :
    (liftSim (fakeTable tLayout clT th.2.2 cT.ood) >>= fun table ↦
        interpWith simPerm (V5z.Tracked.restF simPerm nonceFuel (treeT th table) table cT clT pre) >>= fun oT ↦
          (pure (table, oT) : StateT SimState ProbComp _)).run s =
      (fun rz : (Fin tLayout.maskDim → K) × (Option Compile.Proof × SimState) ↦
        ((tabT th cT clT rz.1, rz.2.1), rz.2.2)) <$> (do
        let r ← wordsDist tLayout.maskDim
        let z ← (restRun th cT clT pre (tabT th cT clT r)).run s
        pure (r, z)) := by
  rw [StateT.run_bind, run_fakeTable_tab, bind_map_left]
  simp only [restRun, StateT.run_bind, StateT.run_pure, map_bind, map_pure]

set_option linter.constructorNameAsVariable false in
/-- **`ProverStartT'` from `RestStartT`.** -/
theorem proverStartT_of_rest {δr : ℕ → ℝ≥0∞} (hR : RestStartT δr) : ProverStartT' (δP δr) := by
  intro th cT clT s Lb hG hs
  rw [tOpenRun_split]
  rw [((run_swap (fakeTable_indep th cT clT) (V5z.Tracked.prefixP simPerm (rootT th) cT clT)
    (fun table pre ↦ interpWith simPerm (V5z.Tracked.restF simPerm nonceFuel (treeT th table) table cT clT pre) >>=
      fun oT ↦ (pure (table, oT) : StateT SimState ProbComp _))
    s).prEvent_eq _)]
  rw [StateT.run_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw ↦ ?_
  rcases w with ⟨pre, s'⟩
  have hpend : GoodPre th cT clT pre :=
    ⟨prefixP_pending (rootT th) cT clT s _ hw, hG.1, hG.2.1, hG.2.2.1, hG.2.2.2 _ hw⟩
  rw [rest_after_mask, prEvent_map]
  by_cases hs' : (s'.1 ++ s'.2).length ≤ Lb
  · calc _ ≤ Pr{let rz ← (do
            let r ← wordsDist tLayout.maskDim
            let z ← (restRun th cT clT pre (tabT th cT clT r)).run s'
            pure (r, z))}[
            (∃ i ∈ Finset.range (2 ^ height tLayout.n), ∃ e ∈ s'.1 ++ s'.2,
              keccakChain.start (stackWordFast tLayout.n logInvRate (tabT th cT clT rz.1) i) = e.1) ∨
            RestEvent th cT clT s' Lb rz.1 rz.2] := by
          refine prEvent_mono _ _ _ fun rz h ↦ ?_
          dsimp only at h
          obtain ⟨hL, i, hi, e, he, hes, heq⟩ := h
          by_cases hes' : e ∈ s'.1 ++ s'.2
          · exact Or.inl ⟨i, Finset.mem_range.2 (nLeaves_T ▸ lt_of_mem_revList hi), e, hes', heq⟩
          · exact Or.inr ⟨hL, i, hi, e, he, hes', heq⟩
      _ ≤ _ + _ := prEvent_or_le _ _ _
      _ ≤ (s'.1 ++ s'.2).length * ((2 ^ height tLayout.n : ℕ) * (Fintype.card E * c64 ^ 17)) + δr Lb := by
          refine add_le_add ?_ (hR th cT clT pre s' Lb hpend hs')
          refine (prEvent_bind_le_of_imp _ _ _ (fun r ↦ ∃ i ∈ Finset.range (2 ^ height tLayout.n),
            ∃ e ∈ s'.1 ++ s'.2, keccakChain.start (stackWordFast tLayout.n logInvRate (tabT th cT clT r) i) = e.1)
            fun r b hb hP ↦ ?_).trans (prEvent_tabT_fixed th cT clT _)
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb
          obtain ⟨z, -, rfl⟩ := hb
          dsimp only at hP
          exact hP
      _ ≤ δP δr Lb := by
          unfold δP
          exact add_mul_le hs' _ _
  · refine le_trans (prEvent_mono_of_support _ _ (fun _ ↦ False) fun rz hrz h ↦ ?_) (pr_false_le _ _)
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hrz
    obtain ⟨r, -, z, hz, rfl⟩ := hrz
    obtain ⟨h1, h2⟩ := restRun_grow th cT clT pre _ s' z hz
    have := h1.length_le
    apply hs'
    have hL := h.1
    simp only [List.length_append] at hL ⊢
    rw [h2] at hL
    omega

end

end V5z.StepWT.GlueW

/-- info: 'V5z.StepWT.GlueW.proverStartT_of_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.GlueW.proverStartT_of_rest
