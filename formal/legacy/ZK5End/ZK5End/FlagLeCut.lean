-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1): the cut game's flag in the simulator's order is at most C1's flag of the
-- opening's bad histories (`CutChain.FlagLeCut`); the identical-until-bad support invariant is leanerVM `common`'s
-- `forall_mem_support_run_of_bad`, the drive follows `CutGame.run_driveS`.
import ZK5End.CutChain

/-!
# The cut game's flag is C1's flag: `flagLeCut`

The flagged cut game (`openFlagExp`) raises its flag at a bad step (`CutGame.badC`): the opened rows not shown
(`RowsAt` fails) or a step to a state that is not good. The commitment's states are always good (`goodC_idle`,
`goodC_commit`, `goodC_asked`, `goodC_cut`, the masks moving every first block, `hsurj`), and the opening's states
are good where `GoodVD` holds (`goodC_opening`, `goodC_done`). So, for a history predicate `bad` with
`¬ bad → RowsAt` (`hrows`) and `¬ GoodVD → bad` (`hbad`), a flagged run's opening state carries a bad prefix of its
answers (`flagged_phi`, a support invariant).

The opening's answers are those of the honest opening driven through the lazily sampled permutation (`run_driveO`:
`driveA` is `drvS`, the moves of the computation driven over one function), and the permutation's fixed edges
`Wc` lie behind it only after the opening (`prEvent_run_absorb`). After the leaf digests, the run is the commitment's
core, `mid`, the cut and the opening driven (`plainObs_eq`), which is C1's flag run (`preOne L true` then
`badCont … (flagOpen L bad (qpo L.n))`) with the mask and the chain answers uniform (`right_eq`).

**`flagLeCut`**: `FlagLeCut L good rev D mid post E₀ bad`, given `hsurj`, the masks invisible at the good points,
`hrows`, `hbad`, and `bad` reading the committed handle through its levels and point only (`hw`).
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient V5zCore
open V5zCore.PlainZkTable (nLeaves rowOf TGame pBlock qpc qpo ADQ ADA rstep driveA adataQ advance head lazyFwd
  adaptG)
open V5z.FlagStep (pE coreP pubOf)
open V5z.CutGame V5z.CutCouple
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.CutChain

noncomputable section

/-! ## Driving moves over one function -/

section Drv

variable {Out : Type}

/-- **Driving a move function over one function**: at most `k` calls from the answers `h`, the output (none if out
of calls) and the final answers (`StepWT.drv` before the simulator's `π`). -/
def drvS (nxt : List KeccakState → KeccakState ⊕ Out) :
    ℕ → List KeccakState → OracleComp (KeccakState →ₒ KeccakState) (Option Out × List KeccakState)
  | 0, h => pure ((nxt h).getRight?, h)
  | k + 1, h =>
    match nxt h with
    | .inr o => pure (some o, h)
    | .inl x => V5z.StepWT.callS x >>= fun y ↦ drvS nxt k (h ++ [y])

theorem drv_eq_simulateQ (nxt : List KeccakState → KeccakState ⊕ Out) :
    ∀ (k : ℕ) (h : List KeccakState), V5z.StepWT.drv nxt k h = simulateQ V5z.StepWT.simImpl (drvS nxt k h)
  | 0, h => by simp [V5z.StepWT.drv_zero, drvS]
  | k + 1, h => by
    rcases hn : nxt h with x | o
    · rw [V5z.StepWT.drv_succ_call nxt k h x hn]
      simp only [drvS, hn, simulateQ_bind, V5z.StepWT.simulateQ_callS, drv_eq_simulateQ nxt k]
    · rw [V5z.StepWT.drv_succ_out nxt k h o hn]
      simp [drvS, hn]

theorem simulateQ_prog_qP {α : Type} (Y : OracleComp (KeccakState →ₒ KeccakState) α) :
    simulateQ progOracle (simulateQ qP Y) = simulateQ V5z.StepWT.simImpl Y := by
  induction Y using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    rfl

end Drv

/-! ## The game's drive is `drvS` -/

section Drive

variable {Ω DS I P Out' : Type} {N : ℕ}

/-- **Driving the oracle through a phase is driving its moves**, the final state kept: the stop state at the
output, the run state out of calls. -/
theorem run_driveO (Dt : DataOracle Ω DS (ADQ N I) (ADA P Out') N) (ω : Ω) {β : Type}
    (c : OracleComp (KeccakState →ₒ KeccakState) β) (g : β → P ⊕ Out') (run : List KeccakState → DS)
    (stop : List KeccakState → β → DS)
    (hstep : ∀ h y, Dt.step ω (run h) (.inr (.inl y)) =
      rstep (advance c (h ++ [y])) g (run (h ++ [y])) (stop (h ++ [y]))) :
    ∀ (k : ℕ) (h : List KeccakState) (E : PermutationEdges KeccakState),
      (simulateQ (worldImpl Dt ω fun _ ↦ [])
          (driveA (N := N) (I := I) k (rstep (advance c h) g (run h) (stop h)).1)).run
          (E, (rstep (advance c h) g (run h) (stop h)).2) =
        (fun p ↦ (p.1.1.map g, (p.2, match p.1.1 with
            | some b => stop p.1.2 b
            | none => run p.1.2))) <$>
          (simulateQ lazyFwd (drvS (fun h ↦ head (advance c h)) k h)).run E := by
  intro k
  induction k with
  | zero =>
    intro h E
    unfold rstep
    rcases hh : head (advance c h) with x | b
    · simp [driveA, drvS, hh]
    · simp [driveA, drvS, hh]
  | succ k ih =>
    intro h E
    unfold rstep
    rcases hh : head (advance c h) with x | b
    · simp only [driveA, fwd, drvS, hh, V5z.StepWT.callS]
      rw [run_query_bind, run_query_bind]
      erw [worldImpl_inl_run]
      rw [bind_map_left, map_bind]
      refine bind_congr fun p ↦ ?_
      simp only [adataQ]
      rw [run_query_bind]
      have hd : (worldImpl Dt ω (fun _ ↦ []) (Sum.inr (Sum.inr (Sum.inl p.1)))).run (p.2, run h) =
          pure ((Dt.step ω (run h) (.inr (.inl p.1))).1, (p.2, (Dt.step ω (run h) (.inr (.inl p.1))).2)) := rfl
      rw [hd, pure_bind, hstep]
      exact ih (h ++ [(show KeccakState from p.1)]) p.2
    · simp [driveA, drvS, hh]

end Drive

/-! ## Absorbing states -/

/-- **A state component frozen on an absorbing set**: two implementations that agree off `B`, and that keep `B` and
the observation `f` on `B`, give every event of the final observation the same probability. -/
theorem prEvent_run_absorb {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ β α : Type}
    (impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)) (B : σ → Prop) (f : σ → β)
    (hagree : ∀ t s, ¬ B s → (impl₁ t).run s = (impl₂ t).run s)
    (hkeep₁ : ∀ t s, B s → ∀ z ∈ support ((impl₁ t).run s), B z.2 ∧ f z.2 = f s)
    (hkeep₂ : ∀ t s, B s → ∀ z ∈ support ((impl₂ t).run s), B z.2 ∧ f z.2 = f s)
    (P : β → Prop) (oa : OracleComp spec α) (s : σ) :
    Pr{let z ← (simulateQ impl₁ oa).run s}[P (f z.2)] = Pr{let z ← (simulateQ impl₂ oa).run s}[P (f z.2)] := by
  have key : ∀ (impl : QueryImpl spec (StateT σ ProbComp)),
      (∀ t s', B s' → ∀ z ∈ support ((impl t).run s'), B z.2 ∧ f z.2 = f s') →
      ∀ (ob : OracleComp spec α) (s : σ), B s →
        Pr{let z ← (simulateQ impl ob).run s}[P (f z.2)] = Pr{let z ← (simulateQ impl ob).run s}[P (f s)] := by
    intro impl hk ob s hB
    refine prEvent_congr_of_support _ _ _ fun z hz ↦ ?_
    have := Common.forall_mem_support_run_of_bad impl (fun s' ↦ B s' ∧ f s' = f s)
      (fun t s' hs' z hz ↦ ⟨(hk t s' hs'.1 z hz).1, (hk t s' hs'.1 z hz).2.trans hs'.2⟩) ob ⟨hB, rfl⟩ z hz
    rw [this.2]
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind t k ih =>
    by_cases hB : B s
    · rw [key impl₁ hkeep₁ _ s hB, key impl₂ hkeep₂ _ s hB]
      by_cases hp : P (f s)
      · rw [prEvent_const_of_lossless _ (prEvent_true_eq_one _) hp,
          prEvent_const_of_lossless _ (prEvent_true_eq_one _) hp]
      · rw [prEvent_const_of_not _ hp, prEvent_const_of_not _ hp]
    · rw [run_query_bind, run_query_bind, hagree t s hB, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
      exact tsum_congr fun p ↦ by rw [ih p.1 p.2]

variable (L : V5zCore.Layout) (good : List E → Prop) (rev : V5z.StepWT.RevF L) (D : Fin L.dataDim → K) {σ : Type}
  (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
  (post : σ → Option Compile.Proof → OracleComp RandomPermutationOracles Bool)
  (bad : SimPre → Commitment → Claim → List KeccakState → Prop)

/-! ## The flag's invariant -/

/-- **An opening state with a bad prefix**: during or after the opening, its answers so far have a bad prefix, the
committed handle read off the core's output by `W`. -/
def PhiW (W : V5z.FlagStep.Lv → SimPre) (ds : CDS L) : Prop :=
  ∃ (dg : Fin (nLeaves L) → Digest) (a : V5z.FlagStep.Lv) (com : Commitment) (i : CI) (h : List KeccakState),
    V5z.StepWT.anyBad (bad (W a) i.1 i.2) h ∧ (ds = (dg, .opening a com i h) ∨ ∃ o, ds = (dg, .done a com i h o))

theorem anyBad_self (b : List KeccakState → Prop) (h : List KeccakState) (hb : b h) : V5z.StepWT.anyBad b h :=
  ⟨h.length, le_rfl, by rwa [List.take_length]⟩

theorem phi_oStep (W : V5z.FlagStep.Lv → SimPre) (t : Table L.n) (dg : Fin (nLeaves L) → Digest)
    (a : V5z.FlagStep.Lv) (com : Commitment) (i : CI) (h : List KeccakState)
    (hb : V5z.StepWT.anyBad (bad (W a) i.1 i.2) h) : PhiW L bad W (oStep L t dg a com i h).2 := by
  unfold oStep rstep
  split
  · exact ⟨dg, a, com, i, h, hb, .inl rfl⟩
  · exact ⟨dg, a, com, i, h, hb, .inr ⟨_, rfl⟩⟩

/-- A state with a bad prefix keeps one. -/
theorem phi_step (W : V5z.FlagStep.Lv → SimPre) (t : Table L.n) (s : CDS L) (d : CDQ L)
    (hp : PhiW L bad W s) : PhiW L bad W (cstep L good D t s d).2 := by
  obtain ⟨dg, a, com, i, h, hab, rfl | ⟨o, rfl⟩⟩ := hp
  · rcases d with dg' | y | i'
    · exact ⟨dg, a, com, i, h, hab, .inl rfl⟩
    · rw [cstep_opening']
      exact phi_oStep L bad W t dg a com i (h ++ [y]) (V5z.StepWT.anyBad_append _ hab _)
    · exact ⟨dg, a, com, i, h, hab, .inl rfl⟩
  · rcases d with dg' | y | i' <;> exact ⟨dg, a, com, i, h, hab, .inr ⟨o, rfl⟩⟩

variable [SampleableType (Fin L.maskDim → K)]

theorem goodC_oStep (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (a : V5z.FlagStep.Lv) (com : Commitment)
    (i : CI) (h : List KeccakState) (hg : V5z.StepWT.GoodVD L rev D (mkW L a) i.1 i.2 h) :
    goodC L rev D (oStep L t dg a com i h).2 := by
  unfold oStep rstep
  split
  · exact goodC_opening L rev D dg a com i h hg
  · exact goodC_done L rev D dg a com i h _ hg

variable (hsurj : ∀ i : Fin (nLeaves L), ∀ τ : Fin 17 → K, ∃ ρ, firstBlock (L.maskOf ρ) i.val = τ)
  (hrows : ∀ w c claim h, ¬ bad w c claim h → V5z.StepWT.RowsAt L rev w c claim h)
  (hbad : ∀ w c claim h, ¬ V5z.StepWT.GoodVD L rev D w c claim h → bad w c claim h)

include hsurj hrows hbad in
/-- **A bad step from a good state** lands in an opening state with a bad prefix. -/
theorem phi_of_badC (t : Table L.n) (s : CDS L) (d : CDQ L) (hg : goodC L rev D s)
    (hb : badC L good rev D s d) : PhiW L bad (mkW L) (cstep L good D t s d).2 := by
  have key : ∀ (a : V5z.FlagStep.Lv) (i : CI) (h : List KeccakState),
      (¬ V5z.StepWT.RowsAt L rev (mkW L a) i.1 i.2 h ∨ ¬ V5z.StepWT.GoodVD L rev D (mkW L a) i.1 i.2 h) →
        V5z.StepWT.anyBad (bad (mkW L a) i.1 i.2) h := by
    intro a i h hh
    refine anyBad_self _ _ ?_
    by_contra hn
    rcases hh with hh | hh
    · exact hh (hrows _ _ _ _ hn)
    · exact hn (hbad _ _ _ _ hh)
  obtain ⟨dg, ph⟩ := s
  rcases hb with hr | ⟨ω', -, hng⟩
  · rcases ph with _ | h | ⟨a, com⟩ | ⟨a, com, i⟩ | ⟨a, com, i, h⟩ | ⟨a, com, i, h, o⟩ <;>
      rcases d with dg' | y | i' <;> simp only [rowsBad] at hr
    · rw [cstep_asked, if_neg (by simp [hr.1])]
      exact phi_oStep L bad (mkW L) t dg a com i' [] (key a i' [] (.inl hr.2))
    · rw [cstep_opening']
      exact phi_oStep L bad (mkW L) t dg a com i (h ++ [y]) (key a i (h ++ [y]) (.inl hr))
  · rcases ph with _ | h | ⟨a, com⟩ | ⟨a, com, i⟩ | ⟨a, com, i, h⟩ | ⟨a, com, i, h, o⟩ <;>
      rcases d with dg' | y | i'
    all_goals first
      | exact absurd hg hng
      | skip
    · rw [cstep_start] at hng
      unfold rstep at hng
      split at hng
      · exact absurd (goodC_commit L rev D hsurj _ _) hng
      · exact absurd (goodC_asked L rev D hsurj _ _ _) hng
    · rw [cstep_commit] at hng
      unfold rstep at hng
      split at hng
      · exact absurd (goodC_commit L rev D hsurj _ _) hng
      · exact absurd (goodC_asked L rev D hsurj _ _ _) hng
    · rw [cstep_asked] at hng
      split_ifs at hng with hc
      · exact absurd (goodC_cut L rev D hsurj _ _ _ _) hng
      · rw [cstep_asked, if_neg hc]
        exact phi_oStep L bad (mkW L) t dg a com i' [] (key a i' [] (.inr fun hv ↦ hng
          (goodC_oStep L rev D _ dg a com i' [] hv)))
    · rw [cstep_opening'] at hng ⊢
      exact phi_oStep L bad (mkW L) t dg a com i (h ++ [y]) (key a i (h ++ [y]) (.inr fun hv ↦ hng
        (goodC_oStep L rev D _ dg a com i (h ++ [y]) hv)))

/-- **The flagged game's invariant** at the mask `ω`: unflagged, the state is good and reached by `ω`; flagged,
it is an opening state with a bad prefix. -/
def InvF (ω : Fin L.maskDim → K) (s : CDS L × Option (CDS L)) : Prop :=
  (s.2 = none → goodC L rev D s.1 ∧ reachC L D s.1 ω) ∧ (s.2.isSome = true → PhiW L bad (mkW L) s.1)

include hsurj hrows hbad in
theorem invF_step (ω : Fin L.maskDim → K) (s : CDS L × Option (CDS L)) (d : CDQ L) (hs : InvF L rev D bad ω s) :
    InvF L rev D bad ω (((cutTG L good rev D mid post).flag (Bc L good rev D)).step (pc L) (L.table D ω) s d).2 := by
  obtain ⟨ds, f⟩ := s
  rcases f with _ | df
  · obtain ⟨hg, hr⟩ := hs.1 rfl
    by_cases hb : badC L good rev D ds d
    · have e : (((cutTG L good rev D mid post).flag (Bc L good rev D)).step (pc L) (L.table D ω) (ds, none) d).2 =
          ((cstep L good D (L.table D ω) ds d).2, some ds) := by
        simp only [TGame.flag, cutTG, Bc]
        rw [if_pos hb]
      rw [e]
      exact ⟨fun h ↦ by simp at h, fun _ ↦ phi_of_badC L good rev D bad hsurj hrows hbad _ ds d hg hb⟩
    · have e : (((cutTG L good rev D mid post).flag (Bc L good rev D)).step (pc L) (L.table D ω) (ds, none) d).2 =
          ((cstep L good D (L.table D ω) ds d).2, none) := by
        simp only [TGame.flag, cutTG, Bc]
        rw [if_neg hb]
      rw [e]
      exact ⟨fun _ ↦ ⟨by_contra fun hn ↦ hb (.inr ⟨ω, hr, hn⟩), reach_step L good D ω ds d hr⟩,
        fun h ↦ by cases h⟩
  · have e : (((cutTG L good rev D mid post).flag (Bc L good rev D)).step (pc L) (L.table D ω) (ds, some df) d).2 =
        ((cstep L good D (L.table D ω) ds d).2, some df) := by
      simp only [TGame.flag, cutTG]
    rw [e]
    exact ⟨fun h ↦ by simp at h, fun _ ↦ phi_step L good D bad (mkW L) _ ds d (hs.2 rfl)⟩

include hsurj hrows hbad in
/-- **A flagged run ends in an opening state with a bad prefix.** -/
theorem flagged_phi (ω : Fin L.maskDim → K) (ys : Ys (nLeaves L) 3 KeccakState) (E₀ : PermutationEdges KeccakState) :
    ∀ z ∈ support ((simulateQ (implFlagV (cutTG L good rev D mid post) (Bc L good rev D) D (pc L) ω
        (Wc L rev D ω ys)) (cutG L mid post (keccakChain.digests ys))).run (E₀, (cs₀ L, none))),
      (cutTG L good rev D mid post).Flagged z.2 → PhiW L bad (mkW L) z.2.2.1 := by
  intro z hz hf
  refine (Common.forall_mem_support_run_of_bad _
    (fun st : (cutTG L good rev D mid post).FState ↦ InvF L rev D bad ω st.2) ?_ _ (s₀ := (E₀, (cs₀ L, none)))
    ⟨fun _ ↦ ⟨goodC_idle L rev D hsurj _, True.intro⟩, fun h ↦ by cases h⟩ z hz).2 hf
  intro t st hst z hz
  rcases t with t | d
  · change InvF L rev D bad ω z.2.2
    rw [worldImpl_inl_sndV _ _ _ t st z hz]
    exact hst
  · simp only [implFlagV, worldImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact invF_step L good rev D mid post bad hsurj hrows hbad ω st.2 d hst

/-! ## The flag on the plain run -/

/-- **A done state.** -/
def IsDone (ds : CDS L) : Prop :=
  ∃ (dg : Fin (nLeaves L) → Digest) (a : V5z.FlagStep.Lv) (com : Commitment) (i : CI) (h : List KeccakState)
    (o : Option Compile.Proof), ds = (dg, .done a com i h o)

theorem crev_of_not_done (ds : CDS L) (hd : ¬ IsDone L ds) : crev L rev ds = ∅ := by
  obtain ⟨dg, ph⟩ := ds
  rcases ph with _ | h | ⟨a, com⟩ | ⟨a, com, i⟩ | ⟨a, com, i, h⟩ | ⟨a, com, i, h, o⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd ⟨dg, a, com, i, h, o, rfl⟩ hd

theorem Wc_of_not_done (ω : Fin L.maskDim → K) (ys : Ys (nLeaves L) 3 KeccakState) (ds : CDS L)
    (hd : ¬ IsDone L ds) : Wc L rev D ω ys ds = [] := by
  unfold Wc V5z.LeafProg.openChains
  rw [crev_of_not_done L rev ds hd]
  simp

/-- **The fixed edges lie behind the permutation only after the opening**: the plain run with `Wc` and with no
fixed edge have the same final data state's events. -/
theorem prEvent_plain_absorb (ω : Fin L.maskDim → K) (ys : Ys (nLeaves L) 3 KeccakState)
    (oa : OracleComp (CSpec L) Bool) (s : PermutationEdges KeccakState × CDS L) (P : CDS L → Prop) :
    Pr{let z ← (simulateQ (worldImpl (cutOracle L good rev D) ω fun ds ↦ Wc L rev D ω ys ds) oa).run s}[P z.2.2] =
      Pr{let z ← (simulateQ (worldImpl (cutOracle L good rev D) ω fun _ ↦ []) oa).run s}[P z.2.2] := by
  have hkeep : ∀ (V : CDS L → PermutationEdges KeccakState) (t : (CSpec L).Domain)
      (s : PermutationEdges KeccakState × CDS L), IsDone L s.2 →
      ∀ z ∈ support ((worldImpl (cutOracle L good rev D) ω V t).run s), IsDone L z.2.2 ∧ z.2.2 = s.2 := by
    intro V t s hs z hz
    rcases t with t | d
    · rw [worldImpl_inl_sndV _ _ _ t s z hz]
      exact ⟨hs, rfl⟩
    · simp only [worldImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨dg, a, com, i, h, o, hds⟩ := hs
      have e : ((cutOracle L good rev D).step ω s.2 d).2 = s.2 := by
        rw [hds]
        rcases d with dg' | y | i' <;> rfl
      refine ⟨?_, e⟩
      rw [e]
      exact ⟨dg, a, com, i, h, o, hds⟩
  refine prEvent_run_absorb _ _ (fun s ↦ IsDone L s.2) (fun s ↦ s.2) ?_ (hkeep _) (hkeep _) P oa s
  intro t s hs
  have hV := Wc_of_not_done L rev D ω ys s.2 hs
  rcases t with (n | q) | d
  · rfl
  · simp only [worldImpl, StateT.run_mk, hV]
  · rfl

/-- **The game's run after the leaf digests, the final state kept**: the core, `mid`, the cut or the opening's moves
driven, `post`. -/
def cutFull (ω : Fin L.maskDim → K) (dg : Fin (nLeaves L) → Digest) (E : PermutationEdges KeccakState) :
    ProbComp (Bool × (PermutationEdges KeccakState × CDS L)) :=
  (simulateQ lazyFwd (coreP L dg)).run E >>= fun p ↦
    (simulateQ lazyRandomPermutationOracles (mid (pubOf L (L.table D ω) p.1))).run p.2 >>= fun q ↦
      match q.1 with
      | .inl b => pure (b, (q.2, (dg, .asked p.1 (pubOf L (L.table D ω) p.1))))
      | .inr (st, i) =>
        if cutD L good D (pubOf L (L.table D ω) p.1) i = true then
          pure (false, (q.2, (dg, .cut p.1 (pubOf L (L.table D ω) p.1) i)))
        else (simulateQ lazyFwd (drvS (fun h ↦ head (advance (openT L p.1 i (L.table D ω)) h)) (qpo L.n) [])).run
            q.2 >>= fun u ↦
          match u.1.1 with
          | some o => (fun r ↦ (r.1, (r.2, (dg, .done p.1 (pubOf L (L.table D ω) p.1) i u.1.2 o)))) <$>
              (simulateQ lazyRandomPermutationOracles (post st o)).run u.2
          | none => pure (false, (u.2, (dg, .opening p.1 (pubOf L (L.table D ω) p.1) i u.1.2)))

/-- **The game's run from the start state** is `cutFull`. -/
theorem run_cutG_full (ω : Fin L.maskDim → K) (dg : Fin (nLeaves L) → Digest) (E : PermutationEdges KeccakState) :
    (simulateQ (worldImpl (cutOracle L good rev D) ω fun _ ↦ []) (cutG L mid post dg)).run (E, cs₀ L) =
      cutFull L good D mid post ω dg E := by
  have h1 := run_driveS (cutOracle L good rev D) ω (coreP L dg) (fun a ↦ (Sum.inl (pubOf L (L.table D ω) a) : Commitment ⊕ COut))
    (fun h ↦ ((dg, CPh.commit h) : CDS L)) (fun a ↦ ((dg, CPh.asked a (pubOf L (L.table D ω) a)) : CDS L))
    (fun h y ↦ cstep_commit L good D (L.table D ω) dg h y) (coreP L dg) (qpc L.n) (V5z.FlagStep.queryCost_coreP L dg) [] E rfl
  unfold cutG adaptG
  rw [simulateQ_bind, StateT.run_bind]
  simp only [adataQ]
  rw [simulateQ_spec_query]
  change (pure (((cutOracle L good rev D).step ω (cs₀ L) (.inl dg)).1, (E, ((cutOracle L good rev D).step ω (cs₀ L) (.inl dg)).2)) >>= _) = _
  rw [pure_bind]
  change (simulateQ (worldImpl (cutOracle L good rev D) ω fun _ ↦ []) (driveA (qpc L.n) (rstep (coreP L dg)
    (fun a ↦ (Sum.inl (pubOf L (L.table D ω) a) : Commitment ⊕ COut)) ((dg, CPh.commit []) : CDS L)
    fun a ↦ ((dg, CPh.asked a (pubOf L (L.table D ω) a)) : CDS L)).1 >>= _)).run (E, (rstep (coreP L dg)
    (fun a ↦ (Sum.inl (pubOf L (L.table D ω) a) : Commitment ⊕ COut)) ((dg, CPh.commit []) : CDS L)
    fun a ↦ ((dg, CPh.asked a (pubOf L (L.table D ω) a)) : CDS L)).2) = _
  rw [simulateQ_bind, StateT.run_bind, h1, bind_map_left]
  unfold cutFull
  refine bind_congr fun p ↦ ?_
  simp only
  rw [simulateQ_bind, StateT.run_bind]
  erw [run_liftComp_worldImpl]
  rw [bind_map_left]
  refine bind_congr fun q ↦ ?_
  obtain ⟨e, E₂⟩ := q
  rcases e with b | ⟨st, i⟩
  · simp
  · simp only
    rw [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    change (pure (((cutOracle L good rev D).step ω (dg, .asked p.1 (pubOf L (L.table D ω) p.1)) (.inr (.inr i))).1,
      (E₂, ((cutOracle L good rev D).step ω (dg, .asked p.1 (pubOf L (L.table D ω) p.1)) (.inr (.inr i))).2)) >>= _) = _
    rw [pure_bind]
    by_cases hc : cutD L good D (pubOf L (L.table D ω) p.1) i = true
    · have hs : (cutOracle L good rev D).step ω (dg, .asked p.1 (pubOf L (L.table D ω) p.1)) (.inr (.inr i)) =
          (.inr (.inr none), (dg, .cut p.1 (pubOf L (L.table D ω) p.1) i)) := by
        simp [cutOracle, cstep, hc]
      rw [hs, if_pos hc]
      simp [driveA, postC]
    · have hs : (cutOracle L good rev D).step ω (dg, .asked p.1 (pubOf L (L.table D ω) p.1)) (.inr (.inr i)) =
          rstep (advance (openT L p.1 i (L.table D ω)) []) (fun o ↦ (Sum.inr (some o) : Commitment ⊕ COut))
            ((dg, CPh.opening p.1 (pubOf L (L.table D ω) p.1) i []) : CDS L)
            (fun o ↦ ((dg, CPh.done p.1 (pubOf L (L.table D ω) p.1) i [] o) : CDS L)) := by
        simp [cutOracle, cstep, hc]
        rfl
      rw [hs, if_neg hc]
      have h2 := run_driveO (cutOracle L good rev D) ω (openT L p.1 i (L.table D ω)) (fun o ↦ (Sum.inr (some o) : Commitment ⊕ COut))
        (fun h ↦ ((dg, CPh.opening p.1 (pubOf L (L.table D ω) p.1) i h) : CDS L))
        (fun h o ↦ ((dg, CPh.done p.1 (pubOf L (L.table D ω) p.1) i h o) : CDS L))
        (fun h y ↦ cstep_opening L good D (L.table D ω) dg p.1 (pubOf L (L.table D ω) p.1) i h y) (qpo L.n) [] E₂
      rw [simulateQ_bind, StateT.run_bind, h2, bind_map_left]
      refine bind_congr fun u ↦ ?_
      obtain ⟨⟨_ | o, h⟩, E₃⟩ := u
      · simp
      · simp only [Option.map_some]
        erw [run_liftComp_worldImpl]
        rfl

/-! ## C1's flag run -/

open Classical in
/-- **C1's flag run after the mask and the chain answers**: the core, `mid`, the cut, the honest opening's moves
driven, the flag of a bad prefix (`badCont false … (flagOpen L bad (qpo L.n))`). -/
def bodyR (ω : Fin L.maskDim → K) (ys : Array (Array KeccakState)) : OracleComp RandomPermutationOracles Bool :=
  V5z.FlagStep.coreM L (V5z.digestsOf ys) >>= fun a ↦ mid (pubOf L (L.table D ω) a) >>= fun e ↦
    match e with
    | .inl _ => pure false
    | .inr (_, c, claim) =>
      if V5z.StepWT.BadOne L good (L.table D ω).toArray (pubOf L (L.table D ω) a) c claim = true then pure false
      else simulateQ qP (drvS (V5z.StepWT.nxtT L ⟨ys, a.1, rootOf L.n a.1, a.2⟩ c claim (L.table D ω).toArray)
          (qpo L.n) []) >>= fun p ↦
        pure (decide (V5z.StepWT.anyBad (bad ⟨ys, a.1, rootOf L.n a.1, a.2⟩ c claim) p.2))

theorem phiW_iff (W : V5z.FlagStep.Lv → SimPre) (dg : Fin (nLeaves L) → Digest) (a : V5z.FlagStep.Lv)
    (com : Commitment) (i : CI) (h : List KeccakState) (o : Option (Option Compile.Proof)) :
    PhiW L bad W (match o with
      | some o => (dg, .done a com i h o)
      | none => (dg, .opening a com i h)) ↔ V5z.StepWT.anyBad (bad (W a) i.1 i.2) h := by
  constructor
  · rintro ⟨dg', a', com', i', h', hb, he | ⟨o', he⟩⟩ <;> rcases o with _ | o <;>
      simp only [Prod.mk.injEq, CPh.opening.injEq, CPh.done.injEq, reduceCtorEq, and_false] at he
    · obtain ⟨-, rfl, -, rfl, rfl⟩ := he
      exact hb
    · obtain ⟨-, rfl, -, rfl, rfl, -⟩ := he
      exact hb
  · intro hb
    rcases o with _ | o
    · exact ⟨dg, a, com, i, h, hb, .inl rfl⟩
    · exact ⟨dg, a, com, i, h, hb, .inr ⟨o, rfl⟩⟩

theorem pr_cutFull (hvis : V5z.StepWT.MasksInvisibleAt L good) (ω : Fin L.maskDim → K)
    (dg : Fin (nLeaves L) → Digest) (E : PermutationEdges KeccakState) (ys : Array (Array KeccakState))
    (hdg : V5z.digestsOf ys = Array.ofFn dg) :
    Pr{let z ← cutFull L good D mid post ω dg E}[PhiW L bad (fun a ↦ ⟨ys, a.1, rootOf L.n a.1, a.2⟩) z.2.2] =
      Pr{let b ← (simulateQ lazyRandomPermutationOracles (bodyR L good D mid bad ω ys)).run' E}[b = true] := by
  classical
  unfold cutFull
  set t := L.table D ω
  have eR : (simulateQ lazyRandomPermutationOracles (bodyR L good D mid bad ω ys)).run' E =
      (simulateQ lazyFwd (coreP L dg)).run E >>= fun p ↦
        (simulateQ lazyRandomPermutationOracles (mid (pubOf L t p.1))).run p.2 >>= fun q ↦
          (simulateQ lazyRandomPermutationOracles (match q.1 with
            | .inl _ => pure false
            | .inr (_, c, claim) =>
              if V5z.StepWT.BadOne L good t.toArray (pubOf L t p.1) c claim = true then pure false
              else simulateQ qP (drvS (V5z.StepWT.nxtT L ⟨ys, p.1.1, rootOf L.n p.1.1, p.1.2⟩ c claim t.toArray)
                  (qpo L.n) []) >>= fun u ↦
                pure (decide (V5z.StepWT.anyBad (bad ⟨ys, p.1.1, rootOf L.n p.1.1, p.1.2⟩ c claim) u.2)))).run'
            q.2 := by
    unfold bodyR V5z.FlagStep.coreP
    rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, hdg, ← V5z.FlagStep.coreM_eq,
      V5zCore.PlainZkTable.simulateQ_implR, map_bind]
    refine bind_congr fun p ↦ ?_
    rw [simulateQ_bind, StateT.run_bind, map_bind]
    rfl
  rw [eR]
  refine prEvent_bind_congr _ _ _ _ _ fun p ↦ ?_
  refine prEvent_bind_congr _ _ _ _ _ fun q ↦ ?_
  obtain ⟨e, E₂⟩ := q
  rcases e with b | ⟨st, c, claim⟩
  · simp [PhiW]
  · simp only
    rw [badOne_table L good D hvis]
    by_cases hc : cutD L good D (pubOf L t p.1) (c, claim) = true
    · simp [hc, PhiW]
    · rw [if_neg hc, if_neg hc, StateT.run'_eq, simulateQ_bind, simulateQ_qP, StateT.run_bind]
      have hn : (fun h ↦ head (advance (openT L p.1 (c, claim) t) h)) =
          V5z.StepWT.nxtT L ⟨ys, p.1.1, rootOf L.n p.1.1, p.1.2⟩ c claim t.toArray := rfl
      rw [hn, map_bind (f := fun x : Bool × PermutationEdges KeccakState ↦ x.1)]
      refine prEvent_bind_congr (m := ProbComp) _ _ _ _ _ fun u ↦ ?_
      obtain ⟨⟨o, h⟩, E₃⟩ := u
      have hp := phiW_iff L bad (fun a ↦ ⟨ys, a.1, rootOf L.n a.1, a.2⟩) dg p.1 (pubOf L t p.1) (c, claim) h o
      simp only at hp
      rcases o with _ | o
      · simp only [simulateQ_pure, StateT.run_pure, map_pure]
        simp only at hp
        rw [hp]
        simp
      · rw [prEvent_map]
        simp only [simulateQ_pure, StateT.run_pure, map_pure]
        simp only at hp
        simp only [hp]
        by_cases hq : V5z.StepWT.anyBad (bad ⟨ys, p.1.1, rootOf L.n p.1.1, p.1.2⟩ c claim) h
        · rw [prEvent_const_of_lossless _ (prEvent_true_eq_one _) hq]
          simp [hq]
        · rw [prEvent_const_of_not _ hq]
          simp [hq]

theorem phiW_mono (W W' : V5z.FlagStep.Lv → SimPre)
    (hW : ∀ a c claim h, bad (W a) c claim h → bad (W' a) c claim h) (ds : CDS L) (hp : PhiW L bad W ds) :
    PhiW L bad W' ds := by
  obtain ⟨dg, a, com, i, h, ⟨j, hj, hb⟩, he⟩ := hp
  exact ⟨dg, a, com, i, h, ⟨j, hj, hW _ _ _ _ hb⟩, he⟩

/-- **C1's flag run** is the mask, the chain answers, then `bodyR`, both uniform. -/
theorem right_eq (hn6 : 6 ≤ L.n) (E₀ : PermutationEdges KeccakState) :
    Pr{let b ← (V5z.StepWT.preOne L true D mid >>= V5z.StepWT.badCont L false good D
      (V5z.StepWT.flagOpen L bad (qpo L.n) (σ := σ))).run' (E₀, [])}[b = true] =
      ∑' ω, Pr{let a ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[a = ω] *
        ∑' ys, Pr{let b ← ($ᵗ (Ys (nLeaves L) 3 KeccakState) : ProbComp _)}[b = ys] *
          Pr{let b ← (simulateQ lazyRandomPermutationOracles
            (bodyR L good D mid bad ω (V5z.FlagStep.encYs ys))).run' E₀}[b = true] := by
  have hht : 2 ^ height L.n = nLeaves L := by
    unfold height nLeaves
    congr 1
    simp only [laneFold, logInvRate]
    omega
  have key : (V5z.StepWT.preOne L true D mid >>= V5z.StepWT.badCont L false good D
      (V5z.StepWT.flagOpen L bad (qpo L.n) (σ := σ))) =
      simulateQ progOracle (L.sampleMask >>= fun ω ↦ sampleYs (nLeaves L) >>= fun ys ↦
        bodyR L good D mid bad ω ys) := by
    unfold V5z.StepWT.preOne
    simp only [V5z.StepWT.oneCommit, ite_true, simCommit_eq, liftSim, simulateQ_bind, bind_assoc, pure_bind]
    rw [show L.sampleMask = sampleWords L.maskDim from rfl]
    refine bind_congr fun r ↦ ?_
    rw [← simQ_simPreOC_prog]
    simp only [simPreOC, bodyR, V5z.FlagStep.coreM, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, hht]
    refine bind_congr fun ys ↦ bind_congr fun lv ↦ bind_congr fun z ↦ bind_congr fun e ↦ ?_
    rcases e with b | ⟨st, c, claim⟩
    · rfl
    · simp only [V5z.StepWT.badCont, V5z.StepWT.flagOf, V5z.StepWT.hybTable, V5z.StepWT.flagOpen,
        Bool.false_eq_true, ite_false]
      rw [apply_ite (simulateQ progOracle)]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rw [drv_eq_simulateQ, ← simulateQ_prog_qP]
        simp only [simulateQ_bind, V5z.StepWT.flagEnd, simulateQ_pure]
        rfl
  rw [key, V5z.StepWT.run'_progOracle_nil, V5zCore.PlainZkTable.run'_sampleMask_bind]
  have e2 : ∀ ω, (simulateQ lazyRandomPermutationOracles (sampleYs (nLeaves L) >>= fun ys ↦
      bodyR L good D mid bad ω ys)).run' E₀ = V5z.FlagStep.ysP (nLeaves L) >>= fun ys ↦
        (simulateQ lazyRandomPermutationOracles (bodyR L good D mid bad ω ys)).run' E₀ :=
    fun ω ↦ V5z.FlagStep.run'_coinsOnly_bind (V5z.FlagStep.coinsOnly_sampleYs _) _ E₀
  simp only [e2]
  rw [← pr_bind2]
  refine EvalDistEq.prEvent_eq ?_ _
  refine EvalDistEq.bind (V5zCore.PlainZkTable.sampP_uniform L.maskDim) fun ω ↦ ?_
  refine (EvalDistEq.bind_left (V5z.FlagStep.ysP_uniform (nLeaves L)) _).trans ?_
  rw [bind_map_left]

include hsurj hrows hbad in
/-- **The cut game's flag in the simulator's order is at most C1's flag** of the bad histories `bad`. -/
theorem flagLeCut (hn6 : 6 ≤ L.n) (hvis : V5z.StepWT.MasksInvisibleAt L good)
    (hw : ∀ (w w' : SimPre) c claim h, w.levels = w'.levels → w.z = w'.z → bad w c claim h → bad w' c claim h)
    (E₀ : PermutationEdges KeccakState) : FlagLeCut L good rev D mid post E₀ bad := by
  unfold FlagLeCut
  rw [pr_openFlag, right_eq L good D mid bad hn6 E₀]
  refine ENNReal.tsum_le_tsum fun ω ↦ mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum fun ys ↦
    mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
  set W : V5z.FlagStep.Lv → SimPre := fun a ↦ ⟨V5z.FlagStep.encYs ys, a.1, rootOf L.n a.1, a.2⟩
  have e := flagV_out_eq (cutTG L good rev D mid post) (Bc L good rev D) D (pc L) ω (Wc L rev D ω ys)
    (cutG L mid post (keccakChain.digests ys)) (E₀, (cs₀ L, none))
  have e' := congrArg (fun X ↦ Pr{let z ← X}[PhiW L bad W z.2.2]) e
  simp only [prEvent_map] at e'
  calc _ ≤ Pr{let z ← (simulateQ (implFlagV (cutTG L good rev D mid post) (Bc L good rev D) D (pc L) ω
          (Wc L rev D ω ys)) (cutG L mid post (keccakChain.digests ys))).run (E₀, (cs₀ L, none))}[
            PhiW L bad W z.2.2.1] :=
        prEvent_mono_of_support _ _ _ fun z hz hf ↦ phiW_mono L bad (mkW L) W
          (fun a c claim h hb ↦ hw (mkW L a) (W a) c claim h rfl rfl hb) _
          (flagged_phi L good rev D mid post bad hsurj hrows hbad ω ys E₀ z hz hf)
    _ = Pr{let z ← (simulateQ (worldImpl (cutOracle L good rev D) ω fun ds ↦ Wc L rev D ω ys ds)
          (cutG L mid post (keccakChain.digests ys))).run (E₀, cs₀ L)}[PhiW L bad W z.2.2] := e'
    _ = Pr{let z ← (simulateQ (worldImpl (cutOracle L good rev D) ω fun _ ↦ [])
          (cutG L mid post (keccakChain.digests ys))).run (E₀, cs₀ L)}[PhiW L bad W z.2.2] :=
        prEvent_plain_absorb L good rev D ω ys _ _ _
    _ = Pr{let z ← cutFull L good D mid post ω (keccakChain.digests ys) E₀}[PhiW L bad W z.2.2] := by
        rw [run_cutG_full]
    _ = _ := pr_cutFull L good D mid post bad hvis ω _ E₀ _ (V5z.FlagStep.digestsOf_encYs ys)

end

end V5z.CutChain

/-- info: 'V5z.CutChain.flagLeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.CutChain.flagLeCut
