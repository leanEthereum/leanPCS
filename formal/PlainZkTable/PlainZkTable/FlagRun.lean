-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `hflag`, the run's half). The lazy permutation's partial bijection and
-- suffix lemmas are leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0: `common/Common/Model.lean`).
import PlainZkTable.FlagDefs
import Common.Model

/-!
# What a flagged run of the honest opening's history game is (`RunFacts`)

A real run of the history game `honestG L` with the flagged oracle (`TGame.flagRun`): the leaves hashed by `π`, the
replay oracle started on the leaf digests `dg` and driven (`drive`: call `π` at its input, hand it the answer), then
the distinguisher. Along it (`flagRun_runFacts`):

* the leaves and the distinguisher make no data query (`PermOnly`: they are lifted from the model's oracles), so
  they leave the data state alone and only add edges to the permutation, which stays a partial bijection
  (`support_permOnly`; mumbai's `isPartialPerm_of_mem_support`, `lazyPerm_log_suffix`): a recorded forward answer
  stays recorded (`forwardLookup_mono`);
* the start query and each round of the drive keep the invariant `DInv ys`: the queries are `runQs dg ys`, the
  answers the prover's heads `hdList` on the real table, each call answered by the edges, and a set flag holds a
  state of the run with a bad query extending it; the drive's next input is the last head.

So a flagged run gives `RunFacts` (and `flagExp_runFacts` for the mask drawn), and so does one started from **any
partial bijection `E₀`** of edges (`flagRun_runFactsE₀`, `flagExp_runFactsE₀`: the adaptive game's start state, the
environment's calls before the commitment), with no event on `E₀`: an input `E₀` already records is answered by its
edge, which stays recorded.
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

noncomputable section

/-! ## Recorded answers stay recorded -/

section Edges

variable {S : Type} [DecidableEq S]

theorem forwardLookup_of_mem {E : PermutationEdges S} (hE : (E.map Prod.fst).Nodup) {x y : S} (h : (x, y) ∈ E) :
    forwardLookup E x = some y := by
  induction E with
  | nil => simp at h
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    rw [List.map_cons, List.nodup_cons] at hE
    rcases List.mem_cons.1 h with h | h
    · cases h
      simp [forwardLookup]
    · have hax : a ≠ x := by
        rintro rfl
        exact hE.1 (List.mem_map.2 ⟨_, h, rfl⟩)
      simp only [forwardLookup, hax, ↓reduceIte]
      exact ih hE.2 h

/-- **A recorded forward answer stays recorded** in a partial bijection extending the edges. -/
theorem forwardLookup_mono {E E' : PermutationEdges S} (hE' : IsPartialPerm E') (hs : E <:+ E') {x y : S}
    (h : forwardLookup E x = some y) : forwardLookup E' x = some y :=
  forwardLookup_of_mem hE'.1 (hs.subset (mem_of_fwdLookup_eq_some h))

end Edges

/-- The model's oracles keep a partial bijection and only add edges. -/
theorem rpo_support {α : Type} (oa : OracleComp RandomPermutationOracles α) {E : PermutationEdges KeccakState}
    (hE : IsPartialPerm E) {z : α × PermutationEdges KeccakState}
    (hz : z ∈ support ((simulateQ lazyRandomPermutationOracles oa).run E)) :
    IsPartialPerm z.2 ∧ E <:+ z.2 := by
  induction oa using OracleComp.inductionOn generalizing E with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hE, List.suffix_refl _⟩
  | query_bind t k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, OracleQuery.input_query, monadLift_self,
      mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hw' : IsPartialPerm w.2 ∧ E <:+ w.2 := by
      rcases t with n | q
      · simp [lazyRandomPermutationOracles] at hw
        obtain ⟨u, rfl⟩ := hw
        exact ⟨hE, List.suffix_refl _⟩
      · exact ⟨isPartialPerm_of_mem_support q hE hw, lazyPerm_log_suffix q hw⟩
    obtain ⟨h2, h3⟩ := ih w.1 hw'.1 hz
    exact ⟨h2, hw'.2.trans h3⟩

/-! ## Computations without data queries -/

section PermOnly

variable {DQ DA : Type}

/-- **A computation of the game that makes no data query**: one lifted from the model's oracles. -/
def PermOnly {α : Type} (oa : OracleComp (GSpec KeccakState DQ DA) α) : Prop :=
  ∃ oa' : OracleComp RandomPermutationOracles α, liftComp oa' (GSpec KeccakState DQ DA) = oa

theorem permOnly_pure {α : Type} (a : α) : PermOnly (DQ := DQ) (DA := DA) (pure a) :=
  ⟨pure a, by simp⟩

theorem permOnly_bind {α β : Type} {oa : OracleComp (GSpec KeccakState DQ DA) α}
    {f : α → OracleComp (GSpec KeccakState DQ DA) β} (ho : PermOnly oa) (hf : ∀ a, PermOnly (f a)) :
    PermOnly (oa >>= f) := by
  obtain ⟨oa', rfl⟩ := ho
  refine ⟨oa' >>= fun a ↦ Classical.choose (hf a), ?_⟩
  rw [liftComp_bind]
  congr 1
  funext a
  exact Classical.choose_spec (hf a)

theorem permOnly_fwd (x : KeccakState) : PermOnly (fwd (DQ := DQ) (DA := DA) x) := by
  refine ⟨queryPermutation x, ?_⟩
  unfold queryPermutation fwd
  rw [liftComp_liftM_query]
  rfl

theorem permOnly_foldlM {β γ : Type} (f : β → γ → OracleComp (GSpec KeccakState DQ DA) β)
    (hf : ∀ b c, PermOnly (f b c)) : ∀ (l : List γ) (b : β), PermOnly (l.foldlM f b)
  | [], b => permOnly_pure b
  | c :: l, b => by
    rw [List.foldlM_cons]
    exact permOnly_bind (hf b c) fun b' ↦ permOnly_foldlM f hf l b'

theorem permOnly_leaves {N : ℕ} (row : Fin N → List K) :
    PermOnly (DQ := DQ) (DA := DA) (leaves keccakChain row) := by
  rw [leaves_eq]
  refine permOnly_foldlM _ (fun acc i ↦ ?_) _ _
  unfold leafStep chainHash
  refine permOnly_bind (permOnly_bind (permOnly_fwd _) fun y ↦ permOnly_foldlM _ (fun _ _ ↦ permOnly_fwd _) _ _)
    fun _ ↦ permOnly_pure _

theorem permOnly_liftComp {α : Type} (oa : OracleComp RandomPermutationOracles α) :
    PermOnly (DQ := DQ) (DA := DA) (liftComp oa (GSpec KeccakState DQ DA)) :=
  ⟨oa, rfl⟩

/-- **A computation without data queries** leaves the data state alone and only adds edges, keeping a partial
bijection. -/
theorem support_permOnly {Ω DS : Type} {N : ℕ} (D : DataOracle Ω DS DQ DA N) (ω : Ω) {α : Type}
    {oa : OracleComp (GSpec KeccakState DQ DA) α} (ho : PermOnly oa) (E : PermutationEdges KeccakState) (ds : DS)
    (hE : IsPartialPerm E) (z : α × (PermutationEdges KeccakState × DS))
    (hz : z ∈ support ((simulateQ (worldImpl D ω fun _ ↦ []) oa).run (E, ds))) :
    z.2.2 = ds ∧ IsPartialPerm z.2.1 ∧ E <:+ z.2.1 := by
  obtain ⟨oa', rfl⟩ := ho
  erw [run_liftComp_worldImpl] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  exact ⟨rfl, rpo_support oa' hE hq⟩

end PermOnly

/-! ## The run's invariant -/

variable (L : Layout) (bad : (Fin L.dv → E) → (honestG L).DS → (honestG L).DQ → Prop)
  (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K)

open Classical in
/-- The flag after a data step. -/
def flagNext (s : (honestG L).DS) (d : (honestG L).DQ) : Option (honestG L).DS → Option (honestG L).DS
  | none => if bad p s d then some s else none
  | some df => some df

theorem implFlag_data_run (d : (honestG L).DQ) (E' : PermutationEdges KeccakState) (s : (honestG L).DS)
    (fl : Option (honestG L).DS) :
    ((honestG L).implFlag bad D p ω (.inr d)).run (E', (s, fl)) =
      pure (((honestG L).step p (L.table D ω) s d).1,
        (E', (((honestG L).step p (L.table D ω) s d).2, flagNext L bad p s d fl))) := by
  cases fl <;> rfl

/-- The flagged game's oracles on the replay oracle's spec (`RSpec`). -/
def implRun : QueryImpl (RSpec (nLeaves L) OpenOut) (StateT (honestG L).FState ProbComp) :=
  (honestG L).implFlag bad D p ω

theorem implRun_data_run (d : RDQ (nLeaves L)) (E' : PermutationEdges KeccakState) (s : (honestG L).DS)
    (fl : Option (honestG L).DS) :
    (implRun L bad D p ω (.inr d)).run (E', (s, fl)) =
      pure (((honestG L).step p (L.table D ω) s d).1,
        (E', (((honestG L).step p (L.table D ω) s d).2, flagNext L bad p s d fl))) :=
  implFlag_data_run L bad D p ω d E' s fl

/-- **The run's invariant** after the answers `ys` from the digests `dg`, on the table `t`. -/
def DInv (t : Table L.n) (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState) (st : (honestG L).FState) : Prop :=
  st.2.1.1 = runQs L dg ys ∧ st.2.1.2.1 = hdList L p t dg ys ∧ IsPartialPerm st.1 ∧
    (∀ j (hj : j < ys.length), ∃ x, hd L p t dg (ys.take j) = .inl x ∧ forwardLookup st.1 x = some ys[j]) ∧
    ∀ ds, st.2.2 = some ds → ∃ d, ds.1 ++ [hq L d] <+: st.2.1.1 ∧ bad p ds d

/-- Adding edges keeps the invariant. -/
theorem DInv.mono {t : Table L.n} {dg : Fin (nLeaves L) → Digest} {ys : List KeccakState}
    {st st' : (honestG L).FState} (h : DInv L bad p t dg ys st) (hd' : st'.2 = st.2) (hE : IsPartialPerm st'.1)
    (hs : st.1 <:+ st'.1) : DInv L bad p t dg ys st' := by
  obtain ⟨h1, h2, -, h4, h5⟩ := h
  refine ⟨by rw [hd']; exact h1, by rw [hd']; exact h2, hE, fun j hj ↦ ?_, by rw [hd']; exact h5⟩
  obtain ⟨x, hx, hl⟩ := h4 j hj
  exact ⟨x, hx, forwardLookup_mono hE hs hl⟩

/-- **A data step on the run's next answer** keeps the invariant, one more answer. -/
theorem DInv.step {dg : Fin (nLeaves L) → Digest} {ys : List KeccakState} {st : (honestG L).FState}
    (h : DInv L bad p (L.table D ω) dg ys st) (x y : KeccakState) (hx : hd L p (L.table D ω) dg ys = .inl x)
    (hy : forwardLookup st.1 x = some y) :
    DInv L bad p (L.table D ω) dg (ys ++ [y])
        (st.1, (((honestG L).step p (L.table D ω) st.2.1 (qAns L y)).2,
          flagNext L bad p st.2.1 (qAns L y) st.2.2)) ∧
      ((honestG L).step p (L.table D ω) st.2.1 (qAns L y)).1 = hd L p (L.table D ω) dg (ys ++ [y]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hqs : st.2.1.1 ++ [qAns L y] = runQs L dg (ys ++ [y]) := by
    rw [h1]
    simp [runQs]
  have hans : (Γ₀ L).ans p (L.table D ω) st.2.1.1 (qAns L y) = hd L p (L.table D ω) dg (ys ++ [y]) :=
    ans_runQs L p _ _ _ dg _ hqs
  refine ⟨⟨hqs, ?_, h3, fun j hj ↦ ?_, fun ds hds ↦ ?_⟩, hans⟩
  · show st.2.1.2.1 ++ [(Γ₀ L).ans p (L.table D ω) st.2.1.1 (qAns L y)] = _
    rw [h2, hans, hdList_concat]
  · rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨x, hx, hl⟩ := h4 j hj
      refine ⟨x, ?_, ?_⟩
      · rwa [List.take_append_of_le_length (by omega)]
      · rw [List.getElem_append_left hj]
        exact hl
    · rw [List.take_append_of_le_length le_rfl, List.take_length, List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨x, hx, hy⟩
  · have hnew : (((honestG L).step p (L.table D ω) st.2.1 (qAns L y)).2).1 = st.2.1.1 ++ [qAns L y] := rfl
    show ∃ d, ds.1 ++ [hq L d] <+: (((honestG L).step p (L.table D ω) st.2.1 (qAns L y)).2).1 ∧ bad p ds d
    rw [hnew]
    rcases hfl : st.2.2 with _ | df
    · rw [hfl] at hds
      simp only [flagNext] at hds
      split_ifs at hds with hb
      · cases hds
        exact ⟨qAns L y, List.prefix_refl _, hb⟩
    · rw [hfl] at hds
      simp only [flagNext, Option.some.injEq] at hds
      subst hds
      obtain ⟨d, hpre, hb⟩ := h5 _ hfl
      exact ⟨d, hpre.trans (List.prefix_append _ _), hb⟩

/-- **The start query** sets up the invariant with no answer; its answer is the first head. -/
theorem DInv.start (E' : PermutationEdges KeccakState) (hE : IsPartialPerm E') (dg : Fin (nLeaves L) → Digest) :
    DInv L bad p (L.table D ω) dg []
        (E', (((honestG L).step p (L.table D ω) (honestG L).d₀ (qStart L dg)).2,
          flagNext L bad p (honestG L).d₀ (qStart L dg) none)) ∧
      ((honestG L).step p (L.table D ω) (honestG L).d₀ (qStart L dg)).1 = hd L p (L.table D ω) dg [] := by
  have hqs : ((honestG L).d₀.1 : List (Γ₀ L).DQ) ++ [qStart L dg] = runQs L dg [] := rfl
  have hans : (Γ₀ L).ans p (L.table D ω) (honestG L).d₀.1 (qStart L dg) = hd L p (L.table D ω) dg [] :=
    ans_runQs L p _ _ _ dg _ hqs
  refine ⟨⟨hqs, ?_, hE, fun j hj ↦ absurd hj (by simp), fun ds hds ↦ ?_⟩, hans⟩
  · show ([] : List (Γ₀ L).DA) ++ [(Γ₀ L).ans p (L.table D ω) (honestG L).d₀.1 (qStart L dg)] = _
    rw [hans]
    rfl
  · simp only [flagNext] at hds
    split_ifs at hds with hb
    cases hds
    exact ⟨qStart L dg, List.prefix_refl _, hb⟩

/-- **A forward call** in the game: the data state kept, an extension of the edges recording the answer. -/
theorem implRun_fwd_support (x : KeccakState) (st : (honestG L).FState) (hE : IsPartialPerm st.1)
    (w : KeccakState × (honestG L).FState)
    (hw : w ∈ support ((implRun L bad D p ω (.inl (.inr (.forward x)))).run st)) :
    w.2.2 = st.2 ∧ IsPartialPerm w.2.1 ∧ st.1 <:+ w.2.1 ∧ forwardLookup w.2.1 x = some w.1 := by
  have e : (implRun L bad D p ω (.inl (.inr (.forward x)))).run st =
      (fun q ↦ (q.1, (q.2, st.2))) <$> (lazyRandomPermutation (.forward x)).run st.1 := by
    unfold implRun TGame.implFlag
    erw [worldImpl_inl_run]
    rfl
  rw [e] at hw
  simp only [support_map, Set.mem_image] at hw
  obtain ⟨q, hq, rfl⟩ := hw
  have hP := isPartialPerm_of_mem_support _ hE hq
  exact ⟨rfl, hP, lazyPerm_log_suffix _ hq, forwardLookup_of_mem hP.1 (lazyPerm_answer_mem _ hq)⟩

/-- **The drive keeps the invariant**, from a state whose next input is the last head. -/
theorem drive_inv : ∀ (k : ℕ) (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState) (st : (honestG L).FState),
    DInv L bad p (L.table D ω) dg ys st →
    ∀ z ∈ support ((simulateQ (implRun L bad D p ω)
      (drive (N := nLeaves L) (Out := OpenOut) k (hd L p (L.table D ω) dg ys))).run st),
    ∃ ys', DInv L bad p (L.table D ω) dg ys' z.2 := by
  intro k
  induction k with
  | zero =>
    intro dg ys st h z hz
    rcases ha : hd L p (L.table D ω) dg ys with x | o <;> rw [ha] at hz <;>
      simp only [drive, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz <;>
      exact ⟨ys, hz ▸ h⟩
  | succ k ih =>
    intro dg ys st h z hz
    rcases ha : hd L p (L.table D ω) dg ys with x | o
    · rw [ha] at hz
      simp only [drive, fwd, dataQ] at hz
      rw [run_query_bind, mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      obtain ⟨hw1, hw2, hw3, hw4⟩ := implRun_fwd_support L bad D p ω x st h.2.2.1 w hw
      have hw' : DInv L bad p (L.table D ω) dg ys w.2 := h.mono L bad p hw1 hw2 hw3
      rw [run_query_bind, mem_support_bind_iff] at hz
      obtain ⟨u, hu, hz⟩ := hz
      have e := implRun_data_run L bad D p ω (Sum.inr w.1) w.2.1 w.2.2.1 w.2.2.2
      rw [e] at hu
      erw [support_pure, Set.mem_singleton_iff] at hu
      subst hu
      obtain ⟨hn, ha'⟩ := hw'.step L bad D p ω x w.1 ha hw4
      refine ih dg (ys ++ [w.1]) _ hn z ?_
      rw [← ha']
      exact hz
    · rw [ha] at hz
      simp only [drive, simulateQ_pure, StateT.run_pure, support_pure] at hz
      exact ⟨ys, hz ▸ h⟩

/-- **A flagged run of the honest opening's history game from the permutation's edges `E₀`** (a partial bijection:
the lazy permutation's state after any earlier run) gives `RunFacts` on the real table. No event on `E₀` is
needed: a call the run makes whose input `E₀` already records is answered by `E₀`'s edge, which the final edges
keep (`forwardLookup_mono`), so `RunFacts`' last clause holds as from `[]`. -/
theorem flagRun_runFactsE₀ (A : Layout.OpeningDistinguisher) (E₀ : PermutationEdges KeccakState)
    (hE₀ : IsPartialPerm E₀) (z : Bool × (honestG L).FState)
    (hz : z ∈ support ((honestG L).flagRunFrom bad D p A E₀ ω)) (hf : TGame.Flagged _ z.2) :
    RunFacts L bad p (L.table D ω) z := by
  have eR : (honestG L).flagRunFrom bad D p A E₀ ω = (simulateQ (implRun L bad D p ω)
      (leaves keccakChain (rowOf L D ω) >>= fun dg ↦ replayGame (qp L.n) (fun o ↦ A o.1 o.2) dg)).run
        (E₀, ((honestG L).d₀, none)) := rfl
  rw [eR] at hz
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  obtain ⟨hw1, hw2, -⟩ := support_permOnly _ ω (permOnly_leaves _) E₀ _ hE₀ w hw
  unfold replayGame dataQ at hz
  rw [run_query_bind] at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨u, hu, hz⟩ := hz
  have hw' : w.2 = (w.2.1, ((honestG L).d₀, none)) := by
    rw [← hw1]
  have e := implRun_data_run L bad D p ω (Sum.inl w.1) w.2.1 (honestG L).d₀ none
  rw [hw'] at hu
  rw [e] at hu
  erw [support_pure, Set.mem_singleton_iff] at hu
  subst hu
  obtain ⟨hs, ha⟩ := DInv.start L bad D p ω w.2.1 hw2 w.1
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨v, hv, hz⟩ := hz
  obtain ⟨ys, hys⟩ := drive_inv L bad D p ω _ w.1 [] _ hs v (by rw [← ha]; exact hv)
  have hfin : DInv L bad p (L.table D ω) w.1 ys z.2 := by
    rcases hr : v.1 with _ | o
    · rw [hr] at hz
      simp only [finish, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ hys
    · rw [hr] at hz
      simp only [finish] at hz
      obtain ⟨h1, h2, h3⟩ := support_permOnly _ ω (permOnly_liftComp _) v.2.1 v.2.2 hys.2.2.1 z hz
      exact hys.mono L bad p h1 h2 h3
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 hf
  obtain ⟨h1, h2, -, h4, h5⟩ := hfin
  obtain ⟨d, hpre, hb⟩ := h5 ds hds
  exact ⟨w.1, ys, ds, d, h1, h2, hds, hpre, hb, h4⟩

/-- **A flagged run of the honest opening's history game** gives `RunFacts` on the real table. -/
theorem flagRun_runFacts (A : Layout.OpeningDistinguisher) (z : Bool × (honestG L).FState)
    (hz : z ∈ support ((honestG L).flagRun bad D p A ω)) (hf : TGame.Flagged _ z.2) :
    RunFacts L bad p (L.table D ω) z :=
  flagRun_runFactsE₀ L bad D p ω A [] isPartialPerm_nil z hz hf

/-- **A flagged run from the edges `E₀` with the mask drawn** gives `RunFacts` on the table of some mask. -/
theorem flagExp_runFactsE₀ [SampleableType (Fin L.maskDim → K)] (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) (hE₀ : IsPartialPerm E₀) (z : Bool × (honestG L).FState)
    (hz : z ∈ support ((honestG L).flagExpFrom bad D p A E₀)) (hf : TGame.Flagged _ z.2) :
    ∃ ω : Fin L.maskDim → K, RunFacts L bad p (L.table D ω) z := by
  rw [mem_support_bind_iff] at hz
  obtain ⟨ω, -, hz⟩ := hz
  exact ⟨ω, flagRun_runFactsE₀ L bad D p ω A E₀ hE₀ z hz hf⟩

/-- **A flagged run with the mask drawn** gives `RunFacts` on the table of some mask. -/
theorem flagExp_runFacts [SampleableType (Fin L.maskDim → K)] (A : Layout.OpeningDistinguisher)
    (z : Bool × (honestG L).FState) (hz : z ∈ support ((honestG L).flagExp bad D p A))
    (hf : TGame.Flagged _ z.2) : ∃ ω : Fin L.maskDim → K, RunFacts L bad p (L.table D ω) z :=
  flagExp_runFactsE₀ L bad D p A [] isPartialPerm_nil z hz hf

end

/-- info: 'V5zCore.PlainZkTable.flagRun_runFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flagRun_runFacts

/-- info: 'V5zCore.PlainZkTable.flagExp_runFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flagExp_runFacts

/-- info: 'V5zCore.PlainZkTable.flagRun_runFactsE₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flagRun_runFactsE₀

/-- info: 'V5zCore.PlainZkTable.flagExp_runFactsE₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flagExp_runFactsE₀

end V5zCore.PlainZkTable
