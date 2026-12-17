-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: the prefix views of the honest opening). The state projection is
-- `MerkleHide.map_run_simulateQ_eq` (as in `CoupleBad.lean`'s `realRun_flag`).
import PlainZkTable.BadProb
import PlainZkTable.PairCoins
import WhirView.Path

/-!
# The prefix views of the honest opening (`histG`)

**`repTGame` has no prefix view with informative classes.** A prefix view's `cong` and `mono` quantify over every
state and every query. `repTGame`'s replay oracle restarts on a query `.inl dg` from any state: the state after it,
`(dg, [], none)`, is the same whatever came before, so by `cong` its class must determine the class of every state;
and `mono` fails on the same restart (the output, hence `rev`, is dropped). So the prefix views are built for the
**history game** `Γ.histG` of a table game `Γ`, which has the same answers and the same `G`:

* its state is the **queries so far** `qs` and the **leaves revealed so far** `acc`; its answer to `d` on the table
  `t` is `Γ`'s, from the state `Γ` reaches on `t` over `qs` (`replay`); it adds to `acc` the leaves the answer
  determines given `qs` (`newRev`: the rows equal on any two tables with this answer to `qs ++ [d]`);
* **the same real game** (`realExp_histG`): `Γ`'s state is the replay of `qs` on the table, a projection
  (`map_run_simulateQ_eq`), so `represents` and `queries` carry over from `repTGame` (`represents_W`, `represents_T`,
  `repGame_queries`).

**The prefix view** (`histView`), for any table game, at any claim point `p`, given (N2) at `p` as `N2` and, for
the start state, coins with (V5) at every leaf (`hfree`; for `W` and `T` from WP-E's counting, `blockFreeW`,
`blockFreeT`):

* `κ (qs, acc) t`: **the prover's outputs so far** on the table `t` (`Γ`'s answers to `qs` on `t`);
* `cong` (the class after a step is the class before it and the step's answer), `rows` (by `newRev`'s definition),
  `mono`, `revealed₀`: proved, for every state;
* `good (qs, acc)`: at (N2) points, data with equal claims have a mask shift carrying their classes onto each other
  (Lemma 2's shift, `Shifts`), and every leaf off `acc` has coins with (V5) whose view's classes refine the state's
  (`block`); `bad s d`: some table's step from `s` on `d` leaves the good states. `good₀`, `good_step`, `block`
  and the shifts (`histView_shifts`) are then proved.

**The end theorems** (`theorem1_hist`, `theorem5_hist`): Theorems 1 and 5 for the honest opening, within
`2 · merkleTerm + 2 (10 / 2^128 + εfs)`, given `hflag` (a flagged run of the history game ends with prefix-bad coins
`BadStar`) and `hfresh` (WP-O). `hflag` is where the **prefix congruence** of the honest prover is used: a run whose
final coins are not prefix-bad takes no bad step, because at each state the prover's outputs so far are a function of
the view at every completion of the coins read so far, and the good completions give `Cancels` and (V5).
-/

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

noncomputable section

variable {L : Layout}

namespace TGame

variable (Γ : TGame L)

/-! ## The history game -/

/-- **`Γ` replayed on the table `t`** over the queries `qs` from its start state: the state reached and the
answers. -/
def replay (p : Fin L.dv → E) (t : Table L.n) (qs : List Γ.DQ) : Γ.DS × List Γ.DA :=
  qs.foldl (fun sa d ↦ ((Γ.step p t sa.1 d).2, sa.2 ++ [(Γ.step p t sa.1 d).1])) (Γ.d₀, [])

theorem replay_nil (p : Fin L.dv → E) (t : Table L.n) : Γ.replay p t [] = (Γ.d₀, []) := rfl

theorem replay_concat (p : Fin L.dv → E) (t : Table L.n) (qs : List Γ.DQ) (d : Γ.DQ) :
    Γ.replay p t (qs ++ [d]) = ((Γ.step p t (Γ.replay p t qs).1 d).2,
      (Γ.replay p t qs).2 ++ [(Γ.step p t (Γ.replay p t qs).1 d).1]) := by
  simp [replay, List.foldl_append]

/-- `Γ`'s answer to `d` on the table `t` after the queries `qs`. -/
def ans (p : Fin L.dv → E) (t : Table L.n) (qs : List Γ.DQ) (d : Γ.DQ) : Γ.DA :=
  (Γ.step p t (Γ.replay p t qs).1 d).1

open Classical in
/-- **The leaves an answer reveals** given the queries before it: those whose rows agree on any two tables giving
this answer. -/
def newRev (p : Fin L.dv → E) (qs : List Γ.DQ) (d : Γ.DQ) (a : Γ.DA) : Finset (Fin (nLeaves L)) :=
  Finset.univ.filter fun i ↦ ∀ t t', Γ.ans p t qs d = a → Γ.ans p t' qs d = a → leaf t i.val = leaf t' i.val

/-- **The history game of `Γ`**: the state is the queries so far, the answers so far and the leaves revealed so
far; the answer is `Γ`'s from the state `Γ` reaches on the table over the queries. -/
def histG : TGame L where
  DS := List Γ.DQ × List Γ.DA × Finset (Fin (nLeaves L))
  DQ := Γ.DQ
  DA := Γ.DA
  decDS := Classical.decEq _
  decDA := Γ.decDA
  step p t s d := (Γ.ans p t s.1 d,
    (s.1 ++ [d], s.2.1 ++ [Γ.ans p t s.1 d], s.2.2 ∪ Γ.newRev p s.1 d (Γ.ans p t s.1 d)))
  revealed _ s := s.2.2
  d₀ := ([], [], ∅)
  G := Γ.G

/-! ## The same real game -/

/-- The real game's oracles with the history game's data oracle. -/
def implH (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K) :
    QueryImpl (GSpec KeccakState Γ.DQ Γ.DA) (StateT (PermutationEdges KeccakState × Γ.histG.DS) ProbComp) :=
  worldImpl (Γ.histG.toGame.data D p) ω fun _ ↦ []

/-- One step of the history game's oracles projects to one of `Γ`'s: `Γ`'s state is the replay of the queries. -/
theorem histG_proj (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K)
    (t : (GSpec KeccakState Γ.DQ Γ.DA).Domain) (s : PermutationEdges KeccakState × Γ.histG.DS) :
    (fun z ↦ (z.1, (z.2.1, (Γ.replay p (L.table D ω) z.2.2.1).1))) <$>
        (Γ.implH D p ω t).run s =
      (worldImpl (Γ.toGame.data D p) ω (fun _ ↦ []) t).run (s.1, (Γ.replay p (L.table D ω) s.2.1).1) := by
  rcases s with ⟨E', qs, as, acc⟩
  rcases t with (n | (x | y)) | d
  · simp [implH, worldImpl]
    rfl
  · simp only [implH, worldImpl, permWith, StateT.run_mk, List.append_nil]
    simp only [Functor.map_map]
    rfl
  · simp only [implH, worldImpl, permWith, StateT.run_mk, List.append_nil]
    simp only [Functor.map_map]
    rfl
  · simp only [implH, worldImpl, StateT.run_mk]
    simp [histG, toGame, ans, replay_concat]

/-- **The real game of the history game is `Γ`'s**, mask by mask. -/
theorem realRun_histG (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (ω : Fin L.maskDim → K) :
    realRun (Γ.histG.toGame.setup D p) (Γ.histG.toGame.G p A) [] Γ.histG.toGame.d₀ ω =
      realRun (Γ.toGame.setup D p) (Γ.toGame.G p A) [] Γ.toGame.d₀ ω := by
  have h := map_run_simulateQ_eq (Γ.implH D p ω)
    (worldImpl (Γ.toGame.data D p) ω (fun _ ↦ []))
    (fun s : PermutationEdges KeccakState × Γ.histG.DS ↦ (s.1, (Γ.replay p (L.table D ω) s.2.1).1))
    (Γ.histG_proj D p ω) (leaves keccakChain (rowOf L D ω) >>= Γ.G p A) ([], ([], [], ∅))
  unfold realRun
  rw [StateT.run'_eq, StateT.run'_eq]
  have h' := congrArg (fun X ↦ Prod.fst <$> X) h
  simp only [Functor.map_map] at h'
  exact h'

/-- **The real experiment of the history game is `Γ`'s.** -/
theorem realExp_histG (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (samp : ProbComp (Fin L.maskDim → K)) :
    realExp (Γ.histG.toGame.setup D p) (Γ.histG.toGame.G p A) [] Γ.histG.toGame.d₀ samp =
      realExp (Γ.toGame.setup D p) (Γ.toGame.G p A) [] Γ.toGame.d₀ samp := by
  unfold realExp
  simp_rw [realRun_histG]

/-! ## The prefix view -/

/-- **The prover's outputs so far** on the table `t`: `Γ`'s answers to the queries so far. -/
def κH (p : Fin L.dv → E) (s : Γ.histG.DS) (t : Table L.n) : List Γ.DA := (Γ.replay p t s.1).2

/-- **The good states**: at an (N2) point, Lemma 2's shift between data with equal claims; every leaf off the
revealed ones has coins with (V5) whose view's classes refine the state's. -/
def goodH (N2 : (Fin L.dv → E) → Prop) (p : Fin L.dv → E) (s : Γ.histG.DS) : Prop :=
  (N2 p → ∀ D D' : Fin L.dataDim → K, L.dataValue D p = L.dataValue D' p →
      ∃ ρ : Fin L.maskDim → K, ∀ r, Γ.κH p s (L.table D' (r + ρ)) = Γ.κH p s (L.table D r)) ∧
    ∀ i ∉ s.2.2, ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq),
      L.BlockFree c q i.val ∧ ∀ t t', view c (L.point q) t = view c (L.point q) t' → Γ.κH p s t = Γ.κH p s t'

/-- **The bad steps**: some table's step leaves the good states. -/
def badH (N2 : (Fin L.dv → E) → Prop) (p : Fin L.dv → E) (s : Γ.histG.DS) (d : Γ.DQ) : Prop :=
  ∃ t, ¬ Γ.goodH N2 p (Γ.histG.step p t s d).2

theorem κH_step (p : Fin L.dv → E) (t t₀ : Table L.n) (s : Γ.histG.DS) (d : Γ.DQ) :
    Γ.κH p (Γ.histG.step p t₀ s d).2 t = Γ.κH p s t ++ [Γ.ans p t s.1 d] := by
  simp [κH, histG, replay_concat, ans]

/-- **The prefix view of the history game** at the claim point `p`. -/
def histView (N2 : (Fin L.dv → E) → Prop) (p : Fin L.dv → E)
    (hfree : ∀ i : Fin (nLeaves L), ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq),
      L.BlockFree c q i.val) :
    Γ.histG.PrefixView p where
  V := List Γ.DA
  κ := Γ.κH p
  good := Γ.goodH N2 p
  bad := Γ.badH N2 p
  good₀ := by
    refine ⟨fun _ D D' _ ↦ ⟨0, fun r ↦ rfl⟩, fun i _ ↦ ?_⟩
    obtain ⟨q, m, nq, c, hc⟩ := hfree i
    exact ⟨q, m, nq, c, hc, fun _ _ _ ↦ rfl⟩
  good_step t ds d _ hb := by
    by_contra h
    exact hb ⟨t, h⟩
  cong t t' ds d h := by
    erw [κH_step, κH_step] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h₂
    refine ⟨h₁, ?_⟩
    show (Γ.ans p t' ds.1 d, _) = (Γ.ans p t ds.1 d, _)
    rw [h₂]
  rows t t' ds d h i hi hi' := by
    have ha : Γ.ans p t' ds.1 d = Γ.ans p t ds.1 d := by
      have := congrArg Prod.fst h
      exact this
    have hi₂ : i ∈ Γ.newRev p ds.1 d (Γ.ans p t ds.1 d) := by
      rcases Finset.mem_union.1 hi with h' | h'
      · exact absurd h' hi'
      · exact h'
    classical
    simp only [newRev, Finset.mem_filter, Finset.mem_univ, true_and] at hi₂
    exact hi₂ t' t ha rfl
  mono _ _ _ := Finset.subset_union_left
  revealed₀ := rfl
  block ds hg i hi := hg.2 i hi

/-- **The shifts** of the history game's prefix view at (N2) points: from its good states. -/
theorem histView_shifts (N2 : (Fin L.dv → E) → Prop) (p : Fin L.dv → E) (hfree)
    (D D' : Fin L.dataDim → K) (hN : N2 p) (hD : L.dataValue D p = L.dataValue D' p) :
    (Γ.histView N2 p hfree).Shifts D D' :=
  fun _ hg ↦ hg.1 hN D D' hD

end TGame

/-! ## (V5) coins at every leaf, for the start state -/

open Finset MaskBad MaskHA BadProb in
/-- **Coins with (V5) at every leaf of `W`** (WP-E's counting, as `pairCoinsW`, the one query at another leaf). -/
theorem blockFreeW : ∀ i : Fin (nLeaves wLayout), ∃ (q : Fin wLayout.dv → E) (m nq : ℕ)
    (c : OpenCoins wLayout.n m nq), wLayout.BlockFree c q i.val := by
  intro i
  set j : Fin (2 ^ 21) := ⟨if i.val = 0 then 1 else 0, by split_ifs <;> norm_num⟩
  have hji : j.val ≠ i.val := by
    simp only [j]
    split_ifs <;> omega
  obtain ⟨s, hs⟩ := exists_notInK
  set p : Fin wLayout.dv → E := N2Claims.wData s 0 0
  have hA := (card_not_goodW (m := 1) (nq := 1) wShape1 (by decide) wLoW leafPtW p).trans
    (Nat.mul_le_mul_right _ badA_wShape1)
  obtain ⟨c, hcQ, hc⟩ := exists_good_Q (n := 26) (nq := 1) (GoodW wShape1 wLoW leafPtW p) _ hA
    (by rw [card_E]; simp only [Fintype.card_fun, Fintype.card_fin]; norm_num) (fun _ ↦ j)
  have hY : Qset (e := 19) c ∪ {K.ofBits i.val} ⊆ ↑(pts leafPtW c.Q (some ⟨i.val, i.isLt⟩)) := by
    rintro y (hy | hy)
    · exact qset_sub_pts c (some ⟨i.val, i.isLt⟩) hy
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      unfold pts
      exact mem_coe.2 (mem_union_right _ (mem_singleton_self _))
  have hN := nCondsAt_of_goodW le_rfl hc (N2Claims.wN2 hs 0 0) (some ⟨i.val, i.isLt⟩) _ hY
    (qset_insert_interp (e := 19) (by norm_num) c i.val (by norm_num))
  have hQ : ∀ k', (c.Q k' : ℕ) ≠ i.val := fun k' ↦ by rw [hcQ]; exact hji
  exact ⟨p, 1, 1, c, MaskHA.blockFree (e := 19) (by norm_num) c p i.val hN (blockSpan_of_good hc)
    (lt_trans i.isLt (by norm_num [wLayout, haLayout])) hQ⟩

open Finset MaskBad MaskHA BadProb in
/-- **Coins with (V5) at every leaf of `T`** (WP-E's counting, as `pairCoinsT`, the one query at another leaf). -/
theorem blockFreeT : ∀ i : Fin (nLeaves tLayout), ∃ (q : Fin tLayout.dv → E) (m nq : ℕ)
    (c : OpenCoins tLayout.n m nq), tLayout.BlockFree c q i.val := by
  intro i
  set j : Fin (2 ^ 23) := ⟨if i.val = 0 then 1 else 0, by split_ifs <;> norm_num⟩
  have hji : j.val ≠ i.val := by
    simp only [j]
    split_ifs <;> omega
  obtain ⟨s, hs⟩ := exists_notInK
  set p : Fin tLayout.dv → E := N2Claims.tData s 0 0
  have hA := (card_not_goodT (m := 1) (nq := 1) tShape1 (by decide) wLo leafPt Polynomial.X
    Polynomial.X_ne_zero (by rw [Polynomial.natDegree_X]; norm_num) p).trans
    (Nat.mul_le_mul_right _ badAT_tShape1)
  obtain ⟨c, hcQ, hc⟩ := exists_good_Q (n := 28) (nq := 1) (GoodT tShape1 wLo leafPt Polynomial.X p) _ hA
    (by rw [card_E]; simp only [Fintype.card_fun, Fintype.card_fin]; norm_num) (fun _ ↦ j)
  have hK : MaskKer.KCondsBlock c p i.val := by
    refine kConds_of_goodT le_rfl hc (N2Claims.tN2 hs 0 0) (interp_of_le (N := 1 + 1) (by norm_num))
      (some ⟨i.val, i.isLt⟩) le_rfl _ fun k ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) k
    · rw [Fin.snoc_last]
      unfold pts
      exact mem_union_right _ (mem_singleton_self _)
    · rw [Fin.snoc_castSucc]
      exact ofBits_mem_pts c.Q (some ⟨i.val, i.isLt⟩) k
  have hQ : ∀ k', (c.Q k' : ℕ) ≠ i.val := fun k' ↦ by rw [hcQ]; exact hji
  exact ⟨p, 1, 1, c, MaskKer.blockFree c p i.val hK i.isLt hQ⟩

/-! ## The honest opening -/

/-- The honest opening's history game (`rev` unused: the history game reveals by `newRev`). -/
abbrev honestG (L : Layout) : TGame L := (repTGame L (fun _ _ ↦ ∅) (qp L.n)).histG

/-! ## The run's coins -/

section Coins

open LeanVM LeanVM.Prover PcsQuotient E2ECompleteness.Pcs WhirView

/-- **`π` read off the run's edges**: where the run asked it, its answer; the identity elsewhere. -/
def edgeF (E' : PermutationEdges KeccakState) : KeccakState → KeccakState :=
  fun x ↦ (forwardLookup E' x).getD x

/-- The leaf digests the run's first data query starts the prover on. -/
def startDigests {N : ℕ} (qs : List (RDQ N)) : Fin N → Digest :=
  match qs.head? with
  | some (.inl dg) => dg
  | _ => fun _ ↦ default

open Classical in
/-- **A table of the run**: one whose prover's outputs to the run's queries are the run's answers (the zero table if
none is). -/
def runTable (L : Layout) (p : Fin L.dv → E) (s : (honestG L).DS) : Table L.n :=
  if h : ∃ t, (repTGame L (fun _ _ ↦ ∅) (qp L.n)).κH p s t = s.2.1 then h.choose else 0

/-- **The run's coins** (`z`, `λ`, `α`, `Q`), read off the final state `z` of a (flagged) real run of the honest
opening's history game at the claim point `p`: `π` the run's edges (`edgeF`), the table one of the run
(`runTable`), the leaf digests the prover was started on; the coins are the path of the opening over these
(`WhirView.pathCoins` of `openTrace`, `nq` positions: `0` past the path's), and its out-of-domain point. -/
def coinsOf (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (z : Bool × (honestG L).FState) : OpenCoins L.n 1 nq :=
  let F := edgeF z.2.1
  let s := z.2.2.1
  let t := runTable L p s
  let tree := hybTree F L.n t (Array.ofFn (startDigests (N := nLeaves L) s.1))
  let zo := oodPoint F L.n ⟨tree.root, 0⟩
  let com : Commitment := ⟨tree.root, tableEval t.toArray zo⟩
  let point := List.ofFn (L.point p)
  pathCoins L.n nq zo (openTrace F nonceFuel tree t.toArray com ⟨point, tableEval t.toArray point⟩)

end Coins

/-- **Theorem 1 for the honest opening** (`W`, `2^26` words): within `2 · merkleTerm + 2 (10 / 2^128 + εfs)`,
given that a flagged run of the history game ends with prefix-bad coins (`hflag`) and the coins are uniform up to
`εfs` (`hfresh`, WP-O). -/
theorem theorem1_hist [SampleableType (Fin wLayout.maskDim → K)] {nq : ℕ} (hq : nq + 1 < 2 ^ 8)
    {εfs : ℝ≥0∞}
    (hflag : ∀ D p A, N2W p → ∀ z ∈ support ((honestG wLayout).flagExp
      (fun q ↦ ((repTGame wLayout (fun _ _ ↦ ∅) (qp wLayout.n)).histView N2W q blockFreeW).bad) D p A),
      TGame.Flagged _ z.2 → BadProb.BadStar wLayout p (coinsOf wLayout nq p z))
    (hfresh : ∀ D p A, N2W p → (honestG wLayout).CoinsUniform
      (fun q ↦ ((repTGame wLayout (fun _ _ ↦ ∅) (qp wLayout.n)).histView N2W q blockFreeW).bad) D p A
      (coinsOf wLayout nq p) εfs) :
    Theorem1 N2W fun Q ↦
      2 * merkleTerm wLayout (leafBound (2 ^ 21)) pBlock (qp wLayout.n) Q + 2 * (10 / 2 ^ 128 + εfs) := by
  set Γ := repTGame wLayout (fun _ _ ↦ ∅) (qp wLayout.n)
  exact theorem1_of_prefix Γ.histG (fun p ↦ Γ.histView N2W p blockFreeW)
    (fun D p A ↦ (represents_W _ D p A).trans (by rw [Γ.realExp_histG]))
    (repGame_queries wLayout _) (fun D D' p hN hD ↦ Γ.histView_shifts N2W p blockFreeW D D' hN hD)
    (fun D p A hN ↦ TGame.badProb_le_badStar _ _ D p A (coinsOf wLayout nq p) (BadProb.badStar_W hq p hN)
      (hflag D p A hN) (hfresh D p A hN)) pairCoinsW

/-- **Theorem 5 for the honest opening** (`T`, `2^28` words): within `2 · merkleTerm + 2 (10 / 2^128 + εfs)`,
given `hflag` and `hfresh`. -/
theorem theorem5_hist [SampleableType (Fin tLayout.maskDim → K)] {nq : ℕ} (hq : nq + 1 < 2 ^ 8)
    {εfs : ℝ≥0∞}
    (hflag : ∀ D p A, N2T p → ∀ z ∈ support ((honestG tLayout).flagExp
      (fun q ↦ ((repTGame tLayout (fun _ _ ↦ ∅) (qp tLayout.n)).histView N2T q blockFreeT).bad) D p A),
      TGame.Flagged _ z.2 → BadProb.BadStar tLayout p (coinsOf tLayout nq p z))
    (hfresh : ∀ D p A, N2T p → (honestG tLayout).CoinsUniform
      (fun q ↦ ((repTGame tLayout (fun _ _ ↦ ∅) (qp tLayout.n)).histView N2T q blockFreeT).bad) D p A
      (coinsOf tLayout nq p) εfs) :
    Theorem5 N2T fun Q ↦
      2 * merkleTerm tLayout (leafBound (2 ^ 23)) pBlock (qp tLayout.n) Q + 2 * (10 / 2 ^ 128 + εfs) := by
  set Γ := repTGame tLayout (fun _ _ ↦ ∅) (qp tLayout.n)
  exact theorem5_of_prefix Γ.histG (fun p ↦ Γ.histView N2T p blockFreeT)
    (fun D p A ↦ (represents_T _ D p A).trans (by rw [Γ.realExp_histG]))
    (repGame_queries tLayout _) (fun D D' p hN hD ↦ Γ.histView_shifts N2T p blockFreeT D D' hN hD)
    (fun D p A hN ↦ TGame.badProb_le_badStar _ _ D p A (coinsOf tLayout nq p) (BadProb.badStar_T hq p hN)
      (hflag D p A hN) (hfresh D p A hN)) pairCoinsT

end

/-- info: 'V5zCore.PlainZkTable.TGame.realExp_histG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TGame.realExp_histG

/-- info: 'V5zCore.PlainZkTable.TGame.histView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TGame.histView

/-- info: 'V5zCore.PlainZkTable.theorem1_hist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorem1_hist

/-- info: 'V5zCore.PlainZkTable.theorem5_hist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorem5_hist

end V5zCore.PlainZkTable
