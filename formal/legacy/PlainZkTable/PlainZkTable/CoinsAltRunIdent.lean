-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsIdent`). The game is WP-H's
-- (`formal/MerkleHide`), the replay oracle WP-I's (`RepresentReplay.lean`), the heads `FlagDefs.lean`'s.
import PlainZkTable.CoinsAltRunEager
import PlainZkTable.FlagWhir

/-!
# The run with a permutation drawn first: its coins are `coinsM` over it (`CoinsIdent`)

In the flagged run of the honest opening's history game with `π` drawn first (`flagRunπ`), every recorded edge is
`π`'s (`PiEdges`), so the run is `π`'s computation: the leaf digests are Keccak-256 over `π` of the rows
(`Det`, `det_keccak`), the history state is the run's queries `.inl dg, .inr y₁, …` and the heads on the real table
(`drive_facts`), the prover's run completes within its `qp n` rounds, each call answered by `π` and recorded
(`Consistent`), and the distinguisher's calls only add `π`'s edges (`lift_facts`).

**`coinsIdent`**: `CoinsIdent L nq` (at `6 ≤ n ≤ 28`) from two statements about the honest prover alone:

* **`CoinsHeads L nq`**: two functions answering the run's calls alike and two tables with the same heads along the
  run give the same coins (`idCoins`): the coins are a function of the run's calls and answers;
* **`CoinsUnfold L nq`**: `idCoins` over `F` is the coins of `coinPrefix` over `F` (the opening's path up to level
  0's query positions).
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.Coins

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf PcsQuotient.EndToEnd.Eager

set_option autoImplicit false

noncomputable section

/-! ## The two statements about the prover -/

/-- **The coins are a function of the run's calls and answers**: `F` answering the run of `t` along `ys`, `F'` too,
and `t'` with the same heads along `ys`, the run ending there: the same coins. -/
def CoinsHeads (L : Layout) (nq : ℕ) : Prop :=
  ∀ (p : Fin L.dv → E) (F F' : KeccakState → KeccakState) (t t' : Table L.n) (dg : Fin (nLeaves L) → Digest)
    (ys : List KeccakState) (o : OpenOut), Consistent L p F t dg ys → Consistent L p F' t dg ys →
    hd L p t dg ys = .inr o → hdList L p t' dg ys = hdList L p t dg ys →
    idCoins L nq p F' t' dg = idCoins L nq p F t dg

/-- **The coins over `F` are those of `coinPrefix` over `F`** (the path's unfolding up to level 0's positions). -/
def CoinsUnfold (L : Layout) (nq : ℕ) : Prop :=
  ∀ (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t : Table L.n) (dg : Fin (nLeaves L) → Digest),
    idCoins L nq p F t dg =
      mkCoins L.n nq (coinPrefix (m := Id) F L.n t.toArray (List.ofFn (L.point p)) (Array.ofFn dg)).1
        (coinPrefix (m := Id) F L.n t.toArray (List.ofFn (L.point p)) (Array.ofFn dg)).2

/-! ## Edges of `π` -/

variable (π : Equiv.Perm KeccakState)

/-- **Every recorded edge is `π`'s.** -/
def PiEdges (E : PermutationEdges KeccakState) : Prop := ∀ e ∈ E, e.2 = π e.1

/-- The edges `E'` keep the forward answers of `E`. -/
def ExtE (E E' : PermutationEdges KeccakState) : Prop :=
  ∀ x y, forwardLookup E x = some y → forwardLookup E' x = some y

theorem ExtE.refl (E : PermutationEdges KeccakState) : ExtE E E := fun _ _ h ↦ h

theorem ExtE.trans {E E' E'' : PermutationEdges KeccakState} (h : ExtE E E') (h' : ExtE E' E'') : ExtE E E'' :=
  fun x y hx ↦ h' x y (h x y hx)

theorem lookup_pi {E : PermutationEdges KeccakState} (hE : PiEdges π E) {x y : KeccakState}
    (h : forwardLookup E x = some y) : y = π x := hE _ (forwardLookup_mem h)

theorem permRec_fwd (x : KeccakState) (E : PermutationEdges KeccakState) (hE : PiEdges π E) :
    ∀ z ∈ support ((permRec π (.forward x)).run E),
      z.1 = π x ∧ PiEdges π z.2 ∧ ExtE E z.2 ∧ forwardLookup z.2 x = some (π x) := by
  intro z hz
  simp only [permRec, StateT.run_mk] at hz
  split at hz
  · rename_i y hy
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    have := lookup_pi π hE hy
    subst this
    exact ⟨rfl, hE, ExtE.refl _, hy⟩
  · rename_i hy
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨rfl, fun e he ↦ ?_, fun x' y' h' ↦ ?_, by simp [forwardLookup]⟩
    · rcases List.mem_cons.1 he with rfl | he
      · rfl
      · exact hE e he
    · have hx : x ≠ x' := fun h ↦ by subst h; rw [hy] at h'; exact absurd h' (by simp)
      simp only [forwardLookup, hx, ite_false]
      exact h'

theorem permRec_inv (y : KeccakState) (E : PermutationEdges KeccakState) (hE : PiEdges π E) :
    ∀ z ∈ support ((permRec π (.inverse y)).run E), PiEdges π z.2 ∧ ExtE E z.2 := by
  intro z hz
  simp only [permRec, StateT.run_mk] at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hE, ExtE.refl _⟩
  · rename_i hy
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨fun e he ↦ ?_, fun x' y' h' ↦ ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · simp
      · exact hE e he
    · have hx : π.symm y ≠ x' := fun h ↦ by
        subst h
        have hy' := lookup_pi π hE h'
        rw [Equiv.apply_symm_apply] at hy'
        subst hy'
        exact inverseLookup_none hy _ (forwardLookup_mem h') rfl
      simp only [forwardLookup, hx, ite_false]
      exact h'

/-! ## Runs of the game's oracles with `π` -/

section World

variable {Ω DS DQ DA : Type} {N : ℕ} (D : DataOracle Ω DS DQ DA N) (ω : Ω)

/-- **`X` run with `π` gives `a`**, keeps the data state, and only adds `π`'s edges. -/
def Det {α : Type} (X : OracleComp (GSpec KeccakState DQ DA) α) (a : α) : Prop :=
  ∀ (E : PermutationEdges KeccakState) (s : DS), PiEdges π E →
    ∀ z ∈ support ((simulateQ (worldImplπ π D ω) X).run (E, s)),
      z.1 = a ∧ z.2.2 = s ∧ PiEdges π z.2.1 ∧ ExtE E z.2.1

theorem det_pure {α : Type} (a : α) : Det π D ω (pure a : OracleComp (GSpec KeccakState DQ DA) α) a := by
  intro E s hE z hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨rfl, rfl, hE, ExtE.refl _⟩

theorem det_bind {α β : Type} {X : OracleComp (GSpec KeccakState DQ DA) α} {a : α}
    {f : α → OracleComp (GSpec KeccakState DQ DA) β} {b : β} (hX : Det π D ω X a) (hf : Det π D ω (f a) b) :
    Det π D ω (X >>= f) b := by
  intro E s hE z hz
  rw [simulateQ_bind, StateT.run_bind] at hz
  obtain ⟨q, hq, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
  obtain ⟨h1, h2, h3, h4⟩ := hX E s hE q hq
  rw [h1] at hz
  obtain ⟨g1, g2, g3, g4⟩ := hf q.2.1 q.2.2 h3 z hz
  exact ⟨g1, g2.trans h2, g3, h4.trans g4⟩

theorem det_fwd (x : KeccakState) : Det π D ω (fwd (DQ := DQ) (DA := DA) x) (π x) := by
  intro E s hE z hz
  simp only [fwd, simulateQ_spec_query] at hz
  change z ∈ support ((fun p ↦ (p.1, (p.2, s))) <$> (permRec π (.forward x)).run E) at hz
  rw [support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨h1, h2, h3, -⟩ := permRec_fwd π x E hE w hw
  exact ⟨h1, rfl, h2, h3⟩

theorem det_listMapM {α β : Type} (f : α → OracleComp (GSpec KeccakState DQ DA) β) (g : α → β)
    (hf : ∀ a, Det π D ω (f a) (g a)) : ∀ l : List α, Det π D ω (l.mapM f) (l.map g)
  | [] => by simpa using det_pure π D ω ([] : List β)
  | a :: l => by
    rw [List.mapM_cons, List.map_cons]
    exact det_bind π D ω (hf a) (det_bind π D ω (det_listMapM f g hf l) (det_pure π D ω _))

theorem det_absorbWith : ∀ (b : ℕ) (st : KeccakState) (d : List UInt8),
    Det π D ω (absorbWith (fwd (DQ := DQ) (DA := DA)) b st d) (absorbWith (m := Id) π b st d)
  | 0, _, _ => det_fwd π D ω _
  | b + 1, _, _ => det_bind π D ω (det_fwd π D ω _) (det_absorbWith b _ _)

theorem det_keccak (d : List UInt8) :
    Det π D ω (keccak256With (fwd (DQ := DQ) (DA := DA)) d) (keccak256With (m := Id) π d) :=
  det_bind π D ω (det_absorbWith π D ω _ _ _) (det_pure π D ω _)

/-- **A computation of the model, lifted**: the data state kept, `π`'s edges added. -/
theorem lift_facts {α : Type} (oa : OracleComp RandomPermutationOracles α) :
    ∀ (E : PermutationEdges KeccakState) (s : DS), PiEdges π E →
      ∀ z ∈ support ((simulateQ (worldImplπ π D ω) (liftComp oa (GSpec KeccakState DQ DA))).run (E, s)),
        z.2.2 = s ∧ PiEdges π z.2.1 ∧ ExtE E z.2.1 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro E s hE z hz
    simp only [liftComp_pure, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, hE, ExtE.refl _⟩
  | query_bind t k ih =>
    intro E s hE z hz
    have hq : liftComp (liftM (RandomPermutationOracles.query t) : OracleComp RandomPermutationOracles _)
        (GSpec KeccakState DQ DA) =
        (liftM ((GSpec KeccakState DQ DA).query (Sum.inl t)) : OracleComp (GSpec KeccakState DQ DA) _) := by
      rw [liftComp_liftM_query]
      rcases t with n | q <;> rfl
    rw [liftComp_bind, hq, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    have hw' : w.2.2 = s ∧ PiEdges π w.2.1 ∧ ExtE E w.2.1 := by
      rcases t with n | (x | y)
      · change w ∈ support ((fun u ↦ (u, (E, s))) <$> _) at hw
        rw [support_map] at hw
        obtain ⟨u, -, rfl⟩ := hw
        exact ⟨rfl, hE, ExtE.refl _⟩
      · change w ∈ support ((fun p ↦ (p.1, (p.2, s))) <$> (permRec π (.forward x)).run E) at hw
        rw [support_map] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        obtain ⟨-, h2, h3, -⟩ := permRec_fwd π x E hE v hv
        exact ⟨rfl, h2, h3⟩
      · change w ∈ support ((fun p ↦ (p.1, (p.2, s))) <$> (permRec π (.inverse y)).run E) at hw
        rw [support_map] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        obtain ⟨h2, h3⟩ := permRec_inv π y E hE v hv
        exact ⟨rfl, h2, h3⟩
    obtain ⟨g1, g2, g3⟩ := ih w.1 w.2.1 w.2.2 hw'.2.1 z hz
    exact ⟨g1.trans hw'.1, g2, hw'.2.2.trans g3⟩

end World

/-! ## The honest opening's run with `π` -/

section Run

variable (L : Layout) (bad : (Fin L.dv → E) → (honestG L).DS → (honestG L).DQ → Prop) (Dd : Fin L.dataDim → K)
  (p : Fin L.dv → E) (ω : Fin L.maskDim → K)

/-- The flagged history game's data oracle, at the replay oracle's query and answer types. -/
def DOf : DataOracle (Fin L.maskDim → K) ((honestG L).DS × Option (honestG L).DS) (RDQ (nLeaves L)) (RDA OpenOut)
    (nLeaves L) := ((honestG L).flag bad).toGame.data Dd p

/-- The flagged history game's data step: the history game's, the flag aside. -/
theorem flag_step (s : (honestG L).DS × Option (honestG L).DS) (d : (honestG L).DQ) :
    ∃ f, (DOf L bad Dd p).step ω s d =
      (((honestG L).step p (L.table Dd ω) s.1 d).1, (((honestG L).step p (L.table Dd ω) s.1 d).2, f)) := by
  rcases s with ⟨ds, _ | df⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **Driving the prover with `π`**: from a state at its run after the answers `ys`, the drive ends with the run's
queries and heads after more answers `ys'`, its output, each call answered by `π`'s recorded edges. -/
theorem drive_facts (dg : Fin (nLeaves L) → Digest) :
    ∀ (c : OracleComp (KeccakState →ₒ KeccakState) OpenOut) (k : ℕ) (ys : List KeccakState)
      (E : PermutationEdges KeccakState) (ds : (honestG L).DS) (fl : Option (honestG L).DS),
      advance (post L p (L.table Dd ω) dg) ys = c → QueryCostAtMost c (fun _ ↦ 1) k →
      ds.1 = runQs L dg ys → ds.2.1 = hdList L p (L.table Dd ω) dg ys → PiEdges π E →
      (∀ j (hj : j < ys.length), ∃ x, hd L p (L.table Dd ω) dg (ys.take j) = .inl x ∧
        forwardLookup E x = some ys[j]) →
      ∀ z ∈ support ((simulateQ (worldImplπ π (DOf L bad Dd p) ω)
          (drive (N := nLeaves L) k (head c))).run (E, (ds, fl))),
        ∃ (ys' : List KeccakState) (o : OpenOut), z.1 = some o ∧ z.2.2.1.1 = runQs L dg ys' ∧
          z.2.2.1.2.1 = hdList L p (L.table Dd ω) dg ys' ∧ hd L p (L.table Dd ω) dg ys' = .inr o ∧
          PiEdges π z.2.1 ∧ ExtE E z.2.1 ∧
          ∀ j (hj : j < ys'.length), ∃ x, hd L p (L.table Dd ω) dg (ys'.take j) = .inl x ∧
            forwardLookup z.2.1 x = some ys'[j] := by
  intro c
  induction c using OracleComp.inductionOn with
  | pure a =>
    intro k ys E ds fl hc _ hds has hE hcons z hz
    have hd0 : head (pure a : OracleComp (KeccakState →ₒ KeccakState) OpenOut) = .inr a := rfl
    rw [hd0] at hz
    have hdr : drive (N := nLeaves L) k (.inr a : RDA OpenOut) = pure (some a) := by cases k <;> rfl
    rw [hdr, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨ys, a, rfl, hds, has, by unfold hd; rw [hc]; rfl, hE, ExtE.refl _, hcons⟩
  | query_bind x κ ih =>
    intro k ys E ds fl hc hk hds has hE hcons z hz
    rw [isWeightBound_query_bind_iff] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk2 : ∀ u, QueryCostAtMost (κ u) (fun _ ↦ 1) k := fun u ↦ by simpa using hk.2 u
    rw [head_query_bind] at hz
    simp only [drive, fwd, dataQ] at hz
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    obtain ⟨w, hw, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    change w ∈ support ((fun q ↦ (q.1, (q.2, (ds, fl)))) <$> (permRec π (.forward x)).run E) at hw
    rw [support_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨hv1, hv2, hv3, hv4⟩ := permRec_fwd π x E hE v hv
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    obtain ⟨f, hf⟩ := flag_step L bad Dd p ω (ds, fl) (.inr v.1)
    have hdata : ∀ (d : RDQ (nLeaves L)) (s' : PermutationEdges KeccakState × ((honestG L).DS × Option (honestG L).DS)),
        (worldImplπ π (DOf L bad Dd p) ω (.inr d)).run s' =
          pure (((DOf L bad Dd p).step ω s'.2 d).1, (s'.1, ((DOf L bad Dd p).step ω s'.2 d).2)) := fun _ _ ↦ rfl
    rw [hdata, pure_bind] at hz
    simp only [hf] at hz
    -- the step's answer and state
    set t := L.table Dd ω
    have hq : ds.1 ++ [qAns L v.1] = runQs L dg (ys ++ [v.1]) := by
      rw [hds]; simp [runQs]
    have hnext : advance (post L p t dg) (ys ++ [v.1]) = κ v.1 := by
      rw [advance_concat, hc, feed_query_bind]
    have hhead : hd L p t dg (ys ++ [v.1]) = head (κ v.1) := by unfold hd; rw [hnext]
    have ha : ((honestG L).step p t ds (Sum.inr v.1)).1 = head (κ v.1) := by
      show (Γ₀ L).ans p t ds.1 (qAns L v.1) = _
      rw [ans_runQs L p t _ _ dg _ hq, hhead]
    have h_ds1 : ((honestG L).step p t ds (Sum.inr v.1)).2.1 = runQs L dg (ys ++ [v.1]) := by
      show ds.1 ++ [qAns L v.1] = _
      exact hq
    have h_ds2 : ((honestG L).step p t ds (Sum.inr v.1)).2.2.1 = hdList L p t dg (ys ++ [v.1]) := by
      show ds.2.1 ++ [(Γ₀ L).ans p t ds.1 (qAns L v.1)] = _
      rw [ans_runQs L p t _ _ dg _ hq, has, hdList_concat]
    rw [ha] at hz
    have hcur : hd L p t dg ys = .inl x := by unfold hd; rw [hc]; rfl
    obtain ⟨ys', o, h1, h2, h3, h4, h5, h6, h7⟩ := ih v.1 k (ys ++ [v.1]) v.2 _ f hnext (hk2 v.1)
      h_ds1 h_ds2 hv2
      (fun j hj ↦ by
        rw [List.length_append, List.length_singleton] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · obtain ⟨x', hx', hl⟩ := hcons j hj
          refine ⟨x', by rw [List.take_append_of_le_length (by omega)]; exact hx', ?_⟩
          rw [List.getElem_append_left hj]
          exact hv3 _ _ hl
        · refine ⟨x, by rw [List.take_left' rfl]; exact hcur, ?_⟩
          rw [List.getElem_append_right (by omega)]
          simpa [hv1] using hv4) z hz
    exact ⟨ys', o, h1, h2, h3, h4, h5, hv3.trans h6, h7⟩

end Run

/-! ## `CoinsIdent` -/

section Ident

variable (L : Layout)

theorem getD_map_finRange {N : ℕ} {β : Type} [Inhabited β] (g : Fin N → β) (j : Fin N) :
    ((List.finRange N).map g).getD j.val default = g j := by
  simp [List.getD_eq_getElem?_getD]

theorem startDigests_runQs (dg : Fin (nLeaves L) → Digest) (ys : List KeccakState) :
    startDigests (N := nLeaves L) (runQs L dg ys) = dg := rfl

/-- Support of a simulated bind, generic in the computation (so that the kernel never sees the concrete game). -/
theorem support_run_simulateQ_bind' {ι : Type} {spec : OracleSpec ι} {σ α β : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α) (f : α → OracleComp spec β) (s : σ)
    {z : β × σ} (hz : z ∈ support ((simulateQ impl (oa >>= f)).run s)) :
    ∃ w ∈ support ((simulateQ impl oa).run s), z ∈ support ((simulateQ impl (f w.1)).run w.2) := by
  rw [simulateQ_bind, StateT.run_bind] at hz
  exact (mem_support_bind_iff _ _ _).1 hz

/-- Transport of a support statement along an equality of computations. -/
theorem support_run_simulateQ_congr' {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) {oa oa' : OracleComp spec α} (h : oa = oa') (s : σ)
    {z : α × σ} (hz : z ∈ support ((simulateQ impl oa).run s)) :
    z ∈ support ((simulateQ impl oa').run s) := h ▸ hz

/-- **The leaves stage**, generic in the data oracle and the number of leaves (so that the kernel never sees the
concrete game): the leaves' digests are Keccak-256 over `π` of the rows, the run keeps the data state and adds only
`π`'s edges. -/
theorem leaves_stage {Ω DS DQ DA β : Type} {N : ℕ} (π : Equiv.Perm KeccakState) (D : DataOracle Ω DS DQ DA N)
    (ω : Ω) (row : Fin N → List K) (hlen : ∀ i, (row i).length = 64)
    (G : (Fin N → Digest) → OracleComp (GSpec KeccakState DQ DA) β) (s : DS)
    {z : β × (PermutationEdges KeccakState × DS)}
    (hz : z ∈ support ((simulateQ (worldImplπ π D ω) (leaves keccakChain row >>= G)).run ([], s))) :
    ∃ w : List Digest × (PermutationEdges KeccakState × DS), w.2.2 = s ∧ PiEdges π w.2.1 ∧
      (fun j : Fin N ↦ w.1.getD j.val default) =
        (fun j ↦ keccak256With (m := Id) π ((row j).flatMap kBytes)) ∧
      z ∈ support ((simulateQ (worldImplπ π D ω) (G (fun j : Fin N ↦ w.1.getD j.val default))).run w.2) := by
  obtain ⟨w, hw, hz2⟩ := support_run_simulateQ_bind' _ _ _ _
    (support_run_simulateQ_congr' _ (leaves_bind (DQ := DQ) (DA := DA) row G) _ hz)
  have hdet : Det π D ω
      ((List.finRange N).mapM (fun i ↦ keccakChain.out <$> chainHash (DQ := DQ) (DA := DA)
          keccakChain (row i)))
      ((List.finRange N).map fun i ↦ keccak256With (m := Id) π ((row i).flatMap kBytes)) :=
    det_listMapM π _ ω _ _ (fun i ↦ by
      rw [← keccak256With_fwd _ (hlen i)]
      exact det_keccak π _ ω _) _
  obtain ⟨hw1, hw2, hw3, -⟩ := hdet [] s (fun e he ↦ absurd he List.not_mem_nil) w hw
  refine ⟨w, hw2, hw3, ?_, hz2⟩
  funext j
  rw [hw1]
  simp [List.getD_eq_getElem?_getD]

/-- **The replay game's first call**, generic in the data oracle: the oracle's answer to the start query, then the
drive of that answer and the distinguisher on its output. -/
theorem replay_start {Ω DS Out : Type} {N : ℕ} (π : Equiv.Perm KeccakState) (D : DataOracle Ω DS (RDQ N) (RDA Out) N)
    (ω : Ω) (Qp : ℕ) (fin : Out → OracleComp RandomPermutationOracles Bool) (dg : Fin N → Digest)
    (G : (Fin N → Digest) → OracleComp (RSpec N Out) Bool) (hG : ∀ dg, G dg = replayGame Qp fin dg)
    (e : PermutationEdges KeccakState × DS) {z : Bool × (PermutationEdges KeccakState × DS)}
    (hz : z ∈ support ((simulateQ (worldImplπ π D ω) (G dg)).run e)) :
    ∃ q ∈ support ((simulateQ (worldImplπ π D ω) (drive Qp (D.step ω e.2 (.inl dg)).1)).run
        (e.1, (D.step ω e.2 (.inl dg)).2)),
      z ∈ support ((simulateQ (worldImplπ π D ω) (finish fin q.1)).run q.2) := by
  rw [hG] at hz
  unfold replayGame at hz
  simp only [dataQ] at hz
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
  have hdata : ∀ (d : RDQ N) (s' : PermutationEdges KeccakState × DS),
      (worldImplπ π D ω (.inr d)).run s' =
        pure ((D.step ω s'.2 d).1, (s'.1, (D.step ω s'.2 d).2)) := fun _ _ ↦ rfl
  rw [hdata, pure_bind, simulateQ_bind, StateT.run_bind] at hz
  exact (mem_support_bind_iff _ _ _).1 hz

/-- **`CoinsIdent`** from the two statements about the honest prover. -/
theorem coinsIdent (hn6 : 6 ≤ L.n) (hn : L.n ≤ 28) (nq : ℕ) (hH : CoinsHeads L nq) (hU : CoinsUnfold L nq) :
    CoinsIdent L nq := by
  intro bad Dd p A ω π z hz
  -- the leaves
  have hz0 : z ∈ support ((simulateQ (worldImplπ π (DOf L bad Dd p) ω)
      (leaves keccakChain (rowOf L Dd ω) >>=
        fun dg ↦ replayGame (qp L.n) (fun o : OpenOut ↦ A o.1 o.2) dg)).run
      ([], ((([] : List (RDQ (nLeaves L))), ([] : List (RDA OpenOut)), (∅ : Finset (Fin (nLeaves L)))), none))) := by
    exact hz
  clear hz
  generalize hAf : (fun o : OpenOut ↦ A o.1 o.2) = Af at hz0
  generalize hG : (fun dg ↦ replayGame (qp L.n) Af dg) = G at hz0
  obtain ⟨w, hw2, hw3, hdg, hzL⟩ := leaves_stage π (DOf L bad Dd p) ω (rowOf L Dd ω) (length_rowOf L Dd ω) G _ hz0
  -- the start query
  obtain ⟨q, hq, hz'⟩ := replay_start π (DOf L bad Dd p) ω (qp L.n) Af (fun j ↦ w.1.getD j.val default) G
    (fun dg ↦ (congrFun hG dg).symm) w.2 hzL
  clear hzL
  subst hG
  generalize hdgdef : (fun j : Fin (nLeaves L) ↦ w.1.getD j.val default) = dg at hq hdg
  obtain ⟨f₀, hf₀⟩ := flag_step L bad Dd p ω w.2.2 (.inl dg)
  simp only [hf₀] at hq
  have hw2' : w.2.2.1 = (([] : List (Γ₀ L).DQ), ([] : List (Γ₀ L).DA), (∅ : Finset (Fin (nLeaves L)))) := by
    rw [hw2]; rfl
  have hq0 : ([] : List (Γ₀ L).DQ) ++ [qStart L dg] = runQs L dg [] := rfl
  have ha0 : ((honestG L).step p (L.table Dd ω) w.2.2.1 (Sum.inl dg)).1 = head (post L p (L.table Dd ω) dg) := by
    rw [hw2']
    show (Γ₀ L).ans p (L.table Dd ω) [] (qStart L dg) = _
    rw [ans_runQs L p (L.table Dd ω) _ _ dg _ hq0]
    rfl
  have hs1 : ((honestG L).step p (L.table Dd ω) w.2.2.1 (Sum.inl dg)).2.1 = runQs L dg [] := by
    rw [hw2']; rfl
  have hs2 : ((honestG L).step p (L.table Dd ω) w.2.2.1 (Sum.inl dg)).2.2.1 = hdList L p (L.table Dd ω) dg [] := by
    rw [hw2']
    show [] ++ [(Γ₀ L).ans p (L.table Dd ω) [] (qStart L dg)] = _
    rw [ans_runQs L p (L.table Dd ω) _ _ dg _ hq0]
    simp [hdList]
  rw [ha0] at hq
  obtain ⟨ys, o, hq1, hq2, hq3, hq4, hq5, -, hq7⟩ := drive_facts π L bad Dd p ω dg (post L p (L.table Dd ω) dg) (qp L.n) []
    w.2.1 _ f₀ rfl (queryCost_post L hn p (L.table Dd ω) dg) hs1 hs2 hw3 (fun j hj ↦ absurd hj (by simp)) q hq
  -- the distinguisher
  subst hAf
  rw [hq1] at hz'
  obtain ⟨hz1, hz2, hz3⟩ := lift_facts π (DOf L bad Dd p) ω (A o.1 o.2) q.2.1 q.2.2 hq5 z hz'
  -- the coins
  set ds := z.2.2.1
  have hds1 : ds.1 = runQs L dg ys := by simp only [ds, hz1]; exact hq2
  have hds2 : ds.2.1 = hdList L p (L.table Dd ω) dg ys := by simp only [ds, hz1]; exact hq3
  have hlook : ∀ j (hj : j < ys.length), ∃ x, hd L p (L.table Dd ω) dg (ys.take j) = .inl x ∧
      forwardLookup z.2.1 x = some ys[j] := fun j hj ↦ by
    obtain ⟨x, hx, hl⟩ := hq7 j hj
    exact ⟨x, hx, hz3 _ _ hl⟩
  have hCE : Consistent L p (edgeF z.2.1) (L.table Dd ω) dg ys := fun j hj x hx ↦ by
    obtain ⟨x', hx', hl⟩ := hlook j hj
    rw [hx] at hx'
    cases hx'
    simp [edgeF, hl]
  have hCπ : Consistent L p π (L.table Dd ω) dg ys := fun j hj x hx ↦ by
    obtain ⟨x', hx', hl⟩ := hlook j hj
    rw [hx] at hx'
    cases hx'
    exact (lookup_pi π hz2 hl).symm
  have hκ : (Γ₀ L).κH p ds (L.table Dd ω) = ds.2.1 := by rw [κH_runQs L p ds (L.table Dd ω) dg ys hds1, hds2]
  have hRT : hdList L p (runTable L p ds) dg ys = hdList L p (L.table Dd ω) dg ys := by
    rw [← κH_runQs L p ds _ dg ys hds1, κH_runTable L p ds (L.table Dd ω) hκ, hds2]
  rw [PlainZkTable.coinsOf_eq, hds1, startDigests_runQs,
    hH p π (edgeF z.2.1) (L.table Dd ω) (runTable L p ds) dg ys o hCπ hCE hq4 hRT, hU p π (L.table Dd ω) dg]
  -- `coinsM` over `π`
  have hleaf : leafDigs (m := Id) π L.n (L.table Dd ω) = Array.ofFn dg := by
    rw [hdg]
    unfold leafDigs
    have hN : 2 ^ (L.n - 6 + 1) = (nLeaves L) := by simp only [nLeaves]; congr 1; omega
    rw [hN]
    rw [show (Array.range (nLeaves L)).mapM (m := Id) (fun i ↦ keccak256With (m := Id) π ((rowsOf (L.table Dd ω) i).flatMap kBytes)) =
      ((Array.range (nLeaves L)).mapM (m := Id) fun i ↦ keccak256With (m := Id) π ((rowsOf (L.table Dd ω) i).flatMap kBytes)).run from rfl,
      Array.idRun_mapM]
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_map, Array.getElem_range, Array.getElem_ofFn]
      rfl
  rw [show coinsM (m := Id) π L nq p (L.table Dd ω) = mkCoins L.n nq
      (coinPrefix (m := Id) π L.n (L.table Dd ω).toArray (List.ofFn (L.point p)) (leafDigs (m := Id) π L.n (L.table Dd ω))).1
      (coinPrefix (m := Id) π L.n (L.table Dd ω).toArray (List.ofFn (L.point p)) (leafDigs (m := Id) π L.n (L.table Dd ω))).2 from rfl,
    hleaf]

end Ident

end

/-- info: 'V5zCore.PlainZkTable.Coins.coinsIdent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coinsIdent

end V5zCore.PlainZkTable.Coins
