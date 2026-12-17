-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `Game.Sound.represents`). The model is leanerVM `mumbai`'s (6175f1a0,
-- MIT OR Apache-2.0: `Statement/RandomPermutation.lean`, `Statement/Prover/Run.lean`); the uniform samplers are
-- VCVio's (`SampleableType`).
import PlainZkTable.Represent

/-!
# `represents`: the opening experiment is the real game of `repTGame`

**`openExp_represents`**: for `6 ≤ n ≤ 28`, every `rev`, data `D`, claim point `p` and distinguisher `A`,

  `Pr[openExp D p A = true] = Pr[realExp (Γ.setup D p) (Γ.G p A) [] Γ.d₀ ($ᵗ _) = true]`,

`Γ = (repTGame L rev (qp n)).toGame`, for any uniform sampler of the mask. The steps:

* **the mask first** (`runWRP_sampleMask_bind`, `sampP_uniform`): `sampleMask` asks only coins, so it leaves the
  permutation alone and draws as `sampP`, which is uniform on `K^maskDim`;
* **the commitment and opening with Keccak-256 a call** (`openExp_eq`): level 0's leaf digests
  (`leafDigestsWithHash`), then `postH` answered by `implR`;
* **into the game's oracles** (`run'_liftComp`): the computation lifted into WP-H's game, the data oracle idle;
* **the leaves** (`leafDigests_fwd`, `leaves_bind`): the leaf digests are `leaves keccakChain (rowOf L D r)`, read
  as a list or as a function (`keccak256With_fwd`; `rowOf` is the stack word, `stackWordFast_table`);
* **the rest** (`run_replayGame`): from the leaf digests, the real computation and the game have the same run, the
  data oracle replaying the prover (`simulateQ_implR`: Keccak-256 over `π` in the model is Keccak-256 over `π`).
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Prover (Tree levelsWithHash leafDigestsWithHash stackWordFast)
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient E2ECompleteness.Pcs
open LeanVM.Protocol.Compile.Rom (implH implF)
open scoped ENNReal

noncomputable section

/-! ## Simulations -/

section Sim

/-- **Keccak-256 and Keccak-f[1600] in the model are the sponge over `π`**, whether expanded in the model's oracles
or in `π` alone. -/
theorem simulateQ_implR {α : Type} (Y : OracleComp KeccakCalls α) :
    simulateQ lazyRandomPermutationOracles (simulateQ implR Y) = simulateQ lazyFwd (simulateQ implP Y) := by
  have hF : ∀ s : KeccakState, simulateQ lazyRandomPermutationOracles (queryPermutation s) =
      simulateQ lazyFwd (liftM ((KeccakState →ₒ KeccakState).query s) :
        OracleComp (KeccakState →ₒ KeccakState) KeccakState) := fun s ↦ by
    simp only [queryPermutation, simulateQ_spec_query]
    rfl
  induction Y using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    congr 1
    rcases t with x | s
    · change simulateQ lazyRandomPermutationOracles (keccak256With queryPermutation x) =
        simulateQ lazyFwd (keccak256With (fun s ↦ (liftM ((KeccakState →ₒ KeccakState).query s) :
          OracleComp (KeccakState →ₒ KeccakState) KeccakState)) x)
      rw [Common.simulateQ_keccak256With, Common.simulateQ_keccak256With]
      simp only [hF]
    · exact hF s

/-- A lifted simulation is the simulation by the lifted implementation. -/
theorem liftComp_simulateQ {ι τ : Type} {spec : OracleSpec ι} {spec' : OracleSpec τ} {α : Type}
    [MonadLiftT (OracleQuery spec) (OracleQuery spec')]
    (impl : QueryImpl KeccakCalls (OracleComp spec)) (Y : OracleComp KeccakCalls α) :
    liftComp (simulateQ impl Y) spec' = simulateQ (fun t ↦ liftComp (impl t) spec') Y := by
  induction Y using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, liftComp_bind, ih]

/-- **A computation of the model in the game**, run from any state: its run in the model. -/
theorem run'_liftComp {Ω DS DQ DA : Type} {N : ℕ} (D : DataOracle Ω DS DQ DA N) (ω : Ω) {α : Type}
    (oa : OracleComp RandomPermutationOracles α) (E : PermutationEdges KeccakState) (ds : DS) :
    (simulateQ (worldImpl D ω fun _ ↦ []) (liftComp oa (GSpec KeccakState DQ DA))).run' (E, ds) =
      (simulateQ lazyRandomPermutationOracles oa).run' E := by
  rw [StateT.run'_eq]
  erw [run_liftComp_worldImpl]
  rw [Functor.map_map, StateT.run'_eq]

end Sim

/-! ## The leaves -/

section Leaves

variable {DQ DA : Type}

/-- **The leaf digests over the game's `π`, lifted from the model.** -/
theorem liftComp_leafDigests (ht : ℕ) (word : Compile.Word) :
    liftComp (leafDigestsWithHash (keccak256With queryPermutation) ht word) (GSpec KeccakState DQ DA) =
      leafDigestsWithHash (keccak256With (fwd (DQ := DQ) (DA := DA))) ht word := by
  have h := LeanVM.Protocol.Compile.simulateQ_leafDigestsM implR ht word
  have e : implH implR = keccak256With queryPermutation := rfl
  rw [e] at h
  rw [← h, liftComp_simulateQ, LeanVM.Protocol.Compile.simulateQ_leafDigestsM]
  congr 1
  funext x
  change liftComp (keccak256With queryPermutation x) _ = _
  rw [liftComp_def, Common.simulateQ_keccak256With]
  congr 1

/-- **The leaves, as a list then a function**: `leaves` is the leaves' hashes in order, read as a function. -/
theorem leaves_bind {N : ℕ} {β : Type} (row : Fin N → List K)
    (G : (Fin N → Digest) → OracleComp (GSpec KeccakState DQ DA) β) :
    leaves keccakChain row >>= G =
      (List.finRange N).mapM (fun i ↦ keccakChain.out <$> chainHash (DQ := DQ) (DA := DA) keccakChain (row i)) >>=
        fun ds ↦ G (fun j ↦ ds.getD j.val default) := by
  rw [leaves_eq]
  have hstep : leafStep (DQ := DQ) (DA := DA) keccakChain row = fun acc i ↦
      (keccakChain.out <$> chainHash keccakChain (row i)) >>= fun d ↦ pure (Function.update acc i d) := by
    funext acc i
    simp [leafStep]
  rw [hstep, foldlM_update_bind _ _ _ (List.nodup_finRange N)]
  simp [List.mem_finRange, List.idxOf_finRange]

/-- **The leaf digests over the game's `π`** of `64`-word rows: the leaves' hashes in order, as an array. -/
theorem leafDigests_fwd {N : ℕ} (ht : ℕ) (hht : 2 ^ ht = N) (word : Compile.Word) (row : Fin N → List K)
    (hrow : ∀ i : Fin N, word i.val = row i) (hlen : ∀ i, (row i).length = 64) :
    leafDigestsWithHash (keccak256With (fwd (DQ := DQ) (DA := DA))) ht word =
      List.toArray <$> (List.finRange N).mapM
        (fun i ↦ keccakChain.out <$> chainHash (DQ := DQ) (DA := DA) keccakChain (row i)) := by
  unfold leafDigestsWithHash
  rw [hht, ← Array.toArray_toList (xs := Array.range N), Array.toList_range, List.mapM_toArray,
    range_eq_map_finRange, List.mapM_map]
  congr 2
  funext i
  simp only [Function.comp, hrow i]
  exact keccak256With_fwd _ (hlen i)

end Leaves

/-! ## The mask first -/

section Mask

/-- A uniform 64-bit word from `ProbComp`'s coins. -/
def coinP : ProbComp UInt64 := (fun n : Fin (2 ^ 64 - 1 + 1) ↦ UInt64.ofNat n.val) <$> $[0..2 ^ 64 - 1]

/-- **The mask's words** as `sampleMask` draws them, from `ProbComp`'s coins. -/
def sampP (M : ℕ) : ProbComp (Fin M → K) :=
  (fun w : List UInt64 ↦ fun j : Fin M ↦ K.ofLane (w.getD j.val 0)) <$> (List.range M).mapM fun _ ↦ coinP

theorem run_coinWord (E : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles coinWord).run E = (fun w ↦ (w, E)) <$> coinP := by
  unfold coinWord coinP
  rw [run_query_bind]
  simp [lazyRandomPermutationOracles]
  rfl

theorem run_mapM_coinWord {α : Type} (E : PermutationEdges KeccakState) :
    ∀ l : List α, (simulateQ lazyRandomPermutationOracles (l.mapM fun _ ↦ coinWord)).run E =
      (fun w ↦ (w, E)) <$> l.mapM fun _ ↦ coinP
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, simulateQ_bind, StateT.run_bind, run_coinWord, bind_map_left,
      simulateQ_pure, map_bind]
    refine bind_congr fun w ↦ ?_
    rw [run_mapM_coinWord E l, bind_map_left]
    simp

/-- **The mask leaves the permutation alone**: the run of `sampleMask` then `f` draws the mask by `sampP`. -/
theorem runWRP_sampleMask_bind (L : Layout) {α : Type} (f : (Fin L.maskDim → K) → OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation (L.sampleMask >>= f) = sampP L.maskDim >>= fun r ↦ runWithRandomPermutation (f r) := by
  unfold runWithRandomPermutation Layout.sampleMask sampP
  simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, run_mapM_coinWord,
    bind_map_left, map_bind]

theorem coin_bijective :
    Function.Bijective fun n : Fin (2 ^ 64 - 1 + 1) ↦ K.ofLane (UInt64.ofNat n.val) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun k ↦ ?_, ?_⟩
  · refine ⟨⟨(K.lane k).toNat, by simpa using (K.lane k).toNat_lt⟩, ?_⟩
    simp only [UInt64.ofNat_toNat]
    rfl
  · rw [Fintype.card_fin, BF64.card_bf64]
    norm_num

theorem coin_uniform [SampleableType K] : (K.ofLane <$> coinP) =ᵈ ($ᵗ K : ProbComp K) := by
  let _ : SampleableType (Fin (2 ^ 64 - 1 + 1)) := SampleableType.Fin _
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective coin_bijective
  unfold coinP
  rw [Functor.map_map]
  exact h

/-- **The mask's words are uniform**, for the sampler of `K` from its enumeration. -/
theorem sampP_uniform_aux [SampleableType K] : ∀ M : ℕ, sampP M =ᵈ ($ᵗ (Fin M → K) : ProbComp (Fin M → K))
  | 0 => by
    rw [evalDistEq_iff_forall_prEvent_eq_output]
    intro x
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
    have hx : ∀ y : Fin 0 → K, y = x := fun y ↦ funext fun j ↦ j.elim0
    simp [sampP, hx]
  | M + 1 => by
    have e : sampP (M + 1) = (K.ofLane <$> coinP) >>= fun a ↦ sampP M >>= fun g ↦ pure (Fin.cons a g) := by
      unfold sampP
      rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
      simp only [Function.comp_def, map_bind, bind_map_left, map_pure]
      refine bind_congr fun a ↦ bind_congr fun w ↦ ?_
      congr 1
      funext j
      refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp
    rw [e]
    exact (EvalDistEq.bind coin_uniform fun a ↦ EvalDistEq.bind (sampP_uniform_aux M)
      fun g ↦ EvalDistEq.refl _).trans (cons_uniform M)

/-- **The mask's words are uniform**, for any uniform sampler of the mask space. -/
theorem sampP_uniform (M : ℕ) [inst : SampleableType (Fin M → K)] :
    sampP M =ᵈ ($ᵗ (Fin M → K) : ProbComp (Fin M → K)) := by
  let iK : SampleableType K := SampleableType.ofFintype K
  refine (sampP_uniform_aux M).trans fun q ↦ ?_
  exact SampleableType.prEvent_uniformSample_inst_irrel _ inst q

end Mask

/-! ## The opening, its leaves, and the rest -/

variable (L : Layout)

/-- **The opening after the mask**, Keccak-256 a call: level 0's leaf digests, `postH`, the distinguisher. -/
def bodyR (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) (r : Fin L.maskDim → K) :
    OracleComp RandomPermutationOracles Bool :=
  leafDigestsWithHash (keccak256With queryPermutation) (L.n - laneFold + logInvRate)
      (stackWordFast L.n logInvRate (L.table D r).toArray) >>= fun arr ↦
    simulateQ implR (postH L p (L.table D r) arr) >>= fun o ↦ A o.1 o.2

theorem openExp_eq (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) :
    L.openExp D p A = runWithRandomPermutation (L.sampleMask >>= bodyR L D p A) := by
  unfold Layout.openExp bodyR
  congr 1
  refine bind_congr fun r ↦ ?_
  simp only [commitmentWith_eqH, proveClaimWith_eqH, commitmentWithH, commitWithH, LeanVM.Prover.buildTreeWithHash, postH,
    simulateQ_bind, LeanVM.Protocol.Compile.simulateQ_levelsM, simulateQ_oodPointWithH,
    simulateQ_proveClaimWithH, simulateQ_pure, bind_assoc, pure_bind]
  rfl

/-- `rowOf` is the stack word's leaf. -/
theorem stackWordFast_rowOf (hn : L.n ≤ 64) (D : Fin L.dataDim → K) (r : Fin L.maskDim → K)
    (i : Fin (nLeaves L)) :
    stackWordFast L.n logInvRate (L.table D r).toArray i.val = rowOf L D r i := by
  unfold rowOf leaf
  rw [WhirView.stackWordFast_table hn]
  refine (ofFn_getD _ 64 ?_ 0).symm
  rw [← WhirView.stackWordFast_table hn logInvRate]
  exact Cost.length_stackWordFast _ _ _ _

/-- **One mask**: the opening's run is the real game's. -/
theorem runWRP_bodyR (hn6 : 6 ≤ L.n) (hn : L.n ≤ 28) (rev : (Fin L.dv → E) → OpenOut → Finset (Fin (nLeaves L)))
    (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) (r : Fin L.maskDim → K) :
    runWithRandomPermutation (bodyR L D p A r) =
      realRun ((repTGame L rev (qp L.n)).toGame.setup D p) ((repTGame L rev (qp L.n)).toGame.G p A) []
        (repTGame L rev (qp L.n)).toGame.d₀ r := by
  set Γ := (repTGame L rev (qp L.n)).toGame
  have hht : 2 ^ (L.n - laneFold + logInvRate) = nLeaves L := by
    unfold nLeaves
    congr 1
    simp only [laneFold, logInvRate]
    omega
  have hrow := stackWordFast_rowOf L (by omega) D r
  have hlen : ∀ i, (rowOf L D r i).length = 64 := length_rowOf L D r
  -- The real side: the leaves as a list.
  unfold realRun
  rw [show (Γ.setup D p).chain = keccakChain from rfl, show (Γ.setup D p).row r = rowOf L D r from rfl,
    leaves_bind]
  -- The opening's side: into the game, the leaves as a list.
  unfold runWithRandomPermutation bodyR
  rw [← run'_liftComp (Γ.setup D p).data r _ [] Γ.d₀, liftComp_bind, liftComp_leafDigests,
    leafDigests_fwd _ hht _ _ (fun i ↦ hrow i) hlen, bind_map_left]
  rw [mapM_bind_congr_len _ (K' := fun ds ↦ liftComp (simulateQ implR (postH L p (L.table D r)
      (Array.ofFn fun j : Fin (nLeaves L) ↦ ds.getD j.val default)) >>= fun o ↦ A o.1 o.2) _) _ fun ds hds ↦ by
    rw [← List.toArray_ofFn, ofFn_getD ds _ (by simpa using hds)]]
  -- The rest, from any state.
  refine run'_bind_congr _ _ (fun ds s ↦ ?_) _
  obtain ⟨E, d⟩ := s
  rw [run'_liftComp, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind, simulateQ_implR]
  have hG := run_replayGame (fun r' ↦ post L p (L.table D r')) (rev p) r (qp L.n) (fun o : OpenOut ↦ A o.1 o.2)
    (fun dg ↦ queryCost_post L hn p _ dg) (fun j ↦ ds.getD j.val default) E d
  refine Eq.trans ?_ hG.symm
  simp only [post, StateT.run'_eq]

/-- **The game of one opening**, as a `Game`: `repTGame` with `Qp = qp n`. -/
abbrev repGame (rev : (Fin L.dv → E) → OpenOut → Finset (Fin (nLeaves L))) : Game L :=
  (repTGame L rev (qp L.n)).toGame

/-- **`represents`**: the opening experiment is the real game of `repTGame`, the mask uniform. -/
theorem openExp_represents (hn6 : 6 ≤ L.n) (hn : L.n ≤ 28)
    (rev : (Fin L.dv → E) → OpenOut → Finset (Fin (nLeaves L))) [SampleableType (Fin L.maskDim → K)]
    (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) :
    Pr{let b ← L.openExp D p A}[b = true] =
      Pr{let b ← realExp ((repGame L rev).setup D p) ((repGame L rev).G p A) [] (repGame L rev).d₀ ($ᵗ _)}[b = true] := by
  rw [openExp_eq, runWRP_sampleMask_bind]
  simp only [runWRP_bodyR L hn6 hn rev]
  exact (EvalDistEq.bind (sampP_uniform L.maskDim) fun r ↦ EvalDistEq.refl _).prEvent_eq _

/-- **`queries`** for `repGame`: at most `Q + qp n` calls of `π`, `π⁻¹`. -/
theorem repGame_queries (rev : (Fin L.dv → E) → OpenOut → Finset (Fin (nLeaves L))) (p : Fin L.dv → E)
    (A : Layout.OpeningDistinguisher) (Q : ℕ) (hA : ∀ com o, QueryCostAtMost (A com o) permutationCallCost Q)
    (dg : Fin (nLeaves L) → Digest) :
    QueryCostAtMost ((repGame L rev).G p A dg)
      (permCost (S := KeccakState) (DQ := (repGame L rev).DQ) (DA := (repGame L rev).DA)) (Q + qp L.n) :=
  repTGame_queries L rev (qp L.n) p A Q hA dg

/-- `revealed₀` for `repGame`: nothing revealed at the start. -/
theorem repGame_revealed₀ (rev : (Fin L.dv → E) → OpenOut → Finset (Fin (nLeaves L))) (D : Fin L.dataDim → K)
    (p : Fin L.dv → E) : ((repGame L rev).data D p).revealed (repGame L rev).d₀ = ∅ := rfl

/-! ## The deployed layouts -/

theorem wLayout_n : wLayout.n = 26 := rfl

theorem tLayout_n : tLayout.n = 28 := rfl

/-- **`represents` for `W`** (`2^26` words, `Qp = qp 26 < 2^46`). -/
theorem represents_W (rev : (Fin wLayout.dv → E) → OpenOut → Finset (Fin (nLeaves wLayout)))
    [SampleableType (Fin wLayout.maskDim → K)] (D : Fin wLayout.dataDim → K) (p : Fin wLayout.dv → E)
    (A : Layout.OpeningDistinguisher) :
    Pr{let b ← wLayout.openExp D p A}[b = true] =
      Pr{let b ← realExp ((repGame wLayout rev).setup D p) ((repGame wLayout rev).G p A) [] (repGame wLayout rev).d₀ ($ᵗ _)}[b = true] :=
  openExp_represents wLayout (by rw [wLayout_n]; norm_num) (by rw [wLayout_n]; norm_num) rev D p A

/-- **`represents` for `T`** (`2^28` words, `Qp = qp 28 < 2^46`). -/
theorem represents_T (rev : (Fin tLayout.dv → E) → OpenOut → Finset (Fin (nLeaves tLayout)))
    [SampleableType (Fin tLayout.maskDim → K)] (D : Fin tLayout.dataDim → K) (p : Fin tLayout.dv → E)
    (A : Layout.OpeningDistinguisher) :
    Pr{let b ← tLayout.openExp D p A}[b = true] =
      Pr{let b ← realExp ((repGame tLayout rev).setup D p) ((repGame tLayout rev).G p A) [] (repGame tLayout rev).d₀ ($ᵗ _)}[b = true] :=
  openExp_represents tLayout (by rw [tLayout_n]; norm_num) (by rw [tLayout_n]) rev D p A

/-! ## Axioms -/

/-- info: 'V5zCore.PlainZkTable.openExp_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openExp_represents

/-- info: 'V5zCore.PlainZkTable.repGame_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms repGame_queries

/-- info: 'V5zCore.PlainZkTable.represents_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms represents_W

/-- info: 'V5zCore.PlainZkTable.represents_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms represents_T

/-- info: 'V5zCore.PlainZkTable.qp_26_leaves_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qp_26_leaves_lt

/-- info: 'V5zCore.PlainZkTable.qp_28_leaves_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qp_28_leaves_lt

end

end V5zCore.PlainZkTable
