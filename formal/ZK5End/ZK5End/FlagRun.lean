-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `FlagStep`): the two worlds' bad-claim events as WP-H's real and hybrid games of the commitment
-- (`FlagGame.lean`), in leanerVM `mumbai`'s random-permutation model (6175f1a0, MIT OR Apache-2.0); the leaves'
-- rewriting follows `PlainZkTable.run_adaptBodyR` (`AdaptRepRun.lean`).
import ZK5End.FlagGame

/-!
# The bad claim in both worlds, as the commitment's real and hybrid games

* **The coins** (`csP`, `ysP`): `simCommit`'s fresh chain answers (`sampleYs`) leave the permutation alone
  (`run'_sampleYs_bind`) and are uniform (`ysP_uniform`: the `4 N` states of `Ys N 3`).
* **`flagAt_false_eq`**: the real world's bad claim (`flagAt false`) is the mask, then the leaf digests and
  `postF` against the lazily sampled permutation from `E₀`; **`realFlag_eq`**: mask by mask, that is the bad claim
  read off WP-H's real game of the commitment (`realRun (setupC L D) (commitG L mid) E₀ as₀`).
* **`flagAt_true_eq`**: the simulated world's (`flagAt true`) is the mask, `simCommit`'s fresh answers, `postF` on
  their digests; **`hybFlag_eq`**: that is the bad claim read off WP-H's hybrid game (`hybRun`: no leaf revealed,
  the edges `E₀` behind the permutation's own).
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Prover (Tree levelsWithHash leafDigestsWithHash stackWordFast)
open PcsQuotient E2ECompleteness.Pcs V5zCore
open V5zCore.PlainZkTable (ADS ADQ ADA APh ASpec rstep driveA adataQ as₀ lazyFwd implP implR advance head
  qpc nLeaves rowOf coinP sampP)
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.FlagStep

noncomputable section

/-! ## The coins of `simCommit` -/

section Coins

/-- **`n` independent draws, uniform**: if `X` is `g` of a uniform draw, `n` draws of `X` are `g` of a uniform
function. -/
theorem mapM_uniform {α β : Type} [SampleableType α] (X : ProbComp β) (g : α → β)
    (hX : X =ᵈ g <$> ($ᵗ α : ProbComp α)) :
    ∀ n : ℕ, (List.range n).mapM (fun _ ↦ X) =ᵈ
      (fun f : Fin n → α ↦ List.ofFn (g ∘ f)) <$> ($ᵗ (Fin n → α) : ProbComp (Fin n → α))
  | 0 => by
    simp only [List.range_zero, List.mapM_nil, List.ofFn_zero]
    rw [map_eq_bind_pure_comp]
    exact (EvalDistEq.bind_const _ _).symm
  | n + 1 => by
    have e : (List.range (n + 1)).mapM (fun _ ↦ X) =
        X >>= fun b ↦ (List.range n).mapM (fun _ ↦ X) >>= fun l ↦ pure (b :: l) := by
      rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
      rfl
    rw [e]
    refine (EvalDistEq.bind hX fun b ↦ EvalDistEq.bind (mapM_uniform X g hX n) fun l ↦ EvalDistEq.refl _).trans ?_
    have e2 : (fun F : Fin (n + 1) → α ↦ List.ofFn (g ∘ F)) <$>
        (do let a ← ($ᵗ α : ProbComp α); let f ← ($ᵗ (Fin n → α) : ProbComp (Fin n → α))
            pure (Fin.cons a f : Fin (n + 1) → α)) =
        (g <$> ($ᵗ α : ProbComp α)) >>= fun b ↦
          ((fun f : Fin n → α ↦ List.ofFn (g ∘ f)) <$> ($ᵗ (Fin n → α) : ProbComp (Fin n → α))) >>=
            fun l ↦ pure (b :: l) := by
      simp only [map_bind, bind_map_left, map_pure, List.ofFn_succ, Function.comp_apply, Fin.cons_zero,
        Fin.cons_succ]
      rfl
    rw [← e2]
    exact EvalDistEq.map (cons_uniform n) _

/-- **A uniform state** from `ProbComp`'s coins, as `coinState` draws it. -/
def csP : ProbComp KeccakState :=
  (fun w : List UInt64 ↦ (Vector.ofFn fun i : Fin 25 ↦ w.getD i.val 0 : KeccakState)) <$>
    (List.range 25).mapM fun _ ↦ coinP

/-- **The chain answers** as `sampleYs` draws them, from `ProbComp`'s coins. -/
def ysP (N : ℕ) : ProbComp (Array (Array KeccakState)) :=
  (fun l : List (List KeccakState) ↦ (l.map List.toArray).toArray) <$>
    (List.range N).mapM fun _ ↦ (List.range 4).mapM fun _ ↦ csP

/-- A run of the model that draws coins only. -/
def CoinsOnly {β : Type} (X : OracleComp RandomPermutationOracles β) (P : ProbComp β) : Prop :=
  ∀ E : PermutationEdges KeccakState, (simulateQ lazyRandomPermutationOracles X).run E = (fun w ↦ (w, E)) <$> P

theorem coinsOnly_mapM {α β : Type} {X : OracleComp RandomPermutationOracles β} {P : ProbComp β}
    (h : CoinsOnly X P) : ∀ l : List α, CoinsOnly (l.mapM fun _ ↦ X) (l.mapM fun _ ↦ P)
  | [] => fun E ↦ by simp
  | a :: l => fun E ↦ by
    simp only [List.mapM_cons, simulateQ_bind, StateT.run_bind, h E, bind_map_left, simulateQ_pure, map_bind]
    refine bind_congr fun w ↦ ?_
    rw [coinsOnly_mapM h l E, bind_map_left]
    simp

theorem coinsOnly_map {β γ : Type} {X : OracleComp RandomPermutationOracles β} {P : ProbComp β}
    (h : CoinsOnly X P) (f : β → γ) : CoinsOnly (f <$> X) (f <$> P) := fun E ↦ by
  rw [simulateQ_map, StateT.run_map, h E, Functor.map_map, Functor.map_map]

theorem coinsOnly_coinState : CoinsOnly coinState csP := by
  have e : coinState = (fun w : List UInt64 ↦ (Vector.ofFn fun i : Fin 25 ↦ w.getD i.val 0 : KeccakState)) <$>
      (List.range 25).mapM fun _ ↦ coinWord := by
    simp only [coinState, map_eq_bind_pure_comp]
    rfl
  rw [e, csP]
  exact coinsOnly_map (fun E ↦ V5zCore.PlainZkTable.run_mapM_coinWord E _) _

theorem coinsOnly_sampleYs (N : ℕ) : CoinsOnly (sampleYs N) (ysP N) := by
  have e : sampleYs N = (fun l : List (List KeccakState) ↦ (l.map List.toArray).toArray) <$>
      (List.range N).mapM fun _ ↦ (List.range 4).mapM fun _ ↦ coinState := by
    simp only [sampleYs, map_eq_bind_pure_comp]
    rfl
  rw [e, ysP]
  exact coinsOnly_map (coinsOnly_mapM (coinsOnly_mapM coinsOnly_coinState _) _) _

theorem run'_coinsOnly_bind {β γ : Type} {X : OracleComp RandomPermutationOracles β} {P : ProbComp β}
    (h : CoinsOnly X P) (f : β → OracleComp RandomPermutationOracles γ) (E : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles (X >>= f)).run' E =
      P >>= fun w ↦ (simulateQ lazyRandomPermutationOracles (f w)).run' E := by
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, h E, bind_map_left, map_bind]
  rfl

/-- A uniform word: the residue's `UInt64`. -/
def wordOf (n : Fin (2 ^ 64 - 1 + 1)) : UInt64 := UInt64.ofNat n.val

theorem wordOf_injective : Function.Injective wordOf := by
  intro x y h
  have hx : x.val < 2 ^ 64 := Nat.lt_of_lt_of_le x.isLt (by norm_num)
  have hy : y.val < 2 ^ 64 := Nat.lt_of_lt_of_le y.isLt (by norm_num)
  have := congrArg UInt64.toNat h
  simp only [wordOf] at this
  rw [UInt64.toNat_ofNat_of_lt' hx, UInt64.toNat_ofNat_of_lt' hy] at this
  exact Fin.ext this

theorem stateOf_bijective [Fintype KeccakState] :
    Function.Bijective fun f : Fin 25 → Fin (2 ^ 64 - 1 + 1) ↦ (Vector.ofFn (wordOf ∘ f) : KeccakState) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun f g h ↦ ?_, ?_⟩
  · have h' := congrArg Vector.toList h
    simp only [Vector.toList_ofFn] at h'
    have h'' := List.ofFn_injective h'
    funext i
    exact wordOf_injective (congrFun h'' i)
  · rw [card_keccakState, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      show (2 : ℕ) ^ 64 - 1 + 1 = 2 ^ 64 by norm_num, ← pow_mul]

theorem csP_uniform : csP =ᵈ ($ᵗ KeccakState : ProbComp KeccakState) := by
  let _ : SampleableType (Fin (2 ^ 64 - 1 + 1)) := SampleableType.Fin _
  have h25 := mapM_uniform coinP wordOf (EvalDistEq.refl _) 25
  unfold csP
  refine (EvalDistEq.map h25 _).trans ?_
  rw [Functor.map_map]
  have e : (fun a : Fin 25 → Fin (2 ^ 64 - 1 + 1) ↦
      (Vector.ofFn fun i : Fin 25 ↦ (List.ofFn (wordOf ∘ a)).getD i.val 0 : KeccakState)) =
      fun f ↦ (Vector.ofFn (wordOf ∘ f) : KeccakState) := by
    funext f
    ext i hi
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi]
    rfl
  erw [e]
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective stateOf_bijective

/-- The chain answers as an array of arrays, `sampleYs`'s form. -/
def encYs {N : ℕ} (ys : Ys N 3 KeccakState) : Array (Array KeccakState) :=
  ((List.ofFn fun i ↦ List.ofFn (ys i)).map List.toArray).toArray

/-- **`simCommit`'s chain answers are uniform.** -/
theorem ysP_uniform (N : ℕ) : ysP N =ᵈ encYs <$> ($ᵗ (Ys N 3 KeccakState) : ProbComp _) := by
  have h4 := mapM_uniform csP id (by rw [id_map]; exact csP_uniform) 4
  have hN := mapM_uniform _ _ h4 N
  unfold ysP
  refine (EvalDistEq.map hN _).trans ?_
  rw [Functor.map_map]
  exact EvalDistEq.refl _

/-- The digests of `simCommit`'s answers are the chains' digests. -/
theorem digestsOf_encYs {N : ℕ} (ys : Ys N 3 KeccakState) :
    digestsOf (encYs ys) = Array.ofFn (keccakChain.digests ys) := by
  ext i h1 h2
  · simp [digestsOf, encYs]
  · simp [digestsOf, encYs, Chain.digests, Array.getD_eq_getD_getElem?]

end Coins

variable (L : V5zCore.Layout)

/-! ## The real world -/

/-- **The real world after the mask**: the leaf digests, then `postF`. -/
def bodyF (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (ω : Fin L.maskDim → K) : OracleComp RandomPermutationOracles Bool :=
  leafDigestsWithHash (keccak256With queryPermutation) (L.n - laneFold + logInvRate)
      (stackWordFast L.n logInvRate (L.table D ω).toArray) >>= postF L good D mid ω

theorem bodyF_eq (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (ω : Fin L.maskDim → K) :
    bodyF L good D mid ω = commitmentWith queryPermutation L.n (L.table D ω).toArray >>= fun tc ↦
      mid tc.2 >>= fun e ↦ pure (flagOut L good D ω (some (tc.2, e))) := by
  unfold bodyF
  simp only [commitmentWith_eqH, commitmentWithH, commitWithH, LeanVM.Prover.buildTreeWithHash, bind_assoc,
    pure_bind]
  refine bind_congr fun arr ↦ ?_
  simp only [postF, coreM, bind_assoc, pure_bind, LeanVM.Prover.levelsM_eq_withHash]
  rfl

/-- **The real world's bad claim** is the mask, then `bodyF` against the lazily sampled permutation. -/
theorem flagAt_false_eq (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (E₀ : PermutationEdges KeccakState) :
    V5z.StepWT.flagAt L false good D mid E₀ =
      sampP L.maskDim >>= fun ω ↦ (simulateQ lazyRandomPermutationOracles (bodyF L good D mid ω)).run' E₀ := by
  rw [← V5zCore.PlainZkTable.run'_sampleMask_bind, ← V5z.StepWT.run'_progOracle_nil]
  unfold V5z.StepWT.flagAt V5z.StepWT.preOne
  congr 1
  simp only [V5z.StepWT.oneCommit, Bool.false_eq_true, ite_false, liftSim, simulateQ_bind, bind_assoc, pure_bind]
  rw [show L.sampleMask = sampleWords L.maskDim from rfl]
  refine bind_congr fun r ↦ ?_
  rw [bodyF_eq]
  simp only [simulateQ_bind]
  rw [show simulateQ progOracle (commitmentWith queryPermutation L.n (L.table D r).toArray) =
    commitmentWith simPerm L.n (L.table D r).toArray from
      V5z.StepWT.commitmentWith_hom (V5z.StepWT.simHom progOracle) _ _ _]
  refine bind_congr fun ⟨tree, com⟩ ↦ ?_
  simp only [pure_bind, simulateQ_pure]
  refine bind_congr fun e ↦ ?_
  rcases e with b | ⟨st, c, claim⟩ <;> rfl

/-- **The real world's run, mask by mask, is WP-H's real game of the commitment**, the bad claim read off. -/
theorem realFlag_eq (hn6 : 6 ≤ L.n) (hn : L.n ≤ 64) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (E₀ : PermutationEdges KeccakState) (ω : Fin L.maskDim → K) :
    flagOut L good D ω <$> realRun (setupC L D) (commitG L mid) E₀ as₀ ω =
      (simulateQ lazyRandomPermutationOracles (bodyF L good D mid ω)).run' E₀ := by
  have hht : 2 ^ (L.n - laneFold + logInvRate) = nLeaves L := by
    unfold nLeaves
    congr 1
    simp only [laneFold, logInvRate]
    omega
  have hrow := V5zCore.PlainZkTable.stackWordFast_rowOf L (by omega) D ω
  have hlen' : ∀ i, (rowOf L D ω i).length = 64 := V5zCore.PlainZkTable.length_rowOf L D ω
  set M := (List.finRange (nLeaves L)).mapM (fun i ↦ keccakChain.out <$>
    chainHash (DQ := CQ L) (DA := CA) keccakChain (rowOf L D ω i))
  have hLD := V5zCore.PlainZkTable.leafDigests_fwd (DQ := CQ L) (DA := CA) _ hht
    (stackWordFast L.n logInvRate (L.table D ω).toArray) (rowOf L D ω) (fun i ↦ hrow i) hlen'
  have hlift := V5zCore.PlainZkTable.liftComp_leafDigests (DQ := CQ L) (DA := CA) (L.n - laneFold + logInvRate)
    (stackWordFast L.n logInvRate (L.table D ω).toArray)
  -- the leaves leave the data oracle's state alone
  have hM : ∀ p ∈ support ((simulateQ (worldImpl (commitOracle L D) ω fun _ ↦ []) M).run (E₀, as₀)),
      p.2.2 = as₀ := by
    intro p hp
    have : (List.toArray p.1, p.2) ∈
        support ((simulateQ (worldImpl (commitOracle L D) ω fun _ ↦ []) (List.toArray <$> M)).run (E₀, as₀)) := by
      rw [simulateQ_map, StateT.run_map, support_map]
      exact ⟨p, hp, rfl⟩
    rw [← hLD, ← hlift] at this
    erw [run_liftComp_worldImpl] at this
    rw [support_map] at this
    obtain ⟨q, -, hq⟩ := this
    exact (congrArg (fun z ↦ z.2.2) hq).symm
  -- the model's side as the game's
  rw [← V5zCore.PlainZkTable.run'_liftComp (commitOracle L D) ω _ E₀ as₀]
  unfold bodyF
  rw [liftComp_bind, hlift, hLD, bind_map_left]
  rw [V5zCore.PlainZkTable.mapM_bind_congr_len _ (K' := fun ds ↦ liftComp (postF L good D mid ω
      (Array.ofFn fun j : Fin (nLeaves L) ↦ ds.getD j.val default)) _) _ fun ds hds ↦ by
    rw [← List.toArray_ofFn, V5zCore.PlainZkTable.ofFn_getD ds _ (by simpa using hds)]]
  -- the game's side
  unfold realRun
  rw [show (setupC L D).chain = keccakChain from rfl, show (setupC L D).row ω = rowOf L D ω from rfl,
    V5zCore.PlainZkTable.leaves_bind]
  rw [StateT.run'_eq, StateT.run'_eq, simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind,
    map_bind, map_bind, map_bind]
  refine bind_congr_of_forall_mem_support _ fun p hp ↦ ?_
  obtain ⟨ds, E', d⟩ := p
  have hd : d = as₀ := hM _ hp
  subst hd
  have h1 : flagOut L good D ω <$> (simulateQ (worldImpl (setupC L D).data ω fun _ ↦ [])
      (commitG L mid fun j : Fin (nLeaves L) ↦ ds.getD j.val default)).run' (E', as₀) =
      (simulateQ lazyRandomPermutationOracles (postF L good D mid ω
        (Array.ofFn fun j : Fin (nLeaves L) ↦ ds.getD j.val default))).run' E' :=
    run_commitG L good D mid ω (fun j : Fin (nLeaves L) ↦ ds.getD j.val default) E'
  rw [StateT.run'_eq, Functor.map_map] at h1
  dsimp only
  rw [Functor.map_map, ← StateT.run'_eq, V5zCore.PlainZkTable.run'_liftComp]
  exact h1

/-! ## The simulated world -/

/-- **The simulated world's bad claim** is the mask, `simCommit`'s fresh chain answers, then `postF` on their
digests, against the lazily sampled permutation. -/
theorem flagAt_true_eq (hn6 : 6 ≤ L.n) (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (E₀ : PermutationEdges KeccakState) :
    V5z.StepWT.flagAt L true good D mid E₀ =
      sampP L.maskDim >>= fun ω ↦ ysP (nLeaves L) >>= fun ys ↦
        (simulateQ lazyRandomPermutationOracles (postF L good D mid ω (digestsOf ys))).run' E₀ := by
  have hht : 2 ^ height L.n = nLeaves L := by
    unfold height nLeaves
    congr 1
    simp only [laneFold, logInvRate]
    omega
  have key : (V5z.StepWT.preOne L true D mid >>= fun x ↦ pure (V5z.StepWT.flagOf L good D x)) =
      simulateQ progOracle (L.sampleMask >>= fun ω ↦ sampleYs (nLeaves L) >>= fun ys ↦
        postF L good D mid ω (digestsOf ys)) := by
    unfold V5z.StepWT.preOne
    simp only [V5z.StepWT.oneCommit, ite_true, simCommit_eq, liftSim, simulateQ_bind, bind_assoc, pure_bind]
    rw [show L.sampleMask = sampleWords L.maskDim from rfl]
    refine bind_congr fun r ↦ ?_
    rw [← simQ_simPreOC_prog]
    simp only [simPreOC, postF, coreM, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, hht]
    refine bind_congr fun ys ↦ bind_congr fun lv ↦ bind_congr fun z ↦ bind_congr fun e ↦ ?_
    rcases e with b | ⟨st, c, claim⟩ <;> rfl
  unfold V5z.StepWT.flagAt
  rw [key, V5z.StepWT.run'_progOracle_nil, V5zCore.PlainZkTable.run'_sampleMask_bind]
  refine bind_congr fun ω ↦ ?_
  exact run'_coinsOnly_bind (coinsOnly_sampleYs _) _ E₀

/-- **The hybrid game of the commitment, the bad claim read off**: no leaf revealed, so the hybrid's permutation is
the lazily sampled one from `E₀`, and the game's run is `postF` on the fresh digests. -/
theorem hybFlag_eq (good : List E → Prop) {σ : Type} (D : Fin L.dataDim → K)
    (mid : Commitment → OracleComp RandomPermutationOracles (Bool ⊕ (σ × Commitment × Claim)))
    (E₀ : PermutationEdges KeccakState) (ω : Fin L.maskDim → K) (ys : Ys (nLeaves L) 3 KeccakState) :
    flagOut L good D ω <$> hybRun (setupC L D) (commitG L mid) E₀ as₀ ω ys =
      (simulateQ lazyRandomPermutationOracles
        (postF L good D mid ω (Array.ofFn (keccakChain.digests ys)))).run' E₀ := by
  have hI : hybImpl (setupC L D) E₀ ω ys = worldImpl (commitOracle L D) ω fun _ ↦ E₀ := by
    unfold hybImpl
    congr 1
    funext ds
    simp [setupC, commitOracle, Chain.chains]
  unfold hybRun
  rw [hI, run'_worldImpl_proj, List.nil_append]
  exact run_commitG L good D mid ω _ E₀

end

end V5z.FlagStep
