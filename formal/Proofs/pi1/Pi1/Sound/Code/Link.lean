-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.BatchLink

/-!
# π1-rec4's verifier runs as its chain program

**`reduce_obsEq`**: at the reference shapes, `Spec.Pi1.reduce shape publicWords` on `E` (`ChannelM m`, any lawful
monad, any permutation) is observationally equal (`ObsEq`: the same result, and on success the same stream, cursor,
bytes absorbed, state and verdict on the values required zero) to `runW (prog shape publicWords) (layout shape)`.
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 LeanVM.Parameters Pi1.Flock UniSound

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-! ## Rounds of the layout -/

theorem readRound_noRoot (L : Layout) (j k ns : Nat) (hi : L.ints j = 0) (hp : L.pre j = 0) :
    readRound (m := m) L j ⟨false, k, ns⟩ = (fun vals ↦ ((none, vals) : UMsg)) <$> nextScalars (S := E) (M := ChannelM m) k := by
  unfold readRound
  simp [hi, hp, nextScalars_zero, map_eq_bind_pure_comp]

theorem readRound_root (L : Layout) (j k ns : Nat) (hi : L.ints j = 0) :
    readRound (m := m) L j ⟨true, k, ns⟩ = (do
      let pre ← nextScalars (S := E) (M := ChannelM m) (L.pre j)
      let root ← Channel.nextRoot (S := E) (M := ChannelM m)
      let post ← nextScalars (S := E) (M := ChannelM m) (k - L.pre j)
      pure ((some root, pre ++ post) : UMsg)) := by
  unfold readRound
  simp [hi, map_eq_bind_pure_comp]

/-- **Rounds with no root, no zeros and one draw**, read one after the other. -/
theorem runRoundsW_replicate {α : Type} (P : ChainProg α) (L : Layout) (k : Nat) (d : Draw) :
    ∀ (n : Nat) (done : Done),
      (∀ j, done.length ≤ j → j < done.length + n → L.ints j = 0 ∧ L.pre j = 0 ∧ L.draw j = d) →
      (∀ dn msg, done.length ≤ dn.length → dn.length < done.length + n → P.zeros dn msg = []) →
      runRoundsW (m := m) P L (List.replicate n ⟨false, k, 0⟩) done =
        (fun rs ↦ done ++ rs.map fun (vals, chs) ↦ (((none, vals) : UMsg), chs)) <$>
          (List.range n).mapM fun _ ↦ (do
            let vals ← nextScalars (S := E) (M := ChannelM m) k
            let chs ← d.run (m := m)
            pure (vals, chs))
  | 0, done, _, _ => by simp [runRoundsW_nil]
  | n + 1, done, hl, hz => by
    obtain ⟨hi, hp, hd⟩ := hl done.length le_rfl (by omega)
    rw [List.replicate_succ, runRoundsW_cons, readRound_noRoot L _ k 0 hi hp, List.range_succ_eq_map,
      List.mapM_cons, List.mapM_map]
    simp only [map_bind, bind_map_left, bind_assoc, hd, pure_bind]
    refine bind_congr fun vals ↦ ?_
    rw [hz done _ le_rfl (by omega), requireZeros_nil, pure_bind]
    refine bind_congr fun chs ↦ ?_
    simp only [Function.comp_def]
    rw [runRoundsW_replicate P L k d n (done ++ [((none, vals), chs)]) (fun j h1 h2 ↦ hl j (by simp at h1; omega)
      (by simp at h2; omega)) (fun dn msg h1 h2 ↦ hz dn msg (by simp at h1; omega) (by simp at h2; omega))]
    simp

/-! ## Round `0`: the row counts -/

/-- **The row counts' reads and checks** (`reduce`'s step 0) are the integers read, then their checks, observationally. -/
theorem mapM_pure_fun {α β : Type} (f : α → β) (l : List α) :
    l.mapM (fun a ↦ (pure (f a) : ChannelM m β)) = pure (l.map f) :=
  mapM_congr_pure _ f (fun _ ↦ rfl) l

theorem countBits_obsEq {β : Type} : ∀ (hs : List Nat) (K : List (List E) → ChannelM m β),
    ObsEq ((hs.mapM fun r ↦ do
        let count ← Channel.nextInteger (S := E) (M := ChannelM m) 4
        Channel.requireZero (S := E) (M := ChannelM m) (eBits count (r + 1) 32)
        Channel.requireZero (S := E) (M := ChannelM m) (eBits count r 1 * eBits count 0 r)
        pure ((List.range (r + 1)).map fun b ↦ eBits count b 1)) >>= K)
      ((hs.mapM fun _ ↦ Channel.nextInteger (S := E) (M := ChannelM m) 4) >>= fun ints ↦
        requireZeros (countZerosE hs ints) >>= fun _ ↦ K (countBitsE hs ints))
  | [], K => by simp [countZerosE, countBitsE, requireZeros_nil]; exact ObsEq.refl _
  | r :: hs, K => by
    simp only [List.mapM_cons, bind_assoc, pure_bind]
    refine ObsEq.bind_right _ fun count ↦ ?_
    refine ObsEq.trans (q := requireZeros [eBits count (r + 1) 32, eBits count r 1 * eBits count 0 r] >>= fun _ ↦
      (hs.mapM fun _ ↦ Channel.nextInteger (S := E) (M := ChannelM m) 4) >>= fun ints ↦
        requireZeros (countZerosE hs ints) >>= fun _ ↦ K (((List.range (r + 1)).map fun b ↦ eBits count b 1) ::
          countBitsE hs ints)) ?_ ?_
    · simp only [requireZeros_cons, requireZeros_nil, bind_assoc, pure_bind]
      exact ObsEq.bind_right _ fun _ ↦ ObsEq.bind_right _ fun _ ↦
        countBits_obsEq hs (fun x ↦ K (((List.range (r + 1)).map fun b ↦ eBits count b 1) :: x))
    · refine (obsEq_requireZeros_read _ _ (zeroBlind_mapM _ (fun _ ↦ zeroBlind_nextInteger 4) _) _).trans ?_
      refine ObsEq.of_eq (bind_congr fun ints ↦ ?_)
      simp only [countZerosE, countBitsE, List.zip_cons_cons, List.flatMap_cons, List.map_cons,
        List.cons_append, List.nil_append, requireZeros_cons, requireZeros_nil, bind_assoc, pure_bind]


theorem length_eqKernel (point : List E) : (UniStatement.eqKernel point).size = 2 ^ point.length := by
  unfold UniStatement.eqKernel
  have : ∀ (l : List E) (a : Array E), (l.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) a).size =
      a.size * 2 ^ l.length := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x l ih => intro a; rw [List.foldl_cons, ih]; simp [pow_succ]; ring
  rw [this]; simp

theorem length_weights (c : E) : (UniStatement.eqKernel (squaresE c 4)).toList.length = 16 := by
  rw [Array.length_toList, length_eqKernel, length_squaresE]; rfl

/-! ## The link -/


theorem equalRelation_eq (column : Column) (point : List E) (value : E) :
    (equalRelation column point value : ChannelM m (Relation E)) = pure ⟨[term column point 1], value⟩ := by
  simp [equalRelation]

theorem mapM_map_result {α β γ : Type} (f : α → ChannelM m β) (g : β → γ) :
    ∀ l : List α, l.mapM (fun a ↦ g <$> f a) = (·.map g) <$> l.mapM f
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, mapM_map_result f g l, map_bind, bind_map_left, map_pure, List.map_cons]

/-! ## The shape's rounds -/

section Shape

variable (shape : Shape)

theorem zerocheckRounds_eq : zerocheckRounds shape = 14 + kappa shape := by
  simp only [zerocheckRounds, flockLogN, kappa, nFixedChallenges, skip, keccakR1csLogSize]
  omega

theorem flockRounds_eq : flockRounds shape = ⟨false, 8, 0⟩ :: (List.replicate (14 + kappa shape) ⟨false, 2, 0⟩ ++
    ⟨false, 2, 0⟩ :: List.replicate 11 ⟨false, 2, 0⟩) := by
  rw [flockRounds, zerocheckRounds_eq]
  simp [lincheckRounds, Keccak.logSize, packing, skip]

theorem c2Round_eq : c2Round shape = 28 + kappa shape := by
  rw [c2Round, flockRounds_eq]
  simp
  omega

theorem rounds_eq : rounds shape = ⟨true, shape.heights.length + 1, 3⟩ :: (⟨false, 8, 0⟩ ::
    (List.replicate (14 + kappa shape) ⟨false, 2, 0⟩ ++ ⟨false, 2, 0⟩ :: (List.replicate 11 ⟨false, 2, 0⟩ ++
      ⟨true, Spec.Pi1.kBits + 1, 4⟩ :: ⟨false, valuesCount, 3⟩ :: batchRounds (batchVars shape)))) := by
  rw [rounds, flockRounds_eq]
  simp

end Shape


/-! ## The chain program's run, unrolled -/

/-- A round with no root of the transcript. -/
def toRound (r : List E × List E) : UMsg × List E := ((none, r.1), r.2)

theorem layout_plain (shape : Shape) (j : Nat) (h0 : 1 ≤ j) (h1 : j < c2Round shape) :
    (layout shape).ints j = 0 ∧ (layout shape).pre j = 0 ∧ (layout shape).draw j = .plain := by
  simp [layout, show j ≠ 0 by omega, show j ≠ c2Round shape by omega, h1]

theorem prog_zeros_mid (shape : Shape) (pw : List E) (dn : Done) (msg : UMsg) (h0 : dn.length ≠ 0)
    (h1 : dn.length ≠ c2Round shape) : (prog shape pw).zeros dn msg = [] := by
  simp only [prog, h1, ↓reduceIte, ite_eq_right_iff]
  intro h; exact absurd h h0


theorem layout_draw_zero (shape : Shape) : (layout shape).draw 0 = .wide 4 := by simp [layout]

/-- **Flock's rounds of two coefficients in the chain program**: sumcheck rounds. -/
theorem runRoundsW_flock (shape : Shape) (pw : List E) (n : Nat) (done : Done) (h1 : 1 ≤ done.length)
    (h2 : done.length + n ≤ c2Round shape) :
    runRoundsW (m := m) (prog shape pw) (layout shape) (List.replicate n ⟨false, 2, 0⟩) done =
      (fun rs ↦ done ++ rs.map fun p ↦ (((none, p.1) : UMsg), [p.2])) <$>
        (List.range n).mapM fun _ ↦ sumcheckRound (m := m) 3 false := by
  rw [runRoundsW_replicate _ _ 2 .plain n done (fun j hj1 hj2 ↦ layout_plain shape j (by omega) (by omega))
    (fun dn msg hd1 hd2 ↦ prog_zeros_mid shape pw dn msg (by omega) (by omega))]
  have he : (fun (_ : Nat) ↦ (do
      let vals ← nextScalars (S := E) (M := ChannelM m) 2
      let chs ← Draw.plain.run (m := m)
      pure (vals, chs))) = fun _ ↦ (fun p : List E × E ↦ (p.1, [p.2])) <$> sumcheckRound (m := m) 3 false := by
    funext _
    simp [sumcheckRound, Draw.run, map_eq_bind_pure_comp]
  rw [he, mapM_map_result, Functor.map_map]
  simp [Function.comp_def]


theorem layout_c2 (shape : Shape) : (layout shape).ints (c2Round shape) = 0 ∧
    (layout shape).pre (c2Round shape) = Spec.Pi1.kBits ∧ (layout shape).draw (c2Round shape) = .wide 5 := by
  have := c2Round_eq shape
  simp [layout, show c2Round shape ≠ 0 by omega]

theorem layout_vals (shape : Shape) : (layout shape).ints (c2Round shape + 1) = 0 ∧
    (layout shape).pre (c2Round shape + 1) = 0 ∧ (layout shape).draw (c2Round shape + 1) = .wide 4 := by
  simp [layout]

theorem requireZero_bind {β : Type} (x : E) (k : Unit → ChannelM m β) :
    (Channel.requireZero (S := E) (M := ChannelM m) x >>= k) = (requireZeros [x] >>= k) := by
  simp [requireZeros_cons, requireZeros_nil]

theorem nextScalars_one : nextScalars (S := E) (M := ChannelM m) 1 =
    (fun a ↦ [a]) <$> Channel.nextScalar (S := E) (M := ChannelM m) := by
  rw [nextScalars_succ, nextScalars_zero]; simp [map_eq_bind_pure_comp]


theorem nextScalars_seven_bind {β : Type} (f : List E → ChannelM m β) :
    (nextScalars (S := E) (M := ChannelM m) 7 >>= f) = (do
      let a1 ← Channel.nextScalar (S := E) (M := ChannelM m)
      let a2 ← Channel.nextScalar (S := E) (M := ChannelM m)
      let a3 ← Channel.nextScalar (S := E) (M := ChannelM m)
      let a4 ← Channel.nextScalar (S := E) (M := ChannelM m)
      let a5 ← Channel.nextScalar (S := E) (M := ChannelM m)
      let a6 ← Channel.nextScalar (S := E) (M := ChannelM m)
      let a7 ← Channel.nextScalar (S := E) (M := ChannelM m)
      f [a1, a2, a3, a4, a5, a6, a7]) := by
  simp [nextScalars_succ, nextScalars_zero, bind_assoc]


theorem filterMapM_pure {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMapM (fun a ↦ (pure (f a) : ChannelM m (Option β))) = pure (l.filterMap f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMapM_cons, pure_bind, List.filterMap_cons]
    cases f a <;> simp [ih]

/-- The leaf-quotient chunks of a heap block, as `reduce` records them. -/
def leafChunkOf (bi : Block × Nat) : Option (Nat × List Nat) :=
  match bi.1.leaves with
  | .unused => none
  | .memory => some (bi.2, chunks (degree (2 * (2 ^ bi.1.r - 1)) (2 ^ bi.1.r) + 1))
  | .bytecode => some (bi.2, chunks (degree (2 * (2 ^ bi.1.r - 1)) (2 ^ bi.1.r) + 1))
  | .table tIdx => some (bi.2, chunks (tableLeafCount (KeccakVm.tables.getD tIdx default) bi.1.r))

/-- **The heap's leaf chunks do not depend on the values.** -/
theorem heapFold_snd (h : Nat) (active w : List E) (mr : MainRels) :
    ∀ (l : List (Block × Nat)) (acc : Array (Relation E) × Array (Nat × List Nat)),
      (l.foldl (heapBlockStepE h active w mr) acc).2 = acc.2 ++ (l.filterMap leafChunkOf).toArray
  | [], acc => by simp
  | bi :: l, acc => by
    rw [List.foldl_cons, heapFold_snd h active w mr l]
    obtain ⟨block, index⟩ := bi
    obtain ⟨rels, lcs⟩ := acc
    unfold heapBlockStepE leafChunkOf
    rcases hb : block.leaves with _ | _ | t | _ <;> simp [hb]

theorem leafChunksOf_eq (shape : Shape) : leafChunksOf shape = shape.heap.blocks.zipIdx.filterMap leafChunkOf := by
  rfl


theorem layout_batch (shape : Shape) (j : Nat) (h : c2Round shape + 2 ≤ j) :
    (layout shape).ints j = 0 ∧ (layout shape).pre j = 0 ∧ (layout shape).draw j = .narrow := by
  have := c2Round_eq shape
  simp [layout, show j ≠ 0 by omega, show j ≠ c2Round shape by omega, show ¬ j < c2Round shape by omega,
    show j ≠ c2Round shape + 1 by omega]

theorem runRoundsW_last (shape : Shape) (pw : List E) (done : Done) (h : c2Round shape + 2 ≤ done.length) :
    runRoundsW (m := m) (prog shape pw) (layout shape) [⟨false, 2, 0⟩] done =
      (fun p ↦ done ++ [(((none, p.1) : UMsg), [p.2])]) <$> sumcheckRound (m := m) 3 true := by
  have hz : ∀ msg, (prog shape pw).zeros done msg = [] := fun msg ↦
    prog_zeros_mid shape pw _ msg (by have := c2Round_eq shape; omega) (by have := c2Round_eq shape; omega)
  rw [runRoundsW_cons, readRound_noRoot _ _ _ _ (layout_batch shape _ h).1 (layout_batch shape _ h).2.1,
    (layout_batch shape _ h).2.2]
  simp [hz, requireZeros_nil, runRoundsW_nil, Draw.run, sumcheckRound]

/-- **The batch's rounds in the chain program** are the batch's reads. -/
theorem runRoundsW_batch (shape : Shape) (pw : List E) (vars : Nat) (done : Done)
    (h : c2Round shape + 2 ≤ done.length) :
    runRoundsW (m := m) (prog shape pw) (layout shape) (batchRounds vars) done =
      (fun rs ↦ done ++ rs.map fun p ↦ (((none, p.1) : UMsg), [p.2])) <$> batchRoundsRead (m := m) vars := by
  have hc := c2Round_eq shape
  unfold batchRounds batchRoundsRead
  rw [runRoundsW_append, runRoundsW_replicate _ _ 8 .narrow _ done (fun j hj1 _ ↦ layout_batch shape j (by omega))
    (fun dn msg hd1 _ ↦ prog_zeros_mid shape pw dn msg (by omega) (by omega))]
  have he : (fun (_ : Nat) ↦ (do
      let vals ← nextScalars (S := E) (M := ChannelM m) 8
      let chs ← Draw.narrow.run (m := m)
      pure (vals, chs))) = fun _ ↦ (fun p : List E × E ↦ (p.1, [p.2])) <$> pairRound (m := m) := by
    funext _
    simp [pairRound, Draw.run, map_eq_bind_pure_comp]
  rw [he, mapM_map_result]
  simp only [bind_map_left, map_bind]
  refine mapM_bind_congr (m := m) _ _ fun ps hps ↦ ?_
  split_ifs with hodd
  · rw [runRoundsW_last shape pw _ (by simp; omega)]
    simp [Function.comp_def]
  · simp [runRoundsW_nil, Function.comp_def]


theorem ObsEq.mapM_bind {α β γ : Type} (f : α → ChannelM m β) (l : List α) {g h : List β → ChannelM m γ}
    (hgh : ∀ r : List β, r.length = l.length → ObsEq (g r) (h r)) : ObsEq (l.mapM f >>= g) (l.mapM f >>= h) := by
  rw [mapM_eq_mapMLen, bind_map_left, bind_map_left]
  exact ObsEq.bind_right _ fun r ↦ hgh r.1 r.2

theorem ObsEq.nextScalars_bind {γ : Type} (n : Nat) {g h : List E → ChannelM m γ}
    (hgh : ∀ r : List E, r.length = n → ObsEq (g r) (h r)) :
    ObsEq (nextScalars (S := E) (M := ChannelM m) n >>= g) (nextScalars (S := E) (M := ChannelM m) n >>= h) := by
  rw [nextScalars_eq_vec, bind_map_left, bind_map_left]
  exact ObsEq.bind_right _ fun r ↦ hgh r.1 r.2

/-! ## The link -/

end Pi1.Sound.Code

end
