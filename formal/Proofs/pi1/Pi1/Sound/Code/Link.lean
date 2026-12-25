-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.BatchLink
public import Security.Pi1
public import Pi1.Sound.Code.FlockLink
import Pi1.Sound.Code.Values
import Pi1.Sound.Code.PureEq
import Pi1.Sound.Code.Chain
import Pi1.Flock.Bridge.Pure
import KeccakVmProofs.UniStatement.BasicFacts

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

/-- A round without a root reads its `k` scalars. -/
theorem readRound_noRoot (L : Layout) (j k ns : Nat) (hi : L.ints j = 0) (hp : L.pre j = 0) :
    readRound (m := m) L j ⟨false, k, ns⟩ = (fun vals ↦ ((none, vals) : UMsg)) <$> nextScalars (S := E) (M := ChannelM m) k := by
  unfold readRound
  simp [hi, hp, nextScalars_zero, map_eq_bind_pure_comp]

/-- A round with a root reads the scalars before it, the root, then the rest. -/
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

/-- Reading the row counts with their checks is reading all, then requiring the zeros. -/
theorem countBits_obsEq {β : Type} : ∀ (hs : List Nat) (K : List (List E) → ChannelM m β),
    ObsEq ((hs.mapM fun r ↦ do
        let count ← Channel.nextInteger (S := E) (M := ChannelM m) 4
        Channel.requireZero (S := E) (M := ChannelM m) (eBits count (r + 1) 32)
        Channel.requireZero (S := E) (M := ChannelM m) (eBits count r 1 * eBits count 0 r)
        pure ((List.range (r + 1)).map fun b ↦ eBits count b 1)) >>= K)
      ((hs.mapM fun _ ↦ Channel.nextInteger (S := E) (M := ChannelM m) 4) >>= fun ints ↦
        requireZeros (countZerosE hs ints) >>= fun _ ↦ K (countBitsE hs ints))
  | [], K => by simp only [bind_pure_comp, List.mapM_nil, pure_bind, countZerosE, List.zip_nil_left, List.flatMap_nil,
                    requireZeros_nil, countBitsE, List.map_nil]; exact ObsEq.refl _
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

/-- The kernel of the four squares of `c` has 16 weights. -/
theorem length_weights (c : E) : (UniStatement.eqKernel (squaresE c 4)).toList.length = 16 := by
  rw [Array.length_toList, Ids.Facts.size_eqKernel, length_squaresE]; rfl

/-! ## The link -/

/-- `equalRelation` is `pure` of a one-term relation. -/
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

/-- `flockRounds` is the skip's, `14 + κ` zerocheck, the `v_a, v_b` and 11 lincheck rounds. -/
theorem flockRounds_eq : flockRounds shape = ⟨false, 8, 0⟩ :: (List.replicate (14 + kappa shape) ⟨false, 2, 0⟩ ++
    ⟨false, 2, 0⟩ :: List.replicate 11 ⟨false, 2, 0⟩) := by
  rw [flockRounds, zerocheckRounds_eq]
  simp [lincheckRounds, Keccak.logSize, packing, skip]

/-- `C2`'s round is round `28 + κ`. -/
theorem c2Round_eq : c2Round shape = 28 + kappa shape := by
  rw [c2Round, flockRounds_eq]
  simp
  omega

/-- `rounds shape` written out round by round. -/
theorem rounds_eq : rounds shape = ⟨true, shape.heights.length + 1, 3⟩ :: (⟨false, 8, 0⟩ ::
    (List.replicate (14 + kappa shape) ⟨false, 2, 0⟩ ++ ⟨false, 2, 0⟩ :: (List.replicate 11 ⟨false, 2, 0⟩ ++
      ⟨true, Spec.Pi1.kBits + 1, 4⟩ :: ⟨false, valuesCount, 3⟩ :: batchRounds (batchVars shape)))) := by
  rw [rounds, flockRounds_eq]
  simp

end Shape

/-! ## The chain program's run, unrolled -/

/-- Flock's rounds read no integers and nothing before a root, and draw one plain challenge. -/
theorem layout_plain (shape : Shape) (j : Nat) (h0 : 1 ≤ j) (h1 : j < c2Round shape) :
    (layout shape).ints j = 0 ∧ (layout shape).pre j = 0 ∧ (layout shape).draw j = .plain := by
  simp [layout, show j ≠ 0 by omega, show j ≠ c2Round shape by omega, h1]

/-- Only rounds `0` and `c2Round` require zeros. -/
theorem prog_zeros_mid (shape : Shape) (pw : List E) (dn : Done) (msg : UMsg) (h0 : dn.length ≠ 0)
    (h1 : dn.length ≠ c2Round shape) : (prog shape pw).zeros dn msg = [] := by
  simp only [prog, h1, ↓reduceIte, ite_eq_right_iff]
  intro h; exact absurd h h0

/-- Round `0` draws four wide challenges. -/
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

/-- `C2`'s round reads the `64` slices before its root and draws five wide challenges. -/
theorem layout_c2 (shape : Shape) : (layout shape).ints (c2Round shape) = 0 ∧
    (layout shape).pre (c2Round shape) = Spec.Pi1.kBits ∧ (layout shape).draw (c2Round shape) = .wide 5 := by
  have := c2Round_eq shape
  simp [layout, show c2Round shape ≠ 0 by omega]

/-- The values' round reads no integers and draws four wide challenges. -/
theorem layout_vals (shape : Shape) : (layout shape).ints (c2Round shape + 1) = 0 ∧
    (layout shape).pre (c2Round shape + 1) = 0 ∧ (layout shape).draw (c2Round shape + 1) = .wide 4 := by
  simp [layout]

/-- `requireZero x` is `requireZeros [x]`. -/
theorem requireZero_bind {β : Type} (x : E) (k : Unit → ChannelM m β) :
    (Channel.requireZero (S := E) (M := ChannelM m) x >>= k) = (requireZeros [x] >>= k) := by
  simp [requireZeros_cons, requireZeros_nil]

/-- `nextScalars 1` is one `nextScalar` in a list. -/
theorem nextScalars_one : nextScalars (S := E) (M := ChannelM m) 1 =
    (fun a ↦ [a]) <$> Channel.nextScalar (S := E) (M := ChannelM m) := by
  rw [nextScalars_succ, nextScalars_zero]; simp [map_eq_bind_pure_comp]

/-- `nextScalars 7` is seven reads of `nextScalar`. -/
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

/-- `filterMapM` of a pure function is `pure` of `filterMap`. -/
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

/-- `leafChunksOf` is the `filterMap` of `leafChunkOf` over the heap's indexed blocks. -/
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

/-! ## Three combined claims -/

/-- `combineE` returns a claim when some relation is on the commitment. -/
theorem combineE_isSome (rels : List (Relation E)) (c : Commitment) (rho : E) (h : ∃ r ∈ rels, r.commitment = c) :
    (combineE rels c rho).isSome := by
  obtain ⟨r, hr, hc⟩ := h
  have hne : (rels.filter (·.commitment == c)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨r, List.mem_filter.mpr ⟨hr, by simp [hc]⟩⟩
  unfold combineE
  simp [hne]

/-- **One combined claim a commitment**, when each has a relation. -/
theorem filterMap_combine_length (rels : List (Relation E)) (rho : E) (h1 : ∃ r ∈ rels, r.commitment = .c1)
    (h2 : ∃ r ∈ rels, r.commitment = .c2) (h3 : ∃ r ∈ rels, r.commitment = .setup) :
    (commitments.filterMap fun c ↦ (combineE rels c rho).map fun x ↦ (c, x)).length = 3 := by
  have s1 := combineE_isSome rels .c1 rho h1
  have s2 := combineE_isSome rels .c2 rho h2
  have s3 := combineE_isSome rels .setup rho h3
  rw [Option.isSome_iff_exists] at s1 s2 s3
  obtain ⟨a, ha⟩ := s1
  obtain ⟨b, hb⟩ := s2
  obtain ⟨d, hd⟩ := s3
  simp [commitments, ha, hb, hd]

/-- Pushing a relation on `c` gives an array with a relation on `c`. -/
theorem exists_push_self (arr : Array (Relation E)) (x : Relation E) {c : Commitment} (h : x.commitment = c) :
    ∃ r ∈ (arr.push x).toList, r.commitment = c := ⟨x, by simp, h⟩

/-- A push keeps the existence of a relation on `c`. -/
theorem exists_push (arr : Array (Relation E)) (x : Relation E) {c : Commitment}
    (h : ∃ r ∈ arr.toList, r.commitment = c) : ∃ r ∈ (arr.push x).toList, r.commitment = c := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, by simp only [Array.mem_toList_iff, Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil,
                   or_false] at hr ⊢; exact Or.inl hr, hc⟩

theorem heapBlockStepE_fst (h : Nat) (active w : List E) (mr : MainRels)
    (acc : Array (Relation E) × Array (Nat × List Nat)) (bi : Block × Nat) : ∃ x, (heapBlockStepE h active w mr acc bi).1 = acc.1.push x := by
  obtain ⟨rels, lcs⟩ := acc
  obtain ⟨block, index⟩ := bi
  unfold heapBlockStepE
  rcases hb : block.leaves with _ | _ | t | _ <;> simp [hb]

/-- The heap blocks' fold keeps the existence of a relation on `c`. -/
theorem exists_heapFold (h : Nat) (active w : List E) (mr : MainRels) {c : Commitment} :
    ∀ (l : List (Block × Nat)) (acc : Array (Relation E) × Array (Nat × List Nat)),
      (∃ r ∈ acc.1.toList, r.commitment = c) →
        ∃ r ∈ (l.foldl (heapBlockStepE h active w mr) acc).1.toList, r.commitment = c
  | [], _, hacc => hacc
  | bi :: l, acc, hacc => by
    rw [List.foldl_cons]
    refine exists_heapFold h active w mr l _ ?_
    obtain ⟨x, hx⟩ := heapBlockStepE_fst h active w mr acc bi
    rw [hx]
    exact exists_push _ _ hacc

/-- Dropping `A.length + i` from `A ++ B` drops `i` from `B`. -/
theorem drop_length_add {α : Type} (A B : List α) (i : Nat) : (A ++ B).drop (A.length + i) = B.drop i := by
  induction A with
  | nil => simp
  | cons a A ih => simp [Nat.add_right_comm, ih]

/-- A list followed by one value: its first `n = l.length` values are the list, its value at `n` the one added. -/
theorem take_getD_append_singleton {α : Type} (l : List α) (a d : α) {n : Nat} (h : l.length = n) :
    (l ++ [a]).take n = l ∧ (l ++ [a]).getD n d = a := by
  subst h
  simp [List.getD_eq_getElem?_getD]

/-- `foldReads` ignores values past those it reads. -/
theorem foldReads_append {σ α : Type} (step : σ → α → List E → σ) (k : α → Nat) :
    ∀ (l : List α) (s : σ) (vs rest : List E), vs.length = (l.map k).sum →
      foldReads step k l s (vs ++ rest) = foldReads step k l s vs
  | [], _, _, _, _ => rfl
  | a :: l, s, vs, rest, h => by
    simp only [List.map_cons, List.sum_cons] at h
    simp only [foldReads]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      foldReads_append step k l _ _ _ (by simp; omega)]

/-- **The tables' values, then seven**: the tables' reads ignore the seven values after theirs, which are what
follows them. -/
theorem tableReads_seven {tv : List E} (htv : tv.length = (KeccakVm.tables.map tableReadsE).sum) (a b c d e f g : E) :
    (∀ {σ : Type} (st : σ) (step : σ → KeccakVm.Table → List E → σ),
      foldReads step tableReadsE KeccakVm.tables st (tv ++ [a, b, c, d, e, f, g]) =
        foldReads step tableReadsE KeccakVm.tables st tv) ∧
    (tv ++ [a, b, c, d, e, f, g]).drop (KeccakVm.tables.map tableReadsE).sum = [a, b, c, d, e, f, g] :=
  ⟨fun _ _ ↦ foldReads_append _ _ _ _ _ _ htv, List.drop_left' htv⟩

/-- `heapBlockStepE` on the fields of `MainRels` it reads. -/
def heapBlockFieldsE (h : Nat) (active w : List E) (parts : List (TablePart E))
    (memoryPull memoryPush bytecodePull bytecodePush : E) : Array (Relation E) × Array (Nat × List Nat) → Block × Nat →
      Array (Relation E) × Array (Nat × List Nat) :=
  heapBlockStepE h active w ⟨parts, #[], memoryPull, memoryPush, bytecodePull, bytecodePush, 0, 0⟩

theorem heapBlockStepE_fields (h : Nat) (active w : List E) (m : MainRels) :
    heapBlockStepE h active w m =
      heapBlockFieldsE h active w m.parts m.memoryPull m.memoryPush m.bytecodePull m.bytecodePush := rfl

theorem ObsEq.mapM_bind {α β γ : Type} (f : α → ChannelM m β) (l : List α) {g h : List β → ChannelM m γ}
    (hgh : ∀ r : List β, r.length = l.length → ObsEq (g r) (h r)) : ObsEq (l.mapM f >>= g) (l.mapM f >>= h) := by
  rw [mapM_eq_mapMLen, bind_map_left, bind_map_left]
  exact ObsEq.bind_right _ fun r ↦ hgh r.1 r.2

theorem ObsEq.nextScalars_bind {γ : Type} (n : Nat) {g h : List E → ChannelM m γ}
    (hgh : ∀ r : List E, r.length = n → ObsEq (g r) (h r)) :
    ObsEq (nextScalars (S := E) (M := ChannelM m) n >>= g) (nextScalars (S := E) (M := ChannelM m) n >>= h) := by
  rw [nextScalars_eq_vec, bind_map_left, bind_map_left]
  exact ObsEq.bind_right _ fun r ↦ hgh r.1 r.2

/-! ## The verifier's front: the row counts, `C1`, Flock, `C2` -/

/-- **The rounds before the values at `t`**: round `0` (the row counts, `C1`), Flock's, `C2`'s. -/
def frontRounds (shape : Shape) : List Compose.RoundSpec :=
  ⟨true, shape.heights.length + 1, 3⟩ :: (flockRounds shape ++ [⟨true, Spec.Pi1.kBits + 1, 4⟩])

/-- π1-rec4's rounds are the front's, the values' at `t`, then the batch's. -/
theorem rounds_eq_front (shape : Shape) :
    rounds shape = frontRounds shape ++ ⟨false, valuesCount, 3⟩ :: batchRounds (batchVars shape) := by
  simp [rounds, frontRounds]

/-- The front's rounds followed by `rest`, written out round by round. -/
theorem frontRounds_append (shape : Shape) (rest : List Compose.RoundSpec) :
    frontRounds shape ++ rest = ⟨true, shape.heights.length + 1, 3⟩ :: (⟨false, 8, 0⟩ ::
      (List.replicate (14 + kappa shape) ⟨false, 2, 0⟩ ++ ⟨false, 2, 0⟩ :: (List.replicate 11 ⟨false, 2, 0⟩ ++
        ⟨true, Spec.Pi1.kBits + 1, 4⟩ :: rest))) := by
  rw [frontRounds, flockRounds_eq]
  simp

/-- **The transcript before `C2`'s round**: round `0`'s (the row counts `ints`, `C1`'s root and out-of-domain answer,
the bus draw), then Flock's (the coset values and `z`, the zerocheck's rounds, `v_a, v_b` and `α`, the lincheck's). -/
def frontDone (ints : List E) (root1 : Option (E × E)) (ood1 : E) (bus coset : List E) (z : E)
    (zc : List (List E × E)) (vab : List E) (alpha : E) (lc : List (List E × E)) : Done :=
  [((root1, ints ++ [ood1]), bus)] ++ [(((none, coset) : UMsg), [z])] ++
    List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc ++ [(((none, vab) : UMsg), [alpha])] ++
    List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) lc

section Front

variable (shape : Shape) {ints : List E} {root1 : Option (E × E)} {ood1 : E} {bus coset : List E} {z : E}
  {zc : List (List E × E)} {vab : List E} {alpha : E} {lc : List (List E × E)}

/-- The front's transcript has `c2Round shape` rounds. -/
theorem length_frontDone (hzc : zc.length = 14 + kappa shape) (hlc : lc.length = 11) :
    (frontDone ints root1 ood1 bus coset z zc vab alpha lc).length = c2Round shape := by
  simp [frontDone, hzc, hlc, c2Round_eq]
  omega

/-- After the front, round `c2Round shape` is the next one. -/
theorem roundAt_frontDone (hzc : zc.length = 14 + kappa shape) (hlc : lc.length = 11) (r : UMsg × List E)
    (rest : Done) : roundAt (frontDone ints root1 ood1 bus coset z zc vab alpha lc ++ r :: rest) (c2Round shape) = r := by
  have hl : (frontDone ints root1 ood1 bus coset z zc vab alpha lc).length = c2Round shape :=
    length_frontDone shape hzc hlc
  rw [roundAt, ← hl, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

/-- The first `c2Round shape` rounds of a transcript that starts with the front are the front. -/
theorem take_frontDone (hzc : zc.length = 14 + kappa shape) (hlc : lc.length = 11) (rest : Done) :
    (frontDone ints root1 ood1 bus coset z zc vab alpha lc ++ rest).take (c2Round shape) =
      frontDone ints root1 ood1 bus coset z zc vab alpha lc := by
  have hl : (frontDone ints root1 ood1 bus coset z zc vab alpha lc).length = c2Round shape :=
    length_frontDone shape hzc hlc
  rw [← hl, List.take_left]

/-! The rounds a whole transcript reads after the front: `C2`'s round `c`, the values' round `v`, then the batch's
`rest`. -/

/-- Round `0` of a whole transcript is the front's first. -/
theorem roundAt_front_zero (c v : UMsg × List E) (rest : Done) :
    roundAt (frontDone ints root1 ood1 bus coset z zc vab alpha lc ++ [c] ++ [v] ++ rest) 0 =
      ((root1, ints ++ [ood1]), bus) := rfl

/-- Round `c2Round shape` of a whole transcript is `C2`'s. -/
theorem roundAt_front_c2 (hzc : zc.length = 14 + kappa shape) (hlc : lc.length = 11) (c v : UMsg × List E)
    (rest : Done) :
    roundAt (frontDone ints root1 ood1 bus coset z zc vab alpha lc ++ [c] ++ [v] ++ rest) (c2Round shape) = c := by
  simp only [List.append_assoc, List.singleton_append]
  exact roundAt_frontDone shape hzc hlc _ _

/-- Round `c2Round shape + 1` of a whole transcript is the values'. -/
theorem roundAt_front_vals (hzc : zc.length = 14 + kappa shape) (hlc : lc.length = 11) (c v : UMsg × List E)
    (rest : Done) :
    roundAt (frontDone ints root1 ood1 bus coset z zc vab alpha lc ++ [c] ++ [v] ++ rest) (c2Round shape + 1) = v := by
  have hl : (frontDone ints root1 ood1 bus coset z zc vab alpha lc).length = c2Round shape :=
    length_frontDone shape hzc hlc
  simp only [List.append_assoc, List.singleton_append]
  rw [roundAt, ← hl, List.getD_append_right _ _ _ _ (by omega), show ∀ a : Nat, a + 1 - a = 1 by omega]
  rfl

/-- The rounds of a whole transcript after the values' are `rest`. -/
theorem drop_front (hzc : zc.length = 14 + kappa shape) (hlc : lc.length = 11) (c v : UMsg × List E) (rest : Done) :
    (frontDone ints root1 ood1 bus coset z zc vab alpha lc ++ [c] ++ [v] ++ rest).drop (c2Round shape + 2) = rest := by
  have hl : (frontDone ints root1 ood1 bus coset z zc vab alpha lc).length = c2Round shape :=
    length_frontDone shape hzc hlc
  simp only [List.append_assoc, List.singleton_append]
  rw [← hl, drop_length_add]
  rfl

/-- The front written as the rounds Flock's lemmas read: round `0`, the skip's, the zerocheck's, `v_a, v_b`'s, the
lincheck's. -/
theorem frontDone_append (rest : Done) : frontDone ints root1 ood1 bus coset z zc vab alpha lc ++ rest =
    ((root1, ints ++ [ood1]), bus) :: (((none, coset) : UMsg), [z]) ::
      (List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc ++ (((none, vab) : UMsg), [alpha]) ::
        (List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) lc ++ rest)) := by
  simp [frontDone]

/-- **Flock's point** read off a transcript that starts with the front is Flock's output on what it read. -/
theorem flockPointE_frontDone (hzc : zc.length = 14 + kappa shape) (hlc : lc.length = 11) (rest : Done) :
    flockPointE (kappa shape) (frontDone ints root1 ood1 bus coset z zc vab alpha lc ++ rest) =
      flockOutE (shape.heights.getD KeccakVm.opSha3 0) bus[3]! coset z zc vab alpha lc := by
  rw [frontDone_append, flockPointE_eq _ _ _ _ _ _ _ (by simpa using hzc) (by simpa using hlc)]
  simp [valsChal, Function.comp_def]
  rfl
/-- Flock's point read off a whole transcript (the front, `C2`'s round, the values', then `rest`). -/
theorem flockPointE_front (hzc : zc.length = 14 + kappa shape) (hlc : lc.length = 11) (c v : UMsg × List E)
    (rest : Done) :
    flockPointE (kappa shape) (frontDone ints root1 ood1 bus coset z zc vab alpha lc ++ [c] ++ [v] ++ rest) =
      flockOutE (shape.heights.getD KeccakVm.opSha3 0) bus[3]! coset z zc vab alpha lc := by
  simp only [List.append_assoc]
  exact flockPointE_frontDone shape hzc hlc _



/-- **Flock's zero** in `C2`'s round, after the front, is Flock's terminal check on what it read. -/
theorem flockZeroE_frontDone (hzc : zc.length = 14 + kappa shape) (hlc : lc.length = 11) (slices : List E) :
    flockZeroE (kappa shape) (frontDone ints root1 ood1 bus coset z zc vab alpha lc) slices =
      flockTermE (shape.heights.getD KeccakVm.opSha3 0) bus[3]! coset z zc vab alpha lc slices := by
  rw [← List.append_nil (frontDone ..), frontDone_append,
    flockZeroE_eq _ _ _ _ _ _ _ (by simpa using hzc) (by simpa using hlc)]
  simp [valsChal, kappa, Function.comp_def]
  rfl


/-- **`C2`'s round requires Flock's zero**: after the front, the chain program's zero on `C2`'s message (the `64`
slices, then the out-of-domain answer) is Flock's terminal check. -/
theorem prog_zeros_c2 (pw : List E) (hzc : zc.length = 14 + kappa shape) (hlc : lc.length = 11)
    (root2 : Option (E × E)) (slices : List E) (ood2 : E) (hsl : slices.length = 64) :
    (prog shape pw).zeros (frontDone ints root1 ood1 bus coset z zc vab alpha lc) (root2, slices ++ [ood2]) =
      [flockTermE (shape.heights.getD KeccakVm.opSha3 0) bus[3]! coset z zc vab alpha lc slices] := by
  have hl : (frontDone ints root1 ood1 bus coset z zc vab alpha lc).length = c2Round shape :=
    length_frontDone shape hzc hlc
  have hc2 := c2Round_eq shape
  simp only [prog, hl, show c2Round shape ≠ 0 by omega, ↓reduceIte]
  rw [List.take_left' (by simpa [Spec.Pi1.kBits] using hsl), flockZeroE_frontDone shape hzc hlc]

/-- **`C2`'s round runs as the verifier's reads**, observationally: after the front, the `64` slices, Flock's zero,
`C2`'s root and out-of-domain answer and the point draw of five, then `K`, against `C2`'s round then `rest` and `T`,
whenever `K` matches them on the transcript for every `64` slices. -/
theorem c2_obsEq {γ : Type} (pw : List E) (rest : List Compose.RoundSpec) (hzc : zc.length = 14 + kappa shape)
    (hlc : lc.length = 11) (K : List E → E × E → E → List E → ChannelM m γ) (T : Done → ChannelM m γ)
    (hK : ∀ slices root2 ood2 pointDraw, slices.length = 64 →
      ObsEq (K slices root2 ood2 pointDraw) (runRoundsW (prog shape pw) (layout shape) rest
        (frontDone ints root1 ood1 bus coset z zc vab alpha lc ++ [((some root2, slices ++ [ood2]), pointDraw)]) >>= T)) :
    ObsEq (do
        let slices ← nextScalars (S := E) (M := ChannelM m) 64
        Channel.requireZero (S := E) (M := ChannelM m)
          (flockTermE (shape.heights.getD KeccakVm.opSha3 0) bus[3]! coset z zc vab alpha lc slices)
        let root2 ← Channel.nextRoot (S := E) (M := ChannelM m)
        let ood2 ← Channel.nextScalar (S := E) (M := ChannelM m)
        let pointDraw ← Channel.sampleWide (S := E) (M := ChannelM m) 5
        K slices root2 ood2 pointDraw)
      (runRoundsW (prog shape pw) (layout shape) (⟨true, Spec.Pi1.kBits + 1, 4⟩ :: rest)
        (frontDone ints root1 ood1 bus coset z zc vab alpha lc) >>= T) := by
  have hl : (frontDone ints root1 ood1 bus coset z zc vab alpha lc).length = c2Round shape :=
    length_frontDone shape hzc hlc
  rw [runRoundsW_cons, hl, readRound_root _ _ _ _ (layout_c2 shape).1]
  simp only [(layout_c2 shape).2.1, (layout_c2 shape).2.2,
    show Spec.Pi1.kBits = 64 from rfl, show (64 : Nat) + 1 - 64 = 1 from rfl, nextScalars_one, bind_map_left,
    bind_assoc, pure_bind, Draw.run]
  refine ObsEq.nextScalars_bind 64 fun slices hsl ↦ ?_
  rw [requireZero_bind]
  refine (obsEq_requireZeros_read _ _ zeroBlind_nextRoot _).trans (ObsEq.bind_right _ fun root2 ↦ ?_)
  refine (obsEq_requireZeros_read _ _ zeroBlind_nextScalar _).trans (ObsEq.bind_right _ fun ood2 ↦ ?_)
  rw [prog_zeros_c2 shape pw hzc hlc _ _ _ hsl]
  exact ObsEq.bind_right _ fun _ ↦ ObsEq.bind_right _ fun pointDraw ↦ hK slices root2 ood2 pointDraw hsl
end Front

/-- **The values' round** of the chain program, after `C2`'s: it reads the `valuesCount` values, requires no zero and
draws four wide challenges. -/
theorem runRoundsW_vals (shape : Shape) (pw : List E) (rest : List Compose.RoundSpec) (done : Done)
    (h : done.length = c2Round shape + 1) :
    runRoundsW (m := m) (prog shape pw) (layout shape) (⟨false, valuesCount, 3⟩ :: rest) done = (do
      let vals ← nextScalars (S := E) (M := ChannelM m) valuesCount
      let late ← Channel.sampleWide (S := E) (M := ChannelM m) 4
      runRoundsW (prog shape pw) (layout shape) rest (done ++ [(((none, vals) : UMsg), late)])) := by
  have hc2 := c2Round_eq shape
  rw [runRoundsW_cons, h, readRound_noRoot _ _ _ _ (layout_vals shape).1 (layout_vals shape).2.1]
  simp only [prog_zeros_mid shape pw done _ (by omega) (by omega), (layout_vals shape).2.2, requireZeros_nil,
    bind_map_left, pure_bind, Draw.run]

/-- **Flock's rounds run as its reads**, observationally: after round `0`, the coset values and `z`, the zerocheck's
`14 + κ` rounds, `v_a, v_b` and `α`, the lincheck's `11` rounds, then `K`, against Flock's rounds then `rest` and `T`,
whenever `K` matches them on the front's transcript for rounds of those lengths. -/
theorem flock_obsEq {γ : Type} (shape : Shape) (pw : List E) (rest : List Compose.RoundSpec) (ints : List E)
    (root1 : Option (E × E)) (ood1 : E) (bus : List E)
    (K : List E → E → List (List E × E) → List E → E → List (List E × E) → ChannelM m γ) (T : Done → ChannelM m γ)
    (hK : ∀ coset z zc vab alpha lc, zc.length = 14 + kappa shape → lc.length = 11 →
      ObsEq (K coset z zc vab alpha lc) (runRoundsW (prog shape pw) (layout shape) rest
        (frontDone ints root1 ood1 bus coset z zc vab alpha lc) >>= T)) :
    ObsEq (do
        let coset ← nextScalars (S := E) (M := ChannelM m) 8
        let z ← Channel.sample (S := E) (M := ChannelM m)
        let zc ← (List.range (14 + shape.heights.getD KeccakVm.opSha3 0)).mapM fun _ ↦ sumcheckRound (m := m) 3 false
        let vab ← nextScalars (S := E) (M := ChannelM m) 2
        let alpha ← Channel.sample (S := E) (M := ChannelM m)
        let lc ← (List.range 11).mapM fun _ ↦ sumcheckRound (m := m) 3 false
        K coset z zc vab alpha lc)
      (runRoundsW (prog shape pw) (layout shape) (⟨false, 8, 0⟩ :: (List.replicate (14 + kappa shape) ⟨false, 2, 0⟩ ++
        ⟨false, 2, 0⟩ :: (List.replicate 11 ⟨false, 2, 0⟩ ++ rest))) [((root1, ints ++ [ood1]), bus)] >>= T) := by
  have hc2 := c2Round_eq shape
  -- The skip's round: the coset values, `z`.
  rw [runRoundsW_cons]
  simp only [List.length_singleton]
  have hz1 : ∀ msg, (prog shape pw).zeros [((root1, ints ++ [ood1]), bus)] msg = [] :=
    fun msg ↦ prog_zeros_mid shape pw _ msg (by simp) (by simp; omega)
  rw [readRound_noRoot _ 1 8 0 (layout_plain shape 1 le_rfl (by omega)).1 (layout_plain shape 1 le_rfl (by omega)).2.1]
  simp only [hz1, (layout_plain shape 1 le_rfl (by omega)).2.2, requireZeros_nil]
  simp only [bind_map_left, pure_bind, Draw.run, bind_assoc]
  refine ObsEq.bind_right _ fun coset ↦ ObsEq.bind_right _ fun z ↦ ?_
  -- The zerocheck's rounds.
  rw [runRoundsW_append, runRoundsW_flock shape pw _ _ (by simp) (by simp; omega)]
  simp only [bind_map_left, bind_assoc]
  refine ObsEq.mapM_bind _ _ fun zc hzc ↦ ?_
  simp only [List.length_range] at hzc
  replace hzc : zc.length = 14 + kappa shape := hzc
  -- `v_a, v_b`, `α`.
  rw [runRoundsW_cons]
  have hl4 : ([((root1, ints ++ [ood1]), bus)] ++ [(((none, coset) : UMsg), [z])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc).length = 16 + kappa shape := by
    simp [hzc]; omega
  have hz4 : ∀ msg, (prog shape pw).zeros ([((root1, ints ++ [ood1]), bus)] ++ [(((none, coset) : UMsg), [z])] ++
      List.map (fun p ↦ (((none, p.1) : UMsg), [p.2])) zc) msg = [] :=
    fun msg ↦ prog_zeros_mid shape pw _ msg (by omega) (by omega)
  rw [hl4, readRound_noRoot _ _ 2 0 (layout_plain shape _ (by omega) (by omega)).1
    (layout_plain shape _ (by omega) (by omega)).2.1]
  simp only [hz4, (layout_plain shape (16 + kappa shape) (by omega) (by omega)).2.2, requireZeros_nil,
    bind_map_left, pure_bind, Draw.run, bind_assoc]
  refine ObsEq.bind_right _ fun vab ↦ ObsEq.bind_right _ fun alpha ↦ ?_
  -- The lincheck's rounds.
  rw [runRoundsW_append, runRoundsW_flock shape pw _ _ (by simp) (by simp [hzc]; omega)]
  simp only [bind_map_left, bind_assoc]
  refine ObsEq.mapM_bind _ _ fun lc hlc ↦ ?_
  simp only [List.length_range] at hlc
  exact hK coset z zc vab alpha lc hzc hlc

/-- **The verifier's front runs as the chain program's first rounds**, observationally: the row counts with their
checks, `C1`'s root and out-of-domain answer, the bus draw, Flock's reads and its zero, `C2`'s root and out-of-domain
answer and the point draw, then `K`, against the front's rounds then `rest` and `T`, whenever `K` on what was read
matches `rest` and `T` on the transcript (the row counts `ints`, `zc`, `lc` and the `slices` of their lengths). -/
theorem front_obsEq {γ : Type} (shape : Shape) (pw : List E) (rest : List Compose.RoundSpec)
    (K : List (List E) → E × E → E → List E → List E → E → List (List E × E) → List E → E → List (List E × E) →
      List E → E × E → E → List E → ChannelM m γ) (T : Done → ChannelM m γ)
    (hK : ∀ ints root1 ood1 bus coset z zc vab alpha lc slices root2 ood2 pointDraw,
      ints.length = shape.heights.length → zc.length = 14 + kappa shape → lc.length = 11 → slices.length = 64 →
      ObsEq (K (countBitsE shape.heights ints) root1 ood1 bus coset z zc vab alpha lc slices root2 ood2 pointDraw)
        (runRoundsW (prog shape pw) (layout shape) rest
          (frontDone ints (some root1) ood1 bus coset z zc vab alpha lc ++
            [((some root2, slices ++ [ood2]), pointDraw)]) >>= T)) :
    ObsEq (do
        let countBits ← shape.heights.mapM fun r ↦ do
          let count ← Channel.nextInteger (S := E) (M := ChannelM m) 4
          Channel.requireZero (S := E) (M := ChannelM m) (eBits count (r + 1) 32)
          Channel.requireZero (S := E) (M := ChannelM m) (eBits count r 1 * eBits count 0 r)
          pure ((List.range (r + 1)).map fun b ↦ eBits count b 1)
        let root1 ← Channel.nextRoot (S := E) (M := ChannelM m)
        let ood1 ← Channel.nextScalar (S := E) (M := ChannelM m)
        let bus ← Channel.sampleWide (S := E) (M := ChannelM m) 4
        let coset ← nextScalars (S := E) (M := ChannelM m) 8
        let z ← Channel.sample (S := E) (M := ChannelM m)
        let zc ← (List.range (14 + shape.heights.getD KeccakVm.opSha3 0)).mapM fun _ ↦ sumcheckRound (m := m) 3 false
        let vab ← nextScalars (S := E) (M := ChannelM m) 2
        let alpha ← Channel.sample (S := E) (M := ChannelM m)
        let lc ← (List.range 11).mapM fun _ ↦ sumcheckRound (m := m) 3 false
        let slices ← nextScalars (S := E) (M := ChannelM m) 64
        Channel.requireZero (S := E) (M := ChannelM m)
          (flockTermE (shape.heights.getD KeccakVm.opSha3 0) bus[3]! coset z zc vab alpha lc slices)
        let root2 ← Channel.nextRoot (S := E) (M := ChannelM m)
        let ood2 ← Channel.nextScalar (S := E) (M := ChannelM m)
        let pointDraw ← Channel.sampleWide (S := E) (M := ChannelM m) 5
        K countBits root1 ood1 bus coset z zc vab alpha lc slices root2 ood2 pointDraw)
      (runRoundsW (prog shape pw) (layout shape) (frontRounds shape ++ rest) [] >>= T) := by
  have hc2 := c2Round_eq shape
  rw [frontRounds_append, runRoundsW_cons]
  simp only [List.length_nil, bind_assoc]
  -- Round 0: the row counts, `C1`'s root and out-of-domain answer, the wide draw of four.
  refine (countBits_obsEq shape.heights _).trans ?_
  have hr0 : readRound (m := m) (layout shape) 0 ⟨true, shape.heights.length + 1, 3⟩ = (do
      let ints ← shape.heights.mapM fun _ ↦ Channel.nextInteger (S := E) (M := ChannelM m) 4
      let root ← Channel.nextRoot (S := E) (M := ChannelM m)
      let ood ← Channel.nextScalar (S := E) (M := ChannelM m)
      pure ((some root, ints ++ [ood]) : UMsg)) := by
    unfold readRound
    simp [layout, show (0 : Nat) ≠ c2Round shape by omega, nextScalars_zero, nextScalars_succ,
      ← mapM_const_range, map_eq_bind_pure_comp]
  rw [hr0]
  simp only [bind_assoc, pure_bind]
  refine ObsEq.mapM_bind _ _ fun ints hints ↦ ?_
  refine (obsEq_requireZeros_read _ _ zeroBlind_nextRoot _).trans (ObsEq.bind_right _ fun root1 ↦ ?_)
  refine (obsEq_requireZeros_read _ _ zeroBlind_nextScalar _).trans (ObsEq.bind_right _ fun ood1 ↦ ?_)
  have hz0 : (prog shape pw).zeros [] (some root1, ints ++ [ood1]) = countZerosE shape.heights ints := by
    simp [prog, List.take_left' hints]
  rw [hz0]
  refine ObsEq.bind_right _ fun _ ↦ ?_
  rw [layout_draw_zero]
  refine ObsEq.bind_right _ fun bus ↦ ?_
  -- Flock's rounds, then `C2`'s.
  rw [List.nil_append]
  apply flock_obsEq
  intro coset z zc vab alpha lc hzc hlc
  apply c2_obsEq shape pw rest hzc hlc
  intro slices root2 ood2 pointDraw hsl
  exact hK ints root1 ood1 bus coset z zc vab alpha lc slices root2 ood2 pointDraw hints hzc hlc hsl

/-! ## The link -/

/-- **π1-rec4's verifier runs as its chain program** at a valid shape: the front (`front_obsEq`), the values at `t`
with their pure relations and the heap's, the late draw, the batch, then the tail's reduction. -/
theorem reduce_obsEq_of (shape : Shape) (hv : shape.validate = true) (pw : List E) :
    ObsEq (Spec.Pi1.reduce (S := E) (M := ChannelM m) shape pw) (runW (prog shape pw) (layout shape)) := by
  unfold Spec.Pi1.reduce
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, bits_eq, mul_eq, add_eq, one_eq,
    zero_eq, const_eq, mapM_pure_fun, squares_eq, eqKernel_eq, digits_eq, activeVanishingFromBits_eq,
    tablePart_eq _ _ _ (length_weights _), constraintRelation_eq, quotientTerms_eq, combine_eq, target_eq,
    batch_eq, verifyWalked_eq, equalRelation_eq, ite_pure, bind_assoc, bind_map_left]
  unfold runW
  rw [prog_rounds, rounds_eq_front]
  -- The row counts, `C1`, Flock, `C2`.
  apply front_obsEq
  intro ints root1 ood1 bus coset z zc vab alpha lc slices root2 ood2 pointDraw hints hzc hlc hsl
  have hl1 : (frontDone ints (some root1) ood1 bus coset z zc vab alpha lc).length = c2Round shape :=
    length_frontDone shape hzc hlc
  -- The values at `t`, the wide draw of four.
  rw [runRoundsW_vals shape pw _ _ (by simp [hl1])]
  simp only [bind_assoc, valuesCount, nextScalars_add, nextScalars_seven_bind]
  rw [foldlM_reads_var _ tableReadsE (mainTableStepE shape.heights (UniStatement.eqKernel (squaresE bus[0]! 4)).toList
    bus[1]! (digitsE pointDraw[0]! (max shape.heap.h (shape.constraintVars + 4) + 2))) (fun s table ↦ by
      simp [mainTableStepE, map_eq_bind_pure_comp])]
  simp only [bind_map_left]
  refine ObsEq.nextScalars_bind _ fun tv htv ↦ ?_
  refine ObsEq.bind_right _ fun memoryFinalCount ↦ ObsEq.bind_right _ fun address ↦
    ObsEq.bind_right _ fun memoryPull ↦ ObsEq.bind_right _ fun bytecodeFinalCount ↦
    ObsEq.bind_right _ fun bytecodePull ↦ ObsEq.bind_right _ fun heapValue ↦
    ObsEq.bind_right _ fun constraintValue ↦ ?_
  -- `C2`'s heap and quotients (pure), the late draw.
  rw [foldlM_congr_pure _ (heapBlockStepE shape.heap.h
    (((countBitsE shape.heights ints).zip shape.heights).map fun a ↦
      activeVanishingFromBitsE (digitsE pointDraw[0]! (max shape.heap.h (shape.constraintVars + 4) + 2)) a.1 a.2)
    (digitsE pointDraw[0]! (max shape.heap.h (shape.constraintVars + 4) + 2))
    ⟨(foldReads (mainTableStepE shape.heights (UniStatement.eqKernel (squaresE bus[0]! 4)).toList bus[1]!
        (digitsE pointDraw[0]! (max shape.heap.h (shape.constraintVars + 4) + 2))) tableReadsE KeccakVm.tables
        (#[], #[]) tv).1.toList, #[], memoryPull,
      memoryPull + (UniStatement.eqKernel (squaresE bus[0]! 4)).toList[2]! * (1 + memoryFinalCount), bytecodePull,
      bytecodePull + (UniStatement.eqKernel (squaresE bus[0]! 4)).toList[2]! * (1 + bytecodeFinalCount), 0, 0⟩)
    (fun acc bi ↦ ?_)]
  swap
  · obtain ⟨rels, lcs⟩ := acc
    obtain ⟨block, index⟩ := bi
    unfold heapBlockStepE
    rcases hb : block.leaves with _ | _ | t | _ <;> simp [hb]
  simp only [pure_bind, filterMapM_pure, heapFold_snd, ← leafChunksOf_eq, Array.empty_append, List.toList_toArray]
  have hbv : batchVarsOf (stackLayouts shape (c2Columns shape.heap.h (chunks (constraintCount shape))
      (leafChunksOf shape))) = batchVars shape := rfl
  simp only [hbv]
  refine ObsEq.bind_right _ fun late ↦ ?_
  -- The batch.
  rw [runRoundsW_batch shape pw _ _ (by simp [hl1])]
  simp only [bind_map_left]
  refine ObsEq.bind_right _ fun rs ↦ ?_
  rw [filterMap_combine_length _ _ ?h1 ?h2 ?h3]
  case h1 | h2 | h3 =>
    repeat (first
      | (refine exists_push_self _ _ ?_; simp [Relation.commitment, Column.commitment, term]; done)
      | refine exists_push _ _ ?_
      | refine exists_heapFold _ _ _ _ _ _ ?_)
  -- The tail: the three stacks' values, the batch's terminal zero, the reduction.
  rw [show (prog shape pw).tail = 3 from rfl]
  refine ObsEq.nextScalars_bind 3 fun tl htl ↦ ?_
  rw [requireZero_bind]
  refine ObsEq.of_eq ?_
  simp only [prog]
  obtain ⟨hi, ho⟩ := take_getD_append_singleton ints ood1 0 hints
  obtain ⟨hs1, hs2⟩ := take_getD_append_singleton (n := Spec.Pi1.kBits) slices ood2 0 hsl
  obtain ⟨hfr, hd7⟩ := tableReads_seven htv memoryFinalCount address memoryPull bytecodeFinalCount bytecodePull
    heapValue constraintValue
  simp only [finalE, mainRelsE, heapRelationsE, roundAt_front_zero, roundAt_front_c2 shape hzc hlc,
    roundAt_front_vals shape hzc hlc, drop_front shape hzc hlc, flockPointE_front shape hzc hlc, hi, ho, hs1, hs2, hfr,
    hd7, Option.getD_some, heapFold_snd, ← leafChunksOf_eq, Array.empty_append, List.toList_toArray, hbv, List.map_map,
    List.getD_cons_succ, List.getD_cons_zero]
  simp only [heapBlockStepE_fields, finalE.valsChalOf, Function.comp_def, List.headD_cons, Prod.mk.eta,
    List.map_id']

/-- **π1-rec4's verifier runs as its chain program**, at the reference shapes (128 and 8 signatures): `reduce` is
observationally equal to `runW (prog shape publicWords) (layout shape)`, for every lawful monad and permutation. -/
theorem reduce_obsEq (shape : Shape) (hs : shape ∈ Security.Pi1.shapes) (pw : List E) :
    ObsEq (Spec.Pi1.reduce (S := E) (M := ChannelM m) shape pw) (runW (prog shape pw) (layout shape)) := by
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact reduce_obsEq_of _ (by decide +kernel) pw
  · exact reduce_obsEq_of _ (by decide +kernel) pw

end Pi1.Sound.Code

end

/-- info: 'Pi1.Sound.Code.reduce_obsEq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.reduce_obsEq_of

/-- info: 'Pi1.Sound.Code.reduce_obsEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.reduce_obsEq
