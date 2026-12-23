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


end Pi1.Sound.Code

end
