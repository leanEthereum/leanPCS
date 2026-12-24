-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.FlockLink

/-!
# The batch as rounds

`Spec.Pi1.batch` (`crates/leanvm/univariate/src/verifier.rs`, `batch` at π1-rec4) runs the paired sumcheck
(`sumcheck_pairs_drawn(…, 2, vars, true)`: `⌊vars / 2⌋` pair rounds of eight coefficients and a narrow challenge,
then, `vars` odd, one round of two), reads the stacks' values, and requires its terminal zero (**`batch_eq`**): what
it computes is pure (`sumcheckPairsE`, `batchEndE`).
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 LeanVM.Parameters Pi1.Flock

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- A list's `mapM`, with its result's length. -/
def mapMLen {α β : Type} (f : α → ChannelM m β) : (l : List α) → ChannelM m {r : List β // r.length = l.length}
  | [] => pure ⟨[], rfl⟩
  | a :: l => do
    let b ← f a
    let r ← mapMLen f l
    pure ⟨b :: r.1, by simp [r.2]⟩

/-- `mapM` is `mapMLen` with the length proof forgotten. -/
theorem mapM_eq_mapMLen {α β : Type} (f : α → ChannelM m β) : ∀ l : List α, l.mapM f = Subtype.val <$> mapMLen f l
  | [] => by simp [mapMLen]
  | a :: l => by
    rw [List.mapM_cons, mapM_eq_mapMLen f l]
    simp [mapMLen, map_bind]

/-- **What follows a `mapM` sees as many results as items.** -/
theorem mapM_bind_congr {α β γ : Type} (f : α → ChannelM m β) (l : List α) {g h : List β → ChannelM m γ}
    (hgh : ∀ r : List β, r.length = l.length → g r = h r) : l.mapM f >>= g = l.mapM f >>= h := by
  rw [mapM_eq_mapMLen, bind_map_left, bind_map_left]
  exact bind_congr fun r ↦ hgh r.1 r.2

/-- A pair round as the channel reads it: eight coefficients, a narrow challenge. -/
def pairRound : ChannelM m (List E × E) := do
  let vals ← nextScalars (S := E) (M := ChannelM m) 8
  let z ← Channel.sampleNarrow (S := E) (M := ChannelM m)
  pure (vals, z)

/-- **The batch's rounds as the channel reads them**: its pair rounds, then, `vars` odd, its last round. -/
def batchRoundsRead (vars : Nat) : ChannelM m (List (List E × E)) := do
  let ps ← (List.range (vars / 2)).mapM fun _ ↦ pairRound (m := m)
  let ls ← if vars % 2 = 1 then (fun x ↦ [x]) <$> sumcheckRound (m := m) 3 true else pure []
  pure (ps ++ ls)

theorem pairRoundPoly_eq (claim : E) :
    (pairRoundPoly 2 claim : ChannelM m (List E)) =
      (fun vals ↦ pairRoundPolyE 2 claim vals) <$> nextScalars (S := E) (M := ChannelM m) 8 := by
  unfold pairRoundPoly
  rw [show (8 : Nat) = 3 + 5 from rfl, nextScalars_add]
  simp only [map_bind, map_pure, show 4 * 2 - 3 = 5 from rfl]
  refine nextScalars_bind_congr 3 fun low hl ↦ ?_
  refine nextScalars_bind_congr 5 fun high hh ↦ ?_
  rw [foldlM_congr_pure _ (fun (c3 : E) (ck : E × Nat) ↦ if (ck.2 + 4) % 3 = 0 then c3 + ck.1 else c3)
    (fun _ _ ↦ by split_ifs <;> simp)]
  simp [pairRoundPolyE, List.take_left' hl, List.drop_left' hl, List.take_of_length_le (le_of_eq hh), hh]

theorem foldl_zip_snd {α β σ : Type} (g : σ → β → σ) : ∀ (l : List α) (rs : List β) (s : σ),
    (l.zip rs).foldl (fun s ar ↦ g s ar.2) s = (rs.take l.length).foldl g s
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: l, r :: rs, s => by simp [foldl_zip_snd g l rs]

/-- A pair round's step of `sumcheck_pairs_drawn`. -/
def pairStepE (acc : Array E × Array E × E) (rz : List E × E) : Array E × Array E × E :=
  let (point, challenges, claim) := acc
  let message := pairRoundPolyE 2 claim rz.1
  let (y0, y1) := pairPointE rz.2
  ((point.push y0).push y1, challenges.push rz.2, polyEvalE message rz.2)

/-- `sumcheckPairsE` folds the pair rounds, then the last plain round if `vars` is odd. -/
theorem sumcheckPairsE_eq (claim : E) (vars : Nat) (rounds : List (List E × E)) :
    sumcheckPairsE claim 2 vars rounds =
      let acc := (rounds.take (vars / 2)).foldl pairStepE (#[], #[], claim)
      if vars % 2 = 1 then
        let lc := sumcheckFold [none] (rounds.drop (vars / 2)) acc.2.2
        ((acc.1 ++ lc.1.toArray).toList, (acc.2.1 ++ lc.1.toArray).toList, lc.2)
      else (acc.1.toList, acc.2.1.toList, acc.2.2) := rfl

/-- **The paired sumcheck is its rounds, then pure.** -/
theorem sumcheckPairsDrawn_eq (claim : E) (vars : Nat) :
    (sumcheckPairsDrawn claim 2 vars true : ChannelM m (List E × List E × E)) =
      (fun rs ↦ sumcheckPairsE claim 2 vars rs) <$> batchRoundsRead vars := by
  unfold sumcheckPairsDrawn
  rw [foldlM_reads _ (pairRound (m := m)) (fun s _ rz ↦ pairStepE s rz) (fun s _ ↦ by
    obtain ⟨point, challenges, cl⟩ := s
    simp only [pairRoundPoly_eq, pairRound, ite_true, map_bind, bind_map_left]
    refine bind_congr fun vals ↦ bind_congr fun z ↦ ?_
    simp [pairPoint, pairStepE, pairPointE, polyEval_eq, square_eq, add_eq, mul_eq, const_eq])]
  unfold batchRoundsRead
  rw [bind_map_left, map_bind]
  refine mapM_bind_congr _ _ fun ps hps ↦ ?_
  rw [foldl_zip_snd (fun s rz ↦ pairStepE s rz), List.length_range]
  have hl : ps.length = vars / 2 := by simpa using hps
  rw [List.take_of_length_le (le_of_eq hl)]
  simp only [sumcheckPairsE_eq]
  by_cases hodd : vars % 2 = 1
  · simp only [hodd, ↓reduceIte, sumcheckDrawn_eq 3 (by norm_num)]
    simp [List.take_left' hl, List.drop_left' hl]
  · simp [hodd, List.take_of_length_le (le_of_eq hl)]

/-- **The batch is its rounds and the stacks' values, then pure**, its terminal required zero. -/
theorem batch_eq (combined : List (Commitment × Combined E)) (layouts : List (Commitment × StackLayout))
    (ringMap : List E) (lambda : E) :
    (batch combined layouts ringMap lambda : ChannelM m (List (Commitment × List E × E))) = (do
      let rs ← batchRoundsRead (m := m) (batchVarsOf layouts)
      let values ← nextScalars (S := E) (M := ChannelM m) combined.length
      let s := sumcheckPairsE (batchTargetE combined lambda) 2 (batchVarsOf layouts) rs
      Channel.requireZero (S := E) (M := ChannelM m) (batchEndE combined layouts ringMap lambda s.1 s.2.2 values).2
      pure (batchEndE combined layouts ringMap lambda s.1 s.2.2 values).1) := by
  unfold batch
  simp only [zero_eq, one_eq, pure_bind]
  rw [foldlM_congr_pure _ (fun (acc : E × E) (cc : Commitment × Combined E) ↦
    (acc.1 + acc.2 * cc.2.value, acc.2 * lambda)) (fun _ _ ↦ by simp), pure_bind]
  rw [show (List.foldl (fun (acc : E × E) (cc : Commitment × Combined E) ↦ (acc.1 + acc.2 * cc.2.value,
      acc.2 * lambda)) (0, 1) combined).1 = batchTargetE combined lambda from rfl]
  rw [show layouts.foldl (fun m (x : Commitment × StackLayout) ↦ max m x.2.vars) 0 = batchVarsOf layouts from rfl,
    sumcheckPairsDrawn_eq, bind_map_left]
  refine bind_congr fun rs ↦ bind_congr fun values ↦ ?_
  rw [foldlM_congr_pure _ (batchStepE layouts ringMap lambda
    (sumcheckPairsE (batchTargetE combined lambda) 2 (batchVarsOf layouts) rs).1) (fun acc x ↦ ?_), pure_bind]
  · simp [batchEndE]
  · obtain ⟨sum, scale, openings⟩ := acc
    obtain ⟨⟨⟨commitment, claim⟩, value⟩, k⟩ := x
    unfold batchStepE
    simp only [weightAt_eq, pure_bind, add_eq, mul_eq]
    rw [foldlM_congr_pure _ (fun (acc : E) j ↦ acc * (1 +
      (sumcheckPairsE (batchTargetE combined lambda) 2 (batchVarsOf layouts) rs).1[j]!)) (fun _ _ ↦ by simp)]
    simp [batchVarsOf]

end Pi1.Sound.Code

end

/-- info: 'Pi1.Sound.Code.batch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.batch_eq
