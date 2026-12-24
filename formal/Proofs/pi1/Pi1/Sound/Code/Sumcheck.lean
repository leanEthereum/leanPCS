module

public import Pi1.Sound.Code.Prog
public import Pi1.Flock.Bridge.Pure

/-!
# The sumcheck as a chain program

`Spec.Pi1.sumcheckDrawn claim count equalities narrowed` (`transcript.rs`, `sumcheck_drawn`) on `E` over `ChannelM m`:
one round an entry of `equalities`, each reading `count − 1` coefficients (with an eq factor, `c1, c2, …`; without,
`c0, c2, …`) and drawing one challenge (narrow when `narrowed`). It is the chain of those rounds and a pure fold of
them (`sumcheckDrawn_eq`): its point and last claim are `sumcheckOut` of the rounds' coefficients and challenges.

* `nextScalars_succ`: a read of `n + 1` scalars is one scalar, then `n`;
* `polyEval_eq`: Horner's rule on `E` is `pure` (`polyEvalE`);
* `sumcheckRoundPoly_eq`: a round's polynomial is its coefficients read, then `roundPolyE`.
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics UniSound

/-! ## The pure parts -/

/-- `poly_eval(coefficients, point)` on `E`: Horner from the top. -/
def polyEvalE (coefficients : List E) (point : E) : E :=
  coefficients.reverse.foldl (fun acc c ↦ acc * point + c) 0

/-- `sumcheck_round_poly(count, claim, eq_factor)` on `E`, of the coefficients read: with `r`, `c1, c2, …` and
`c0 = claim + r Σ c_(≥1)`; without, `c0, c2, …` and `c1 = claim + Σ c_(≥2)`. -/
def roundPolyE (claim : E) (eqFactor : Option E) (vals : List E) : List E :=
  match eqFactor with
  | none => [vals.headD 0, claim + UniStatement.esum (vals.drop 1)] ++ vals.drop 1
  | some r => [claim + r * UniStatement.esum vals] ++ vals

/-- **The sumcheck's point and last claim** from its rounds' coefficients and challenges, from the claim `claim`. -/
def sumcheckFold (eqs : List (Option E)) (rounds : List (List E × E)) (claim : E) : List E × E :=
  let r := (eqs.zip rounds).foldl (fun (s : Array E × E) ar ↦
    (s.1.push ar.2.2, polyEvalE (roundPolyE s.2 ar.1 ar.2.1) ar.2.2)) ((#[] : Array E), claim)
  (r.1.toList, r.2)

section Lemmas

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- A read of `n + 1` scalars is one scalar, then `n`. -/
theorem nextScalars_succ (n : Nat) :
    nextScalars (S := E) (M := ChannelM m) (n + 1) = (do
      let a ← Channel.nextScalar (S := E) (M := ChannelM m)
      let t ← nextScalars (S := E) (M := ChannelM m) n
      pure (a :: t)) := by
  simp only [nextScalars, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
  rfl

/-- `polyEval` is `pure` of `polyEvalE`. -/
theorem polyEval_eq (coefficients : List E) (point : E) :
    (polyEval coefficients point : ChannelM m E) = pure (polyEvalE coefficients point) := by
  simp only [polyEval, Pi1.Flock.zero_eq, pure_bind, polyEvalE]
  exact Pi1.Flock.foldlM_congr_pure _ _ (fun _ _ ↦ by simp) _ 0

theorem sumcheckRoundPoly_eq (count : Nat) (hc : 2 ≤ count) (claim : E) (eqFactor : Option E) :
    (sumcheckRoundPoly count claim eqFactor : ChannelM m (List E)) =
      (fun vals ↦ roundPolyE claim eqFactor vals) <$> nextScalars (S := E) (M := ChannelM m) (count - 1) := by
  cases eqFactor with
  | none =>
    obtain ⟨k, rfl⟩ : ∃ k, count = k + 2 := ⟨count - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega, nextScalars_succ]
    simp only [sumcheckRoundPoly, Pi1.Flock.sumList_eq, Pi1.Flock.add_eq, pure_bind, map_bind, map_pure,
      roundPolyE, List.headD_cons, List.drop_succ_cons, List.drop_zero, show k + 2 - 2 = k by omega]
  | some r =>
    simp only [sumcheckRoundPoly, Pi1.Flock.sumList_eq, Pi1.Flock.mul_eq, Pi1.Flock.add_eq, pure_bind, roundPolyE,
      map_eq_bind_pure_comp]
    rfl

/-- **A fold whose every step reads the same round** is the rounds read, then the fold of their values. -/
theorem foldlM_reads {σ α ρ : Type} (f : σ → α → ChannelM m σ) (round : ChannelM m ρ) (step : σ → α → ρ → σ)
    (hf : ∀ s a, f s a = (fun r ↦ step s a r) <$> round) :
    ∀ (l : List α) (s : σ), l.foldlM f s =
      (fun rs ↦ (l.zip rs).foldl (fun s ar ↦ step s ar.1 ar.2) s) <$> l.mapM (fun _ ↦ round)
  | [], s => by simp
  | a :: l, s => by
    rw [List.foldlM_cons, hf, List.mapM_cons, bind_map_left]
    simp only [map_bind, map_pure]
    refine bind_congr fun r ↦ ?_
    rw [foldlM_reads f round step hf l (step s a r), map_eq_bind_pure_comp]
    rfl

/-- **One round of the sumcheck** as the channel reads it: its `count − 1` coefficients, its challenge. -/
def sumcheckRound (count : Nat) (narrowed : Bool) : ChannelM m (List E × E) := do
  let vals ← nextScalars (S := E) (M := ChannelM m) (count - 1)
  let ch ← if narrowed then Channel.sampleNarrow (S := E) (M := ChannelM m)
    else Channel.sample (S := E) (M := ChannelM m)
  pure (vals, ch)

/-- **The sumcheck is its rounds, then a pure fold** (`count ≥ 2`): `sumcheckDrawn` reads one round an entry of
`eqs` and returns `sumcheckFold` of them. -/
theorem sumcheckDrawn_eq (count : Nat) (hc : 2 ≤ count) (claim : E) (eqs : List (Option E)) (narrowed : Bool) :
    (sumcheckDrawn claim count eqs narrowed : ChannelM m (List E × E)) =
      (fun rs ↦ sumcheckFold eqs rs claim) <$> eqs.mapM (fun _ ↦ sumcheckRound count narrowed) := by
  unfold sumcheckDrawn
  rw [foldlM_reads _ (sumcheckRound count narrowed)
    (fun s eq r ↦ (s.1.push r.2, polyEvalE (roundPolyE s.2 eq r.1) r.2)) (fun s eq ↦ by
      obtain ⟨point, cl⟩ := s
      simp only [sumcheckRoundPoly_eq count hc, sumcheckRound, map_bind, bind_map_left]
      refine bind_congr fun vals ↦ ?_
      cases narrowed <;> simp [polyEval_eq])]
  simp only [bind_map_left, sumcheckFold]
  rfl

end Lemmas

end Pi1.Sound.Code

end

/-- info: 'Pi1.Sound.Code.sumcheckDrawn_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.sumcheckDrawn_eq
