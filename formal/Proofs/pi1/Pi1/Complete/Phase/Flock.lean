-- New here: the calls of the honest Flock prover over the random permutation.
module

public import Pi1.Complete.Phase.Back
public import Spec.Pi1.Prover.Flock

/-!
# Flock's calls

Flock's prover (`Spec/Pi1/Prover/Flock.lean`) draws the skip's challenge, one a zerocheck round, the lincheck's `α`
and one a lincheck round, and writes the coset's `8` values, two a round, `v_a`, `v_b` and the `64` slices
(`cosetValues_length`, `zFold_size`, `linRounds_size`): **`wcost_flockProve`**.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.Pi1.FlockProver
open PcsUse (Always always_bind always_pure)

/-- **An invariant of a loop in `Id`.** -/
theorem id_forIn_inv {α β : Type} (P : β → Prop) (f : α → β → Id (ForInStep β))
    (hf : ∀ a b, P b → P (Id.run (f a b)).value) : ∀ (l : List α) (b : β), P b → P (Id.run (forIn l b f))
  | [], b, hb => hb
  | a :: l, b, hb => by
    rw [List.forIn_cons, Id.run_bind]
    have h := hf a b hb
    generalize Id.run (f a b) = r at h ⊢
    rcases r with b' | b'
    · exact h
    · exact id_forIn_inv P f hf l b' h

/-- **Round 1's message has eight values.** -/
theorem cosetValues_length (n : Nat) (r : List E) (a b c : Array UInt64) : (cosetValues n r a b c).length = 8 := by
  unfold cosetValues
  rw [Id.run_bind, Id.run_pure, Array.length_toList]
  refine id_forIn_inv (fun s : Array E ↦ s.size = 8) _ (fun w s hs ↦ ?_) _ _ (by simp)
  dsimp only
  split
  · simp only [Id.run_bind, Id.run_pure]
    exact id_forIn_inv (fun s : Array E ↦ s.size = 8) _ (fun i s hs ↦ by simpa using hs) _ _ hs
  · exact hs

/-- **`z` folded at the instance point has `2^17` columns.** -/
theorem zFold_size (z : Array UInt64) (e : Array E) : (zFold z e).size = 2 ^ Keccak.logSize := by
  unfold zFold
  rw [Id.run_bind, Id.run_pure]
  refine id_forIn_inv (fun s : Array E ↦ s.size = 2 ^ Keccak.logSize) _ (fun o s hs ↦ ?_) _ _ (by simp)
  simp only [Id.run_bind, Id.run_pure, ForInStep.value]
  refine id_forIn_inv (fun s : Array E ↦ s.size = 2 ^ Keccak.logSize) _ (fun w s hs ↦ ?_) _ _ hs
  split
  · simp only [Id.run_bind, Id.run_pure, ForInStep.value]
    refine id_forIn_inv (fun s : Array E ↦ s.size = 2 ^ Keccak.logSize) _ (fun bit s hs ↦ ?_) _ _ hs
    split
    · simpa using hs
    · exact hs
  · exact hs

/-! ## The rounds -/

/-- **The zerocheck's rounds**: a challenge and `48` bytes a round. -/
theorem wcost_zcRounds : ∀ (l chis : List E) (a b c : Array E),
    WCost (zcRounds Rpm.queryPermutation l chis a b c) l.length (48 * l.length) 0
  | [], _, _, _, _ => wcost_pure _
  | _ :: rest, chis, a, b, c => by
    unfold zcRounds
    refine WCost.mono (wcost_bind (wcost_send _) fun _ ↦ wcost_bind (wcost_send _) fun _ ↦
      wcost_bind wcost_sampleW fun chi ↦ wcost_zcRounds rest _ _ _ _) ?_ ?_ ?_ <;> simp <;> omega

/-- **The lincheck's rounds**: a challenge and `48` bytes a round. -/
theorem wcost_linRounds : ∀ (count : Nat) (rs : List E) (u v : Array E),
    WCost (linRounds Rpm.queryPermutation count rs u v) count (48 * count) 0
  | 0, _, _, _ => wcost_pure _
  | count + 1, rs, u, v => by
    unfold linRounds
    refine WCost.mono (wcost_bind (wcost_send _) fun _ ↦ wcost_bind (wcost_send _) fun _ ↦
      wcost_bind wcost_sampleW fun r ↦ wcost_linRounds count _ _ _) ?_ ?_ ?_ <;> omega

theorem foldTop_size (t : Array E) (r : E) : (foldTop t r).size = t.size / 2 := by simp [foldTop]

/-- **The lincheck's rounds halve the folded `z`.** -/
theorem walw_linRounds : ∀ (count : Nat) (rs : List E) (u v : Array E),
    WAlw (linRounds Rpm.queryPermutation count rs u v) fun o ↦ o.2.size = v.size / 2 ^ count
  | 0, _, _, v => walw_pure (by simp)
  | count + 1, rs, u, v => by
    unfold linRounds
    refine walw_bind_true fun _ ↦ walw_bind_true fun _ ↦ walw_bind_true fun r ↦ fun c ↦
      PcsUse.Always.mono (fun x hx ↦ ?_) (walw_linRounds count _ _ _ c)
    rw [hx, foldTop_size, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-! ## Flock's prover -/

theorem powSquares_length (first : E) (count : Nat) : (powSquares first count).length = count := by
  simp [powSquares]

theorem fixedChallenges_length : fixedChallenges.length = 7 := rfl

/-- **The zerocheck**: its skip's challenge and its rounds, `n = logN − 3` of them (at least the seven fixed). -/
theorem wcost_zerocheckProve (logN : Nat) (eqFirst : E) (z : Array UInt64) (hn : 7 ≤ logN - 3) :
    WCost (zerocheckProve Rpm.queryPermutation logN eqFirst z) (1 + (logN - 3)) (192 + 48 * (logN - 3) + 48) 0 := by
  unfold zerocheckProve
  dsimp only
  have hr : (fixedChallenges ++ powSquares eqFirst (logN - 3 - nFixedChallenges)).length = logN - 3 := by
    rw [List.length_append, fixedChallenges_length, powSquares_length]
    simp only [nFixedChallenges]
    omega
  refine WCost.mono (wcost_bind ((wcost_sendAll _).mono le_rfl (le_of_eq (by rw [cosetValues_length])) le_rfl)
    fun _ ↦ wcost_bind wcost_sampleW fun zSkip ↦ wcost_bind (wcost_zcRounds _ [] _ _ _) (fun res ↦ ?tail)
      (S2 := 0) (W2 := 48) (C2 := 0))
    ?_ ?_ ?_
  case tail =>
    rcases res with ⟨chis, vA, vB, vC⟩
    exact (wcost_bind (wcost_send _) fun _ ↦ wcost_bind (wcost_send _) fun _ ↦ wcost_pure _).mono le_rfl
      (by omega) le_rfl
  · simp only [hr]
    omega
  · simp only [hr]
    omega
  · omega

/-- **The lincheck**: `α`, its `11` rounds, the `64` slices. -/
theorem wcost_lincheckProve (zSkip : E) (chi : List E) (z : Array UInt64) :
    WCost (lincheckProve Rpm.queryPermutation zSkip chi z) 12 (48 * 11 + 24 * 64) 0 := by
  unfold lincheckProve
  dsimp only
  refine WCost.mono (wcost_bind wcost_sampleW fun alpha ↦ wcost_bind_always (wcost_linRounds _ _ _ _)
    (Q := fun o ↦ o.2.size = 64)
    (fun c ↦ PcsUse.Always.mono (fun r hr ↦ by
      simp only at hr
      rw [hr, zFold_size]
      rfl) (walw_linRounds _ _ _ _ c))
    (fun res hres ↦ ?tail) (S2 := 0) (W2 := 24 * 64) (C2 := 0) le_rfl le_rfl le_rfl)
    ?_ ?_ ?_
  case tail =>
    rcases res with ⟨rounds, slices⟩
    refine wcost_bind ((wcost_sendAll _).mono le_rfl (le_of_eq (by rw [Array.length_toList]; exact congrArg _ hres))
      le_rfl) fun _ ↦ wcost_pure _
  all_goals simp [Keccak.logSize, packing]

/-- **Flock's prover**: at most `logN + 11` challenges and `48 · logN + 2160` bytes, at `logN ≥ 10`. -/
theorem wcost_flockProve (logN : Nat) (eqFirst : E) (z : Array K) (hn : 10 ≤ logN) :
    WCost (flockProve Rpm.queryPermutation logN eqFirst z) (logN + 11) (48 * logN + 2160) 0 := by
  unfold flockProve
  split
  · exact (wcost_pure _).mono (Nat.zero_le _) (Nat.zero_le _) le_rfl
  · refine WCost.mono (wcost_bind (wcost_zerocheckProve logN eqFirst _ (by omega)) (fun res ↦ ?tail)
      (S2 := 12) (W2 := 48 * 11 + 24 * 64) (C2 := 0)) ?_ ?_ ?_
    case tail =>
      rcases res with ⟨zSkip, chi, a, b, c⟩
      exact wcost_map _ (wcost_lincheckProve zSkip chi _)
    all_goals omega

end Pi1.Complete

end

/-- info: 'Pi1.Complete.wcost_flockProve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.wcost_flockProve
