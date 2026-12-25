-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Flock.Uni.Shape
public import Pi1.Flock.Uni.RoundByRound
public import Pi1.Rounds.Flock

@[expose] public section

/-!
# Congruence of the bad sets

The sumcheck's true claims and its rounds' bad sets, and the zerocheck's, read only the challenges before their
round (`trueAt_congr`, `claimAt_castSucc_congr`, `sumBad_congr'`, `zcBad_congr`). And Flock's verifier has `7` fixed
challenges (`length_fixedChallenges`).
-/

namespace Pi1.Flock.Uni

open KeccakVmProofs.UniStatement Pi1.Rounds LeanVM.Parameters LeanVM.Semantics Finset Polynomial
open LeanVM.Protocol (Column)

/-- There are `7` fixed challenges. -/
theorem length_fixedChallenges : Flock.fixedChallenges.length = 7 := rfl

/-! ## Congruence of the bad sets -/

section Congr

variable {F : Type*} [Field F]

theorem trueAt_congr : ∀ (m : ℕ) (w : Fin m → Option F) (Φ : (Fin m → F) → F) (χ χ' : Fin m → F)
    (j : Fin (m + 1)), (∀ i : Fin m, i.val < j.val → χ i = χ' i) →
    trueAt m w Φ χ j = trueAt m w Φ χ' j
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, w, Φ, χ, χ', j, h => by
    refine Fin.cases (fun _ ↦ rfl) (fun j h ↦ ?_) j h
    rw [trueAt_succ, trueAt_succ, h 0 (Nat.succ_pos _)]
    exact trueAt_congr m _ _ _ _ j fun i hi ↦ h i.succ (by simpa using hi)

theorem claimAt_castSucc_congr {m : ℕ} (c₀ : F) (q q' : Fin m → F[X]) (χ χ' : Fin m → F) (j : Fin m)
    (hq : ∀ i : Fin m, i.val < j.val → q i = q' i) (hχ : ∀ i : Fin m, i.val < j.val → χ i = χ' i) :
    claimAt c₀ q χ j.castSucc = claimAt c₀ q' χ' j.castSucc := by
  obtain ⟨_ | k, hk⟩ := j
  · rfl
  · have e : (Fin.castSucc ⟨k + 1, hk⟩ : Fin (m + 1)) = (⟨k, by omega⟩ : Fin m).succ :=
      Fin.ext rfl
    rw [e]
    show (q _).eval (χ _) = (q' _).eval (χ' _)
    rw [hq _ (by simp), hχ _ (by simp)]

variable [Fintype F] [DecidableEq F]

/-- Round `j`'s bad challenges read its message and the challenges before it only. -/
theorem sumBad_congr' (d : ℕ) : ∀ (m : ℕ) (w : Fin m → Option F) (Φ : (Fin m → F) → F)
    (q q' : Fin m → F[X]) (χ χ' : Fin m → F) (j : Fin m), q j = q' j →
    (∀ i : Fin m, i.val < j.val → χ i = χ' i) →
    sumBad d m w Φ q χ j = sumBad d m w Φ q' χ' j
  | 0, _, _, _, _, _, _, j, _, _ => j.elim0
  | m + 1, w, Φ, q, q', χ, χ', j, hq, h => by
    refine Fin.cases (fun hq _ ↦ ?_) (fun j hq h ↦ ?_) j hq h
    · simp only [sumBad, Fin.cases_zero, hq]
    · rw [sumBad_succ, sumBad_succ, h 0 (Nat.succ_pos _)]
      exact sumBad_congr' d m _ _ _ _ _ _ j hq fun i hi ↦ h i.succ (by simpa using hi)

/-- **A zerocheck round's bad challenges** read the messages up to it and the challenges before
it only. -/
theorem zcBad_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (node : Bool × ι → F)
    (A B Z : ι → Cube n → F) (pin : Cube n → F) (τ : Fin n → F) (z c₀ : F) (q q' : Fin n → F[X])
    (χ χ' : Fin n → F) (j : Fin n) (hq : ∀ i : Fin n, i.val ≤ j.val → q i = q' i)
    (hχ : ∀ i : Fin n, i.val < j.val → χ i = χ' i) :
    zcBad node A B Z pin τ z c₀ q χ j = zcBad node A B Z pin τ z c₀ q' χ' j := by
  unfold zcBad
  rw [claimAt_castSucc_congr c₀ q q' χ χ' j (fun i hi ↦ hq i hi.le) hχ,
    trueAt_congr n _ _ χ χ' j.castSucc (fun i hi ↦ hχ i (by simpa using hi)),
    pointBad_congr n _ χ χ' j hχ, sumBad_congr' 2 n _ _ q q' χ χ' j (hq j le_rfl) hχ]

end Congr

end Pi1.Flock.Uni

end
