module

public import Pi1.Proof.Parts.Phases
public import Common.FieldLaws
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two

/-!
# One Frobenius fold is sound

`ψ^k` is the ring automorphism `a ↦ a^(2^(192 − k))` of `E` (`psi_eq`), the inverse of `φ^k` (`psi_phi`). A fold of
half size `n` turns the claim's discrepancy `δ = c + Σ_(k<2n) ψ^k(t_k)` into `δ + ψ^n(Δ) + λ Δ`, `Δ = R + U` the
message's error against the true upper half `U = Σ_(k<n) ψ^k(t_(k+n))` (`foldDiscrepancy`). A false claim stays
false for every `λ` if `Δ = 0`, and for all `λ` but one otherwise (**`card_foldBad_le_one`**).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1.Keccak Pi1.Statement Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-! ## `φ` and `ψ` -/

theorem phi_eq : ∀ (a : E) (k : ℕ), phi a k = a ^ 2 ^ k
  | a, 0 => by simp [phi]
  | a, k + 1 => by rw [phi, phi_eq, ← sq, ← pow_mul, pow_succ']

theorem pow_two_pow_192 (a : E) : a ^ 2 ^ 192 = a := by
  rw [← E.card]; exact FiniteField.pow_card a

/-- `ψ^k` is `192 − k` Frobenius steps, at `k = 0` too. -/
theorem psi_eq (a : E) (k : ℕ) : psi a k = iterateFrobenius E 2 (192 - k) a := by
  rw [iterateFrobenius_def, psi]
  split_ifs with hk
  · rw [hk, Nat.sub_zero, pow_two_pow_192]
  · rw [phi_eq]

theorem psi_add (a b : E) (k : ℕ) : psi (a + b) k = psi a k + psi b k := by
  simp only [psi_eq, map_add]

theorem psi_mul (a b : E) (k : ℕ) : psi (a * b) k = psi a k * psi b k := by
  simp only [psi_eq, map_mul]

theorem psi_sum (s : Finset ℕ) (f : ℕ → E) (k : ℕ) : psi (∑ i ∈ s, f i) k = ∑ i ∈ s, psi (f i) k := by
  simp only [psi_eq, map_sum]

private theorem pow_two_pow_add_192 (a : E) (j : ℕ) : a ^ 2 ^ (192 + j) = a ^ 2 ^ j := by
  rw [pow_add, pow_mul, pow_two_pow_192]

/-- `ψ^k ∘ φ^k = id` for `k ≤ 192`. -/
theorem psi_phi (a : E) {k : ℕ} (hk : k ≤ 192) : psi (phi a k) k = a := by
  rw [psi_eq, iterateFrobenius_def, phi_eq, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hk, pow_two_pow_192]

/-- `ψ^n ∘ ψ^k = ψ^(n+k)` for `n + k ≤ 192`. -/
theorem psi_psi (a : E) {n k : ℕ} (h : n + k ≤ 192) : psi (psi a k) n = psi a (n + k) := by
  simp only [psi_eq, iterateFrobenius_def, ← pow_mul, ← pow_add]
  rw [show 192 - k + (192 - n) = 192 + (192 - (n + k)) by omega, pow_two_pow_add_192]

/-! ## The discrepancy -/

/-- The true upper half the message `R` stands for, `U = Σ_(k<n) ψ^k(t_(k+n))`. -/
def upperHalf (n : ℕ) (t : ℕ → E) : E := ∑ k ∈ range n, psi (t (k + n)) k

/-- **The fold's discrepancy.** The claim on the folded bundle is the claim on the bundle plus
`ψ^n(U) + λ U` (characteristic two). -/
theorem claimOf_foldBundle (n : ℕ) (hn : 2 * n ≤ 192) (t : ℕ → E) (lam : E) :
    claimOf n (foldBundle n t lam) = claimOf (2 * n) t + psi (upperHalf n t) n + lam * upperHalf n t := by
  have hsplit : claimOf (2 * n) t = claimOf n t + psi (upperHalf n t) n := by
    rw [claimOf, claimOf, two_mul, sum_range_add, upperHalf, psi_sum]
    congr 1
    refine sum_congr rfl fun k hk ↦ ?_
    rw [psi_psi _ (by have := mem_range.mp hk; omega), add_comm n k]
  rw [hsplit, add_assoc (claimOf n t) (psi (upperHalf n t) n), CharTwo.add_self_eq_zero, add_zero, claimOf, claimOf,
    upperHalf, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [foldBundle, psi_add, psi_mul, psi_phi _ (by have := mem_range.mp hk; omega)]

private theorem add_eq_zero_iff {a b : E} : a + b = 0 ↔ a = b := by
  rw [← CharTwo.sub_eq_add, sub_eq_zero]

/-- **One fold is sound.** From a false claim, whatever the message `R`, at most one challenge `λ` makes the folded
claim the claim of the folded bundle. -/
theorem card_foldBad_le_one (n : ℕ) (hn : 2 * n ≤ 192) (t : ℕ → E) (c message : E)
    (hfalse : c ≠ claimOf (2 * n) t) :
    (univ.filter fun lam : E ↦ foldClaim n c message lam = claimOf n (foldBundle n t lam)).card ≤ 1 := by
  refine card_le_one.mpr fun l₁ h₁ l₂ h₂ ↦ ?_
  simp only [mem_filter, mem_univ, true_and, foldClaim, claimOf_foldBundle n hn] at h₁ h₂
  set T := claimOf (2 * n) t
  set U := upperHalf n t
  -- The discrepancy after the fold is `δ + ψ^n(Δ) + λ Δ` with `δ = c + T`, `Δ = R + U`.
  have key : ∀ l, c + psi message n + l * message = T + psi U n + l * U →
      (c + T + psi (message + U) n) = l * (message + U) := by
    intro l h
    rw [← add_eq_zero_iff, psi_add, mul_add]
    rw [show c + T + (psi message n + psi U n) + (l * message + l * U) =
      (c + psi message n + l * message) + (T + psi U n + l * U) by ring, h, CharTwo.add_self_eq_zero]
  have e₁ := key l₁ h₁
  have e₂ := key l₂ h₂
  by_cases hΔ : message + U = 0
  · rw [hΔ, mul_zero, psi_eq, map_zero, add_zero, add_eq_zero_iff] at e₁
    exact absurd e₁ hfalse
  · exact mul_right_cancel₀ hΔ (e₁.symm.trans e₂)

end Pi1.Proof

end
