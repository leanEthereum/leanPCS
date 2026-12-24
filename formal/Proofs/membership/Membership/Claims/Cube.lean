-- Ported from b928045d:formal/legacy/Completeness/Completeness/{Tables,Honest,Read}.lean (`idx`, `idx_cons`, `idx_lt`,
-- `idx_bitsOf`, `testBit_idx`, `bitsOf_idx`), with `Membership.F0.bitsOf`.
module

public import Membership.F0.Basis

/-!
# A cube point as a number

`cubeIdx b = Σ_{b k} 2^k`, the number whose bits are `b`, and its inverse `Membership.F0.bitsOf`.
-/

@[expose] public section

open Finset

namespace Membership.Claims

open Membership.F0 (bitsOf)

/-- The number whose bits are `b`. -/
def cubeIdx {M : ℕ} (b : Fin M → Bool) : ℕ := ∑ k : Fin M, if b k then 2 ^ (k : ℕ) else 0

theorem cubeIdx_snoc {M : ℕ} (b : Fin M → Bool) (x : Bool) :
    cubeIdx (Fin.snoc b x : Fin (M + 1) → Bool) = cubeIdx b + if x then 2 ^ M else 0 := by
  unfold cubeIdx
  rw [Fin.sum_univ_castSucc]
  simp

theorem cubeIdx_cons {M : ℕ} (x : Bool) (b : Fin M → Bool) :
    cubeIdx (Fin.cons x b : Fin (M + 1) → Bool) = (if x then 1 else 0) + 2 * cubeIdx b := by
  unfold cubeIdx
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by split_ifs <;> ring

theorem cubeIdx_lt : ∀ {M : ℕ} (b : Fin M → Bool), cubeIdx b < 2 ^ M
  | 0, b => by simp [cubeIdx]
  | M + 1, b => by
    have h := cubeIdx_lt (M := M) (Fin.init b)
    have e : b = Fin.snoc (Fin.init b) (b (Fin.last M)) := (Fin.snoc_init_self b).symm
    rw [e, cubeIdx_snoc]
    split_ifs <;> rw [pow_succ] <;> omega

theorem bitsOf_succ (V n : ℕ) :
    bitsOf (V + 1) n = Fin.cons (n.testBit 0) (bitsOf V (n / 2)) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rfl
  · simp only [bitsOf, Fin.cons_succ, Fin.val_succ]
    rw [← Nat.testBit_div_two]

theorem cubeIdx_bitsOf : ∀ (V n : ℕ), n < 2 ^ V → cubeIdx (bitsOf V n) = n
  | 0, n, h => by simp [cubeIdx]; omega
  | V + 1, n, h => by
    have h2 : n / 2 < 2 ^ V := by
      rw [pow_succ, mul_comm] at h
      exact Nat.div_lt_of_lt_mul h
    rw [bitsOf_succ, cubeIdx_cons, cubeIdx_bitsOf V (n / 2) h2]
    have := Nat.mod_add_div n 2
    simp only [Nat.testBit_zero, decide_eq_true_eq]
    split_ifs with h1 <;> omega

theorem testBit_cubeIdx : ∀ {V : ℕ} (b : Fin V → Bool) (k : Fin V), (cubeIdx b).testBit k = b k
  | 0, _, k => k.elim0
  | V + 1, b, k => by
    obtain ⟨x, c, rfl⟩ : ∃ x c, b = Fin.cons x c := ⟨b 0, Fin.tail b, (Fin.cons_self_tail b).symm⟩
    rw [cubeIdx_cons]
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.val_zero, Fin.cons_zero, Nat.testBit_zero]
      cases x <;> simp
    · simp only [Fin.val_succ, Fin.cons_succ, Nat.testBit_succ]
      have : ((if x = true then 1 else 0) + 2 * cubeIdx c) / 2 = cubeIdx c := by split_ifs <;> omega
      rw [this, testBit_cubeIdx]

theorem bitsOf_cubeIdx {V : ℕ} (b : Fin V → Bool) : bitsOf V (cubeIdx b) = b :=
  funext fun k => testBit_cubeIdx b k

end Membership.Claims

end
