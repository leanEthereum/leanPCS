module

public import Base.Heap.Cantor
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The positions' vanishing polynomial

`Z_V = S^m` (`QuotientSecurity.digitPoly m`, the verifier's `w_m`) vanishes on `V_m = {ω_i : i < 2^m}` for a Cantor
basis, and the layout lemma takes four facts of it (`Vanishing`): it vanishes on the positions, has degree `N = 2^m`,
`L_0 = Z_V / X` sums to `1` over `V_m` (`L_0` is the Lagrange polynomial of `0`: `Z_V`'s coefficient of `x` is `1`,
`S`'s derivative being `1`), and **a polynomial of degree below `N − 1` sums to zero over `V_m`** (Lagrange's
interpolation: only `x^(N−1)` has a nonzero sum over an `F_2`-subspace of `N` points). `vanishing_digitPoly` proves them
for a Cantor basis.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi2.Piop

open Finset Polynomial QuotientSecurity

variable {F : Type} [Field F] [CharP F 2]

/-- **What the layout lemma takes of `Z_V`**: on the points `ω_i`, `i < N`. -/
structure Vanishing (N : ℕ) (ω : ℕ → F) (Z : F[X]) : Prop where
  two_le : 2 ≤ N
  omega_zero : ω 0 = 0
  eval_omega : ∀ i < N, Z.eval (ω i) = 0
  natDegree_eq : Z.natDegree = N
  sum_divX : ∑ i ∈ range N, (Z /ₘ X).eval (ω i) = 1
  sum_low : ∀ p : F[X], p.natDegree + 2 ≤ N → ∑ i ∈ range N, p.eval (ω i) = 0

/-! ## `S^m` -/

/-- **The digit polynomial `S^k` is monic of degree `2^k`.** -/
theorem digitPoly_monic : ∀ k : ℕ, (digitPoly k : F[X]).Monic ∧ (digitPoly k : F[X]).natDegree = 2 ^ k
  | 0 => ⟨monic_X, by simp [digitPoly]⟩
  | k + 1 => by
    obtain ⟨hm, hd⟩ := digitPoly_monic k
    have hlt : ((X : F[X])).degree < ((X : F[X]) ^ 2).degree := by
      rw [degree_X, degree_X_pow]; exact_mod_cast (by norm_num : (1 : ℕ) < 2)
    have hq : ((X : F[X]) ^ 2 + X).Monic := Monic.add_of_left (monic_X_pow 2) hlt
    have hqd : ((X : F[X]) ^ 2 + X).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
    have h0 : (digitPoly k : F[X]).natDegree ≠ 0 := by rw [hd]; exact (Nat.two_pow_pos k).ne'
    refine ⟨hq.comp hm h0, ?_⟩
    show ((X ^ 2 + X).comp (digitPoly k)).natDegree = 2 ^ (k + 1)
    rw [natDegree_comp, hqd, hd, pow_succ, mul_comm]

/-- **The derivative of `S^k` is `1`.** -/
theorem derivative_digitPoly : ∀ k : ℕ, derivative (digitPoly k : F[X]) = 1
  | 0 => by simp [digitPoly]
  | k + 1 => by
    show derivative ((X ^ 2 + X : F[X]).comp (digitPoly k)) = 1
    rw [derivative_comp, derivative_digitPoly k]
    have : derivative (X ^ 2 + X : F[X]) = 1 := by
      simp only [derivative_add, derivative_X_pow, derivative_X]
      have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
      simp [h2]
    simp [this]

/-- **`S^k` has coefficient `1` at `x`.** -/
theorem coeff_one_digitPoly (k : ℕ) : (digitPoly k : F[X]).coeff 1 = 1 := by
  have h := congrArg (fun p ↦ p.coeff 0) (derivative_digitPoly (F := F) k)
  simpa [coeff_derivative] using h

/-! ## Sums over a subspace -/

variable {n : ℕ} (B : CantorBasis F n)

/-- **The product of the other points' differences is the same for every point** of `V_L`. -/
theorem prod_erase_add_eq {L : ℕ} {i : ℕ} (hi : i < 2 ^ L) :
    ∏ j ∈ (range (2 ^ L)).erase i, (Heap.omega B i - Heap.omega B j) =
      ∏ k ∈ (range (2 ^ L)).erase 0, Heap.omega B k := by
  refine Finset.prod_nbij' (fun j ↦ i ^^^ j) (fun k ↦ i ^^^ k) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    (fun j _ ↦ by simp) (fun k _ ↦ by simp) (fun j _ ↦ ?_)
  · rw [Finset.mem_erase, Finset.mem_range] at hj ⊢
    refine ⟨fun h ↦ hj.1 ?_, Nat.xor_lt_two_pow hi hj.2⟩
    have := congrArg (i ^^^ ·) h
    simpa [← Nat.xor_assoc] using this
  · rw [Finset.mem_erase, Finset.mem_range] at hk ⊢
    refine ⟨fun h ↦ hk.1 ?_, Nat.xor_lt_two_pow hi hk.2⟩
    have := congrArg (i ^^^ ·) h
    simpa [← Nat.xor_assoc] using this
  · rw [Heap.omega_xor, sub_eq_add_neg, CharTwo.neg_eq]

theorem prod_erase_ne_zero {L : ℕ} (hL : L ≤ n) : ∏ k ∈ (range (2 ^ L)).erase 0, Heap.omega B k ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  rw [Finset.mem_erase, Finset.mem_range] at hk
  exact Heap.omega_ne_zero B (Nat.pos_of_ne_zero hk.1)
    (lt_of_lt_of_le hk.2 (Nat.pow_le_pow_right (by norm_num) hL))

/-- **Lagrange's basis polynomial's coefficient of `x^(card − 1)`**: the product of the inverse differences. -/
theorem coeff_basis_top [DecidableEq F] {ι : Type} [DecidableEq ι] (s : Finset ι) (v : ι → F) {i : ι} (hi : i ∈ s) :
    (Lagrange.basis s v i).coeff (s.card - 1) = ∏ j ∈ s.erase i, (v i - v j)⁻¹ := by
  have hdeg : ∀ j ∈ s.erase i, (Lagrange.basisDivisor (v i) (v j)).natDegree ≤ 1 := fun j _ ↦ by
    unfold Lagrange.basisDivisor
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp
  have key := Polynomial.coeff_prod_of_natDegree_le (s := s.erase i)
    (fun j ↦ Lagrange.basisDivisor (v i) (v j)) 1 hdeg
  have hc : s.card - 1 = (s.erase i).card * 1 := by rw [Finset.card_erase_of_mem hi, mul_one]
  unfold Lagrange.basis
  rw [hc]
  refine key.trans (Finset.prod_congr rfl fun j _ ↦ ?_)
  unfold Lagrange.basisDivisor
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C]
  simp

/-- **A polynomial of degree below `2^L − 1` sums to zero over `V_L`** (`L ≤ n`). -/
theorem sum_eval_eq_zero_of_natDegree_lt {L : ℕ} (hL : L ≤ n) (p : F[X]) (hp : p.natDegree + 2 ≤ 2 ^ L) :
    ∑ i ∈ range (2 ^ L), p.eval (Heap.omega B i) = 0 := by
  classical
  set s := range (2 ^ L)
  have hinj : Set.InjOn (Heap.omega B) s := fun a ha b hb h ↦ by
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have hn : 2 ^ L ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hL
    exact Heap.omega_injOn B (by omega) (by omega) h
  have hdeg : p.degree < s.card := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact_mod_cast (by omega : p.natDegree < 2 ^ L)
  have hint := Lagrange.eq_interpolate hinj hdeg
  have hcoef : p.coeff (s.card - 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.card_range]; omega)
  rw [hint, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoef
  set c := ∏ k ∈ (range (2 ^ L)).erase 0, Heap.omega B k with hc
  have hterm : ∀ i ∈ s, (C (p.eval (Heap.omega B i)) * Lagrange.basis s (Heap.omega B) i).coeff (s.card - 1) =
      p.eval (Heap.omega B i) * c⁻¹ := by
    intro i hi
    rw [Polynomial.coeff_C_mul, coeff_basis_top s _ hi, Finset.prod_inv_distrib,
      prod_erase_add_eq B (Finset.mem_range.mp hi)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul] at hcoef
  rcases mul_eq_zero.mp hcoef with h | h
  · exact h
  · exact absurd (inv_eq_zero.mp h) (prod_erase_ne_zero B hL)

/-- **`S^m` on a Cantor basis** (`m ≤ n`, `1 ≤ m`): the four facts of `Vanishing`. -/
theorem vanishing_digitPoly {m : ℕ} (hm : m ≤ n) (h1 : 1 ≤ m) :
    Vanishing (2 ^ m) (Heap.omega B) (digitPoly m) := by
  have hnm : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hm
  have hev : ∀ i < 2 ^ m, (digitPoly m : F[X]).eval (Heap.omega B i) = 0 := by
    intro i hi
    rw [digitPoly_eval, Heap.sq_iterate_omega B m (by omega), Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt hi, Heap.omega_zero]
  have hroot : (digitPoly m : F[X]).IsRoot 0 := by
    have := hev 0 (Nat.two_pow_pos m)
    rwa [Heap.omega_zero] at this
  have hmul : X * (digitPoly m /ₘ X) = (digitPoly m : F[X]) := by
    simpa using (Polynomial.mul_divByMonic_eq_iff_isRoot (p := (digitPoly m : F[X])) (a := (0 : F))).mpr hroot
  refine ⟨?_, Heap.omega_zero B, hev, (digitPoly_monic m).2, ?_, fun p hp ↦
    sum_eval_eq_zero_of_natDegree_lt B hm p hp⟩
  · calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h1
  · rw [Finset.sum_eq_single 0]
    · rw [Heap.omega_zero, ← coeff_zero_eq_eval_zero]
      have := congrArg (fun p ↦ p.coeff 1) hmul
      simp only [coeff_X_mul] at this
      rw [this, coeff_one_digitPoly]
    · intro i hi h0
      have hi' := Finset.mem_range.mp hi
      have hne : Heap.omega B i ≠ 0 := Heap.omega_ne_zero B (Nat.pos_of_ne_zero h0) (by omega)
      have h := congrArg (fun p ↦ p.eval (Heap.omega B i)) hmul
      simp only [eval_mul, eval_X, hev i hi'] at h
      exact (mul_eq_zero.mp h).resolve_left hne
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.two_pow_pos _)) h

/-- info: 'Pi2.Piop.vanishing_digitPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.vanishing_digitPoly

end Pi2.Piop

end
