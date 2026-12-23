-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecPiop.Vanishing
import RecPiop.SumDeg

/-!
# `L_0 = Z_V / X`

On a Cantor basis, `Z_V = s^m` has coefficient `1` at `x` (`s^k` has derivative `1` in characteristic 2), so
`L_0 := Z_V / X` (`Circuit.lZero`) satisfies `L_0(0) = 1`, vanishes at every `ω_i`, `i ≠ 0`, has degree `N − 1`, and
sums to `1` over `V_m`.
-/

set_option linter.unusedSectionVars false

namespace RecPiop

open Finset Polynomial

variable {F : Type} [Field F] [CharP F 2] [DecidableEq F]

/-- **The derivative of the digit polynomial is `1`.** -/
theorem derivative_digitPoly : ∀ k : ℕ, derivative (QuotientSecurity.digitPoly k : F[X]) = 1
  | 0 => by simp [QuotientSecurity.digitPoly]
  | k + 1 => by
    show derivative ((X ^ 2 + X : F[X]).comp (QuotientSecurity.digitPoly k)) = 1
    rw [derivative_comp, derivative_digitPoly k]
    have : derivative (X ^ 2 + X : F[X]) = 1 := by
      simp only [derivative_add, derivative_X_pow, derivative_X]
      have h4 : (2 : F) = 0 := CharTwo.two_eq_zero
      simp [h4]
    simp [this]

/-- **`s^k` has coefficient `1` at `x`.** -/
theorem coeff_one_digitPoly (k : ℕ) : (QuotientSecurity.digitPoly k : F[X]).coeff 1 = 1 := by
  have h := congrArg (fun p => p.coeff 0) (derivative_digitPoly (F := F) k)
  simpa [coeff_derivative] using h

namespace Circuit

variable (G : Circuit F) (ω : ℕ → F)

/-- **`Z_V`'s coefficient of `x` is `1`** on a Cantor basis. -/
theorem zV_coeff_one_of_cantor {n : ℕ} (B : QuotientSecurity.CantorBasis F n) (hn : G.logN ≤ n) :
    (G.zV (Heap.omega B)).coeff 1 = 1 := by
  rw [zV_eq_digitPoly G B hn, coeff_one_digitPoly]

/-- **`L_0 = Z_V / X`.** -/
noncomputable def lZero : F[X] := G.zV ω /ₘ X

variable {G ω} {n : ℕ}

theorem zV_eval_zero (hP : Points ω n) : (G.zV ω).eval 0 = 0 := by
  have := zV_eval (G := G) (ω := ω) (i := 0) (Nat.two_pow_pos _)
  rwa [hP.zero] at this

theorem lZero_mul (hP : Points ω n) : X * G.lZero ω = G.zV ω := by
  have h := (Polynomial.mul_divByMonic_eq_iff_isRoot (p := G.zV ω) (a := (0 : F))).mpr
    (zV_eval_zero hP)
  simpa [lZero] using h

theorem lZero_eval_mul (hP : Points ω n) (t : F) :
    t * (G.lZero ω).eval t = (G.zV ω).eval t := by
  rw [← lZero_mul hP, eval_mul, eval_X]

theorem lZero_ne_zero (hP : Points ω n) : G.lZero ω ≠ 0 := by
  intro h
  have := lZero_mul hP (G := G)
  rw [h, mul_zero] at this
  exact (G.zV_monic ω).ne_zero this.symm

theorem natDegree_lZero (hP : Points ω n) : (G.lZero ω).natDegree + 1 = G.N := by
  have h := congrArg natDegree (lZero_mul hP (G := G))
  rw [natDegree_X_mul (lZero_ne_zero hP), natDegree_zV] at h
  exact h

theorem natDegree_lZero_lt (hP : Points ω n) : (G.lZero ω).natDegree + 1 ≤ G.N :=
  (natDegree_lZero hP).le

/-- `L_0(0) = 1`, given `Z_V`'s coefficient of `x` is `1`. -/
theorem lZero_eval_zero (hP : Points ω n) (hZ : (G.zV ω).coeff 1 = 1) : (G.lZero ω).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero]
  have := congrArg (fun p => p.coeff 1) (lZero_mul hP (G := G))
  simp only [coeff_X_mul] at this
  rw [this, hZ]

theorem lZero_eval_omega (hP : Points ω n) (hn : G.logN ≤ n) {i : ℕ} (hi : i < G.N) (h0 : i ≠ 0) :
    (G.lZero ω).eval (ω i) = 0 := by
  have hN : G.N ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hne : ω i ≠ 0 := by
    intro h
    rw [← hP.zero] at h
    exact h0 (hP.inj i (by omega) 0 (Nat.two_pow_pos _) h)
  have h := lZero_eval_mul hP (G := G) (ω i)
  rw [zV_eval hi] at h
  exact (mul_eq_zero.mp h).resolve_left hne

theorem sum_lZero (hP : Points ω n) (hn : G.logN ≤ n) (hZ : (G.zV ω).coeff 1 = 1) :
    ∑ i ∈ range G.N, (G.lZero ω).eval (ω i) = 1 := by
  rw [Finset.sum_eq_single 0]
  · rw [hP.zero]; exact lZero_eval_zero hP hZ
  · intro i hi h0
    exact lZero_eval_omega hP hn (Finset.mem_range.mp hi) h0
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.two_pow_pos _)) h

end Circuit

end RecPiop
