module

public import Pi2.Complete.Algebra.H
public import Pi2.Complete.Algebra.Verify

/-!
# `h`'s polynomial and `Q`'s slot `H`

`h`'s coefficients (`hCOf`, `coefficients` of `hValues`) are its novel-basis polynomial `hPoly`, which takes `h`'s
values on `V_m` (`hPoly_eval_omega`); its top coefficient is their sum over `V_m` (`sum_novE_top`), the public side's
`c(α)` for a balanced copy. `Q`'s slot `H = mul_x(h)` is `x h + c Z_V` (`novE_mulX`), `x h'` with `h' = h + c L_0`.
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Piop Pi2.Sound Base.Novel

/-! ## Sums over `V_m` -/

theorem natDegree_le_of_coeff {p : E[X]} {d : Nat} (h : ∀ k, d < k → p.coeff k = 0) : p.natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ h k (by exact_mod_cast hk)

/-- Two monic polynomials of one degree `d ≥ 1` differ by one of degree below `d`. -/
theorem natDegree_sub_monic {p q : E[X]} {d : Nat} (hp : p.Monic) (hq : q.Monic) (hpd : p.natDegree = d)
    (hqd : q.natDegree = d) (h1 : 1 ≤ d) : (p - q).natDegree ≤ d - 1 := by
  refine natDegree_le_of_coeff fun k hk ↦ ?_
  rw [coeff_sub]
  rcases Nat.lt_or_ge d k with h | h
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
  · obtain rfl : k = d := by omega
    have e1 : p.coeff p.natDegree = 1 := hp
    have e2 : q.coeff q.natDegree = 1 := hq
    rw [hpd] at e1; rw [hqd] at e2
    rw [e1, e2, sub_self]

/-- `L_0 = Z_V / x` is monic of degree `N − 1`. -/
theorem divX_monic {m : Nat} (hZ : Vanishing (2 ^ m) omega (QuotientSecurity.digitPoly m)) :
    (QuotientSecurity.digitPoly m /ₘ X : E[X]).Monic ∧
      (QuotientSecurity.digitPoly m /ₘ X : E[X]).natDegree = 2 ^ m - 1 := by
  have hX := hZ.X_mul_divX
  have hZm : (QuotientSecurity.digitPoly m : E[X]).Monic := (digitPoly_monic m).1
  refine ⟨?_, ?_⟩
  · exact Monic.of_mul_monic_left monic_X (by rw [hX]; exact hZm)
  · rw [natDegree_divByMonic _ monic_X, natDegree_X, hZ.natDegree_eq]

/-- **A monic polynomial of degree `N − 1` sums to `1` over `V_m`.** -/
theorem sum_monic {m : Nat} (hZ : Vanishing (2 ^ m) omega (QuotientSecurity.digitPoly m)) {q : E[X]} (hq : q.Monic)
    (hd : q.natDegree = 2 ^ m - 1) : ∑ i ∈ range (2 ^ m), q.eval (omega i) = 1 := by
  have h2 := hZ.two_le
  obtain ⟨hLm, hLd⟩ := divX_monic hZ
  have hsub := natDegree_sub_monic hq hLm hd hLd (by omega)
  have hlow := hZ.sum_low _ (by omega : (q - QuotientSecurity.digitPoly m /ₘ X).natDegree + 2 ≤ 2 ^ m)
  simp only [Polynomial.eval_sub, Finset.sum_sub_distrib, hZ.sum_divX] at hlow
  exact sub_eq_zero.mp hlow

/-- **The top coefficient of `2^m` coefficients is their polynomial's sum over `V_m`.** -/
theorem sum_novE_top {m : Nat} (hZ : Vanishing (2 ^ m) omega (QuotientSecurity.digitPoly m)) (a : Array E) :
    ∑ i ∈ range (2 ^ m), (novE m a).eval (omega i) = a.getD (2 ^ m - 1) 0 := by
  have h2 := hZ.two_le
  set b : E[X] := basisAt 0 m (2 ^ m - 1)
  have hbm : b.Monic := basisAt_monic m _
  have hbd : b.natDegree = 2 ^ m - 1 := natDegree_basisAt m _ (by omega)
  have hlow : (novE m a - C (a.getD (2 ^ m - 1) 0) * b).natDegree + 2 ≤ 2 ^ m := by
    have : (novE m a - C (a.getD (2 ^ m - 1) 0) * b).natDegree ≤ 2 ^ m - 2 := by
      refine natDegree_le_of_coeff fun k hk ↦ ?_
      rw [coeff_sub, coeff_C_mul]
      rcases Nat.lt_or_ge (2 ^ m - 1) k with h | h
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_novE m a) (by omega)),
          coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
      · obtain rfl : k = 2 ^ m - 1 := by omega
        have e := hbm
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hbd] at e
        rw [e, mul_one, novE, coeff_nov_top, sub_self]
    omega
  have hs := hZ.sum_low _ hlow
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, eval_C, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_monic hZ hbm hbd,
    mul_one] at hs
  exact sub_eq_zero.mp hs

/-! ## `mul_x` -/

/-- **`mul_x` as polynomials**: `x · h` with its coefficient `N` dropped, `x h + h_(N−1) Z_V`. -/
theorem novE_mulX {m : Nat} (a : Array E) (ha : a.size = 2 ^ m) :
    novE m (Membership.mulX a) = X * novE m a + C (a.getD (2 ^ m - 1) 0) * QuotientSecurity.digitPoly m := by
  have h2 : (2 : E[X]) = 0 := CharTwo.two_eq_zero
  have h := mul_nov m 0 (fun j ↦ a.getD j 0)
  rw [show (QuotientSecurity.digitPoly 0 : E[X]) = X from rfl, zero_add] at h
  have hc : nov 0 m (mulCoeff fun j ↦ a.getD j 0) = novE m (Membership.mulX a) :=
    nov_congr 0 m fun j hj ↦ (mulX_getD a (by omega)).symm
  rw [hc] at h
  unfold novE at h ⊢
  linear_combination -h - (C (a.getD (2 ^ m - 1) 0) * QuotientSecurity.digitPoly m) * h2

/-! ## `h`'s polynomial -/

/-- **`h`'s polynomial**: the novel-basis polynomial of its coefficients. -/
noncomputable def hPoly (c : Circuit) (w : Array K) (α γ : E) : E[X] := novE c.logN (hCOf c w α γ)

theorem hValues_size (c : Circuit) (w : Array K) (α : E) (gammas : Nat → E) :
    (hValues c w α gammas).size = 2 ^ c.logN := by
  unfold hValues; simp

theorem hCOf_eq (c : Circuit) (w : Array K) (α γ : E) :
    hCOf c w α γ = Spec.Membership.coefficients c.logN 0 (hValues c w α (gammasAt c γ)) :=
  limbwise_coefficients _ _ _ (hValues_size _ _ _ _)

/-- `h` has `2^logN` coefficients. -/
theorem hCOf_size (c : Circuit) (w : Array K) (α γ : E) : (hCOf c w α γ).size = 2 ^ c.logN := by
  rw [hCOf_eq, Base.Ntt.coefficients_size, hValues_size]

/-- **`h`'s polynomial takes `h`'s values on `V_m`.** -/
theorem hPoly_eval_omega {c : Circuit} (S : Shape c) (w : Array K) (α γ : E) {i : Nat} (hi : i < 2 ^ c.logN) :
    (hPoly c w α γ).eval (omega i) = (hValues c w α (gammasAt c γ)).getD i 0 := by
  unfold hPoly
  rw [hCOf_eq, omega_eq_ofK, ← zero_add (Spec.Membership.point i)]
  exact novE_coefficients S.logN_le_ext 0 _ (hValues_size _ _ _ _) hi

end Pi2.Complete.Alg

end
