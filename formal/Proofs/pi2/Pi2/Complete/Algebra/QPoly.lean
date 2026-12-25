module

public import Pi2.Complete.Algebra.Q
public import Pi2.Complete.Algebra.HPoly
import Pi2.Complete.Algebra.H
import Pi2.Complete.Algebra.Limbs
import Pi2.Sound.CircuitSetup
import Base.Facts
import LeanPcs.Field

/-!
# `q`'s polynomial

The prover's values on `D` (`values` of the novel coefficients, zero-padded) are the polynomials there (`onD_getD`):
`w`'s is `W`'s polynomial, `σ`'s the setup's (`novK_sigma`), `κ`'s zero, `h`'s `hPoly`. Off the degenerate `α`, the
numerator `num` vanishes on `V_m` (`honestNum_eval_omega`), so `Z_V` divides it; `q = num / Z_V` has degree below `2N`,
and `q`'s coefficients are its novel-basis polynomial on `D`'s `2N` points (`novE_qCOf`).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial Spec.Field Spec Spec.Pi2 Pi2.Piop Pi2.Sound Base.Novel LeanPcs.Field LeanPcs.Common

/-- **The setup's polynomial**, `σ`'s: the multilinear extension of the setup's words read at `t`'s digits. -/
noncomputable def sigmaPoly (c : Circuit) : E[X] := mlePoly c.logN (tableOf (setupWords c).toList)

/-- `σ`'s polynomial takes the value `ω_(σ(i))` at `ω_i`. -/
theorem sigmaPoly_eval_omega {c : Circuit} (h16 : minLogStack ≤ c.logN) (h36 : c.logN ≤ extBasis) {i : Nat}
    (hi : i < 2 ^ c.logN) : (sigmaPoly c).eval (omega i) = omega (c.sigma.getD i 0) :=
  sigmaPolyOf_eval_omega ⟨c, default, [], []⟩ h16 h36 hi

/-- `σ`'s polynomial has degree below `2^logN`. -/
theorem natDegree_sigmaPoly_lt (c : Circuit) : (sigmaPoly c).natDegree < 2 ^ c.logN := natDegree_mlePoly_lt _ _

/-- **`σ`'s novel coefficients** are the setup's polynomial. -/
theorem novK_sigma {c : Circuit} (h16 : minLogStack ≤ c.logN) (h36 : c.logN ≤ extBasis) :
    novK c.logN (Spec.Membership.coefficients c.logN 0
      (Array.ofFn (n := 2 ^ c.logN) fun i ↦ point (c.sigma.getD i.val 0))) = sigmaPoly c := by
  refine poly_ext_omega h36 (natDegree_novK _ _) (natDegree_sigmaPoly_lt c) fun i hi ↦ ?_
  rw [sigmaPoly_eval_omega h16 h36 hi, omega_eq_ofK, ← zero_add (Spec.Membership.point i),
    novK_coefficients h36 0 _ (by simp) hi]
  simp [Array.getD_eq_getD_getElem?, hi, omega]
  rfl

/-- **`κ`'s novel coefficients are zero** when it has no entry. -/
theorem novK_kappa_zero {c : Circuit} (hk : c.kappa = []) (h36 : c.logN ≤ extBasis) :
    novK c.logN (Spec.Membership.coefficients c.logN 0 (kappaValues c)) = 0 := by
  refine poly_ext_omega h36 (natDegree_novK _ _) (by simp) fun i hi ↦ ?_
  rw [omega_eq_ofK, ← zero_add (Spec.Membership.point i),
    novK_coefficients h36 0 _ (by simp [kappaValues, hk]) hi, kappaValues_getD hk]
  simp

theorem padTo_size {M : Type} [Zero M] (a : Array M) (n : Nat) : (Membership.padTo a n).size = n := by
  simp [Membership.padTo]

theorem padTo_getD_lt {M : Type} [Zero M] (a : Array M) {n j : Nat} (hj : j < n) :
    (Membership.padTo a n).getD j 0 = a.getD j 0 := by
  simp [Membership.padTo, Array.getD_eq_getD_getElem?, hj]

theorem padTo_getD_ge {M : Type} [Zero M] (a : Array M) {n j : Nat} (ha : a.size ≤ j) :
    (Membership.padTo a n).getD j 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hj : j < n
  · simp [Membership.padTo, hj, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none ha]
  · simp [Membership.padTo, hj]

/-- **A table's values on `D`** (`onD`, the coefficients zero-padded to `2N`) are its polynomial there. -/
theorem onD_getD {m : Nat} (hm : m + 2 ≤ extBasis) (novel : Array K) (hn : novel.size = 2 ^ m) {j : Nat}
    (hj : j < 2 ^ (m + 1)) :
    kE ((Spec.Membership.values (m + 1) (extensionOffset m) (Membership.padTo novel (2 * 2 ^ m))).getD j 0) =
      (novK m novel).eval (kE (dPoint m j)) := by
  have h2 : 2 * 2 ^ m = 2 ^ (m + 1) := by ring
  rw [h2, show kE _ = ofK _ from rfl, values_novK (by omega) _ _ (padTo_size _ _) hj]
  unfold novK dPoint
  have hz : ofK (0 : K) = 0 := by simp
  rw [← membership_point_eq, nov_extend m _ (fun j hj ↦ by rw [padTo_getD_ge _ (by omega), hz]) 1,
    nov_congr 0 m (g := fun k ↦ ofK (novel.getD k 0)) (fun k hk ↦ by rw [padTo_getD_lt _ (by omega)])]
  rfl

theorem padTo_map_limb (a : Array E) (n l : Nat) :
    Membership.padTo (a.map (Membership.limbOf · l)) n = (Membership.padTo a n).map (Membership.limbOf · l) := by
  refine Array.ext (by simp [Membership.padTo]) fun i h1 h2 ↦ ?_
  simp only [Membership.padTo, Array.getElem_ofFn, Array.getElem_map]
  rw [← map_limbOf_getD]

/-- **`h`'s values on `D`, limb by limb**, are `values` of its coefficients zero-padded. -/
theorem limbwise_onD (m : Nat) (a : Array E) :
    limbwise (fun novel ↦ Spec.Membership.values (m + 1) (extensionOffset m) (Membership.padTo novel (2 * 2 ^ m))) a =
      Spec.Membership.values (m + 1) (extensionOffset m) (Membership.padTo a (2 * 2 ^ m)) := by
  have hsz : (Membership.padTo a (2 * 2 ^ m)).size = 2 ^ (m + 1) := by rw [padTo_size]; ring
  have hs : ∀ l, (Spec.Membership.values (m + 1) (extensionOffset m)
      (Membership.padTo (a.map (Membership.limbOf · l)) (2 * 2 ^ m))).size = 2 ^ (m + 1) := fun l ↦ by
    rw [Base.Ntt.values_size, padTo_size]; ring
  refine Base.array_ext_getD (by rw [limbwise_size, hs, Base.Ntt.values_size, hsz])
    fun p hp ↦ ?_
  rw [limbwise_size, hs] at hp
  rw [limbwise_getD _ _ (by rw [hs]; exact hp)]
  simp only [padTo_map_limb]
  rw [values_limb _ _ _ hsz hp, values_limb _ _ _ hsz hp, values_limb _ _ _ hsz hp]
  rfl

/-- **`h`'s values on `D`** are `hPoly` there. -/
theorem onD_hC_getD {c : Circuit} (hm : c.logN + 2 ≤ extBasis) (w : Array K) (α γ : E) {j : Nat}
    (hj : j < 2 ^ (c.logN + 1)) :
    (limbwise (fun novel ↦ Spec.Membership.values (c.logN + 1) (extensionOffset c.logN)
      (Membership.padTo novel (2 * 2 ^ c.logN))) (hCOf c w α γ)).getD j 0 =
      (hPoly c w α γ).eval (kE (dPoint c.logN j)) := by
  have h2 : 2 * 2 ^ c.logN = 2 ^ (c.logN + 1) := by ring
  rw [limbwise_onD, h2, values_novE (by omega) _ _ (padTo_size _ _) hj]
  unfold novE hPoly novE dPoint
  rw [← membership_point_eq, nov_extend c.logN _ (fun j hj ↦ padTo_getD_ge _ (by rw [hCOf_size]; omega)) 1,
    nov_congr 0 c.logN (g := fun k ↦ (hCOf c w α γ).getD k 0) (fun k hk ↦ by rw [padTo_getD_lt _ (by omega)])]
  rfl

/-! ## The numerator -/

/-- The numerator of the honest prover's `q`. -/
noncomputable def honestNum (c : Circuit) (w : Array K) (α γ : E) : E[X] :=
  numPoly c (wPoly c.logN w) (sigmaPoly c) (hPoly c w α γ) α (gammasAt c γ)

/-- **The numerator vanishes on `V_m`** off the poles. -/
theorem honestNum_eval_omega {c : Circuit} (S : Shape c) (h16 : minLogStack ≤ c.logN) (w : Array K)
    (hw : w.size = 2 ^ c.logN) {α : E} (γ : E) {i : Nat} (hi : i < 2 ^ c.logN) (h1 : α + omega i ≠ 0)
    (h2 : α + omega (c.sigma.getD i 0) ≠ 0) : (honestNum c w α γ).eval (omega i) = 0 := by
  have hc : (2 : E) = 0 := CharTwo.two_eq_zero
  unfold honestNum numPoly dPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, eval_C, eval_X]
  rw [hPoly_eval_omega S w α γ hi, hValues_getD S w hw α _ hi, sigmaPoly_eval_omega h16 S.logN_le_ext hi,
    wPoly_eval_omega S.logN_le_ext w hi, padTo_eq_self w hw]
  field_simp
  linear_combination (kE (w.getD i 0) * (α + omega (c.sigma.getD i 0)) +
    (pushPoly c (wPoly c.logN w) (gammasAt c γ)).eval (omega i) * (α + omega i)) * hc

/-- **`Z_V` divides the numerator**, off the poles. -/
theorem honestNum_eq {c : Circuit} (S : Shape c) (h16 : minLogStack ≤ c.logN) (w : Array K)
    (hw : w.size = 2 ^ c.logN) {α : E} (γ : E) (h1 : ∀ i < 2 ^ c.logN, α + omega i ≠ 0)
    (h2 : ∀ i < 2 ^ c.logN, α + omega (c.sigma.getD i 0) ≠ 0) :
    honestNum c w α γ = QuotientSecurity.digitPoly c.logN *
      (honestNum c w α γ /ₘ QuotientSecurity.digitPoly c.logN) := by
  have hZ := vanishing_omega S
  have hZm : (QuotientSecurity.digitPoly c.logN : E[X]).Monic := (digitPoly_monic c.logN).1
  have hr : honestNum c w α γ %ₘ QuotientSecurity.digitPoly c.logN = 0 := by
    refine poly_ext_omega S.logN_le_ext ?_ (by simp) fun i hi ↦ ?_
    · have h1' : (QuotientSecurity.digitPoly c.logN : E[X]) ≠ 1 := fun h ↦ by
        have := hZ.natDegree_eq; rw [h, natDegree_one] at this; have := hZ.two_le; omega
      have := natDegree_modByMonic_lt (honestNum c w α γ) hZm h1'
      rwa [hZ.natDegree_eq] at this
    · rw [modByMonic_eq_sub_mul_div, Polynomial.eval_sub, Polynomial.eval_mul, hZ.eval_omega i hi, zero_mul,
        sub_zero, honestNum_eval_omega S h16 w hw γ hi (h1 i hi) (h2 i hi), eval_zero]
  have := modByMonic_add_div (honestNum c w α γ) (QuotientSecurity.digitPoly c.logN)
  rw [hr, zero_add] at this
  exact this.symm

/-- **The numerator's degree** is at most `3N − 2`. -/
theorem natDegree_honestNum_le {c : Circuit} (S : Shape c) (w : Array K) (α γ : E) :
    (honestNum c w α γ).natDegree ≤ 3 * 2 ^ c.logN - 2 := by
  have hN : 2 ≤ 2 ^ c.logN := (vanishing_omega S).two_le
  set N := 2 ^ c.logN with hNdef
  have hw := natDegree_mlePoly_lt c.logN (tableOf (subsetSums c.logN
    (Spec.Membership.coefficients c.logN 0 (Membership.padTo w N))).toList)
  have hσ := natDegree_sigmaPoly_lt c
  have hh := natDegree_novE c.logN (hCOf c w α γ)
  have hp := natDegree_pushPoly_le c S.shaped (wP := wPoly c.logN w) hw (gammasAt c γ)
  have hd := natDegree_dPoly_le hσ α (by omega)
  have hs : (C α + sigmaPoly c).natDegree ≤ N - 1 := natDegree_C_add_le α (by omega)
  have hx : (C α + X : E[X]).natDegree ≤ 1 := natDegree_C_add_le α natDegree_X_le
  unfold honestNum numPoly
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
  · exact (natDegree_mul_le_of_le hd (Nat.le_sub_one_of_lt hh)).trans (by omega)
  · exact (natDegree_mul_le_of_le (Nat.le_sub_one_of_lt hw) hs).trans (by omega)
  · exact (natDegree_mul_le_of_le le_rfl hx).trans (by omega)

/-- **The honest `q`**: the numerator over `Z_V`. -/
noncomputable def honestQ (c : Circuit) (w : Array K) (α γ : E) : E[X] :=
  honestNum c w α γ /ₘ QuotientSecurity.digitPoly c.logN

theorem natDegree_honestQ_lt {c : Circuit} (S : Shape c) (w : Array K) (α γ : E) :
    (honestQ c w α γ).natDegree < 2 * 2 ^ c.logN := by
  have hN : 2 ≤ 2 ^ c.logN := (vanishing_omega S).two_le
  unfold honestQ
  rw [natDegree_divByMonic _ (digitPoly_monic c.logN).1, (vanishing_omega S).natDegree_eq]
  have := natDegree_honestNum_le S w α γ
  omega

theorem qValues_size (spec : VerifierSpec) (wD sD kD : Array K) (hD : Array E) (α : E) (gammas : Nat → E) :
    (qValues spec wD sD kD hD α gammas).size = 2 ^ (spec.logN + 1) := by
  unfold qValues; simp

theorem kE_dPoint (m j : Nat) : kE (dPoint m j) = ofK (extensionOffset m + Spec.Membership.point j) := by
  unfold dPoint; rw [membership_point_eq]; rfl

/-- **`q`'s coefficients are the honest `q`'s novel-basis polynomial** on `D`'s `2N` points, off the poles. -/
theorem novE_qCOf {c : Circuit} (S : Shape c) (hrm : c.logRow ≤ c.logN)
    (h16 : minLogStack ≤ c.logN) (hm : c.logN + 2 ≤ extBasis) (w : Array K) (hw : w.size = 2 ^ c.logN) {α : E}
    (γ : E) (h1 : ∀ i < 2 ^ c.logN, α + omega i ≠ 0) (h2 : ∀ i < 2 ^ c.logN, α + omega (c.sigma.getD i 0) ≠ 0) :
    novE (c.logN + 1) (qCOf c w α γ) = honestQ c w α γ := by
  have h36 := S.logN_le_ext
  refine poly_ext_coset (by omega) (extensionOffset c.logN) (natDegree_novE _ _)
    (by rw [pow_succ]; have := natDegree_honestQ_lt S w α γ; omega) fun j hj ↦ ?_
  unfold qCOf
  simp only []
  have hqs : ∀ wD sD kD hD, (qValues (VerifierSpec.of c) wD sD kD hD α (gammasAt c γ)).size = 2 ^ (c.logN + 1) :=
    fun _ _ _ _ ↦ qValues_size _ _ _ _ _ _ _
  rw [limbwise_coefficients (c.logN + 1) _ _ (hqs _ _ _ _), novE_coefficients (by omega) _ _ (hqs _ _ _ _) hj,
    ← kE_dPoint]
  have hn : (Membership.padTo w (2 ^ c.logN)).size = 2 ^ c.logN := padTo_size _ _
  rw [qValues_getD S hrm hm (wPoly c.logN w) (sigmaPoly c) (hPoly c w α γ) _ _ _ _ α _ hj
    (fun j hj ↦ by rw [onD_getD hm _ (by rw [Base.Ntt.coefficients_size, hn]) hj, ← wPoly_eq h36])
    (by rw [onD_getD hm _ (by simp [Base.Ntt.coefficients_size]) hj, novK_sigma h16 h36])
    (by
      have := onD_getD hm (Spec.Membership.coefficients c.logN 0 (kappaValues c))
        (by simp [Base.Ntt.coefficients_size, kappaValues, S.noKappa]) hj
      rw [novK_kappa_zero S.noKappa h36, eval_zero] at this
      exact ofKHom.injective (this.trans (map_zero ofKHom).symm))
    (onD_hC_getD hm w α γ hj)]
  have hZ := digitPoly_dPoint_ne hm hj
  have heq := honestNum_eq S h16 w hw γ h1 h2
  unfold honestQ
  rw [show numPoly c (wPoly c.logN w) (sigmaPoly c) (hPoly c w α γ) α (gammasAt c γ) = honestNum c w α γ from rfl]
  conv_lhs => rw [heq]
  rw [Polynomial.eval_mul, mul_div_cancel_left₀ _ hZ]

end Pi2.Complete.Alg

end
