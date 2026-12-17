-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): the quotient's coset `β₂₄ + span(β₀ … β₂₃)` and the deployed instance's
-- polynomials read from the Statement's arrays, adapted from `E2ECompleteness/PcsHCoset.lean` and `PcsHArrays.lean`.
import Completeness5.Iface
import E2ECompleteness.PcsHCoset
import Kc5.Identity

/-!
# The quotient's coset and the deployed polynomials

* `hc5_cellVars`: the deployed half circuit has `m = 24` cell variables;
* `vT'_P5`: `Z' = w₂₃` on the deployed instance (`T' = span(β₀ … β₂₂)`), `gamma_P5`: `γ = B(2^23)`;
* `mapE_novK`: a novel-basis polynomial over `K` read over `E` is the novel-basis polynomial of the entries in `E`;
* `coset_ext24`: polynomials over `E` of degree below `2^24` that agree on the coset `β₂₄ + B(i)` are equal;
  `w23_coset_ne`: `w₂₃` does not vanish there, `w24_coset`: `w₂₄` is `1` there;
* `values_pad_eval`, `values_pad_evalE`: the prover's coset values (`values 24 β₂₄`, the coefficients padded to
  `2^24`) are the novel-basis polynomials at the coset's points; `point_xor_one`: `B(i ⊕ 1) = B(i) + 1`.
-/

open Finset Polynomial
open LeanVM.Parameters LeanVM.Protocol
open PcsQuotient PcsQuotient.Domain QuotientSecurity
open E2ECompleteness.Pcs

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership

namespace PcsQuotient5.C5.HonestQ

theorem hc5_logRows : hc5.logRows = 22 := Kc5Circuit.logRows_eq

theorem hc5_cellVars : hc5.cellVars = 24 := by
  unfold HalfCircuit.cellVars; rw [hc5_logRows]

theorem ofK_eq (a : K) : ofK a = algebraMap K E a := rfl

theorem map_digitPoly (k : ℕ) : (digitPoly k : K[X]).map (algebraMap K E) = digitPoly k := by
  induction k with
  | zero => simp [digitPoly]
  | succ k ih => rw [digitPoly, digitPoly, Polynomial.map_comp, ih]; simp

/-- A novel-basis polynomial over `K`, read over `E`. -/
theorem mapE_nov (k : ℕ) (f : ℕ → K) :
    (Novel.nov 0 k f).map (algebraMap K E) = Novel.nov 0 k (fun j => algebraMap K E (f j)) := by
  unfold Novel.nov Novel.basisAt
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · exact map_digitPoly _
  · exact Polynomial.map_one _

theorem mapE_novK (a : Array K) : Kc5.mapE (novK a) = Novel.nov 0 23 (fun j => ofK (a.getD j 0)) :=
  mapE_nov 23 _

/-! ## The deployed instance's `T'`, `Z'`, `γ` -/

theorem card_halfT : Kc5Circuit.halfT.card = 2 ^ 23 := by
  unfold Kc5Circuit.halfT
  rw [card_image_of_injOn fun i hi j hj h =>
      Kc5Circuit.point_injOn (by simp at hi; omega) (by simp at hj; omega) h, card_range]

theorem T'_P5 : P5.T' = Kc5Circuit.halfT := by
  show Kc5.cantorR' Kc5Circuit.cB 22 ∪ (Kc5.cantorR' Kc5Circuit.cB 22).image (· + 1) = _
  rw [Kc5.T'_eq]
  symm
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    rw [Kc5Circuit.point_eq_cB (M := 23) (by norm_num) (Finset.mem_range.mp hj)]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · rw [card_halfT, card_image_of_injective _ (Kc5Circuit.cB.point_injective (m := 23) (by norm_num))]
    simp

theorem point_root {j : ℕ} (hj : j < 2 ^ 23) : S^[23] (point j) = 0 := by
  rw [Bridge.Ntt.iterate_point (H.cantorUpTo (m := 23) (by norm_num)) (by unfold basisSize; norm_num) hj le_rfl,
    Nat.div_eq_of_lt hj, H.point_zero]

/-- **`Z' = w₂₃`** on the deployed instance. -/
theorem vT'_P5 : Kc5.vT' P5 = digitPoly 23 := by
  unfold Kc5.vT'
  rw [T'_P5]
  have h := eq_prod_of_monic_of_roots (p := (digitPoly 23 : K[X])) (ι := Kc5Circuit.halfT)
    (Novel.digit_monic 23) (by rw [Novel.digit_natDegree, Fintype.card_coe, card_halfT])
    (f := Subtype.val) Subtype.val_injective fun y => by
      obtain ⟨j, hj, e⟩ := Finset.mem_image.mp y.2
      rw [← e, digitPoly_eval, ← Bridge.Ntt.S_eq_sq, point_root (by simpa using hj)]
  rw [h]
  exact (Finset.prod_coe_sort Kc5Circuit.halfT fun y => X - C y).symm

theorem mapE_vT'_P5 : Kc5.mapE (Kc5.vT' P5) = (digitPoly 23 : E[X]) := by
  rw [vT'_P5]; exact map_digitPoly 23

theorem vT'_eval (x : K) : (Kc5.vT' P5).eval x = S^[23] x := by
  rw [vT'_P5, digitPoly_eval, Bridge.Ntt.S_eq_sq]

/-- **`γ = B(2^23)`** on the deployed instance. -/
theorem gamma_P5 : point (2 ^ 23) = P5.γ := by
  have h := Kc5Circuit.point_add_top (m := 0) (by norm_num)
  rw [zero_add, H.point_zero, zero_add] at h
  exact h

theorem natDegree_vT'_P5 : (Kc5.mapE (Kc5.vT' P5) : E[X]).natDegree = 2 ^ 23 := by
  rw [mapE_vT'_P5, Novel.digit_natDegree]

theorem monic_vT'_P5 : (Kc5.mapE (Kc5.vT' P5) : E[X]).Monic := by
  rw [mapE_vT'_P5]; exact Novel.digit_monic 23

/-! ## The coset `β₂₄ + span(β₀ … β₂₃)` -/

/-- **Polynomials of degree below `2^24` agreeing on the coset are equal.** -/
theorem coset_ext24 {p q : E[X]} (hp : p.natDegree < 2 ^ 24) (hq : q.natDegree < 2 ^ 24)
    (h : ∀ i < 2 ^ 24, p.eval (ofK (cosetOffset 24 + point i)) = q.eval (ofK (cosetOffset 24 + point i))) :
    p = q := by
  rw [← sub_eq_zero]
  have hinj : Function.Injective (fun i : Fin (2 ^ 24) => (ofK (cosetOffset 24 + point (i : ℕ)) : E)) :=
    fun a b hab => by
      have h1 : cosetOffset 24 + point a = cosetOffset 24 + point b := Kc5Deployed.ofK_injective hab
      exact Fin.ext (Kc5Circuit.point_injOn a.2 b.2 (add_left_cancel h1))
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p - q) hinj (fun i => ?_) ?_
  · rw [Polynomial.eval_sub, h i i.2, sub_self]
  · rw [Fintype.card_fin]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hp hq)

theorem iterate_coset (k : ℕ) (hk : k ≤ 24) {i : ℕ} (hi : i < 2 ^ 24) :
    S^[k] (cosetOffset 24 + point i) = betaAt (24 - k) + point (i / 2 ^ k) := by
  have hB := H.cantorUpTo (m := 28) le_rfl
  rw [Bridge.Ntt.S_eq_sq, sq_iterate_add, ← Bridge.Ntt.S_eq_sq, cosetOffset,
    Bridge.Ntt.iterate_betaAt hB (by norm_num), ite_eq_left hk,
    Bridge.Ntt.iterate_point (H.cantorUpTo (m := 24) (by norm_num)) (by unfold basisSize; norm_num) hi hk]

/-- **`w₂₃` does not vanish on the coset.** -/
theorem w23_coset_ne {i : ℕ} (hi : i < 2 ^ 24) : S^[23] (cosetOffset 24 + point i) ≠ 0 := by
  rw [iterate_coset 23 (by norm_num) hi]
  have hq : i / 2 ^ 23 < 2 ^ 1 := by omega
  have e := Kc5Circuit.point_add_two_pow (k := 1) (by unfold basisSize; norm_num) hq
  intro h0
  have h1 : point (i / 2 ^ 23 + 2 ^ 1) = point 0 := by
    rw [e, H.point_zero, add_comm]
    exact h0
  have := Kc5Circuit.point_injOn (by omega) (by norm_num) h1
  omega

/-- **`w₂₄` is `1` on the coset.** -/
theorem w24_coset {i : ℕ} (hi : i < 2 ^ 24) : S^[24] (cosetOffset 24 + point i) = 1 := by
  rw [iterate_coset 24 le_rfl hi, Nat.div_eq_of_lt hi, H.point_zero, add_zero]
  exact (H.cantorUpTo (m := 28) le_rfl).1

theorem not_mem_T'_coset {i : ℕ} (hi : i < 2 ^ 24) : cosetOffset 24 + point i ∉ P5.T' := fun h => by
  have e := Kc5.vT'_eval_eq_zero P5 h
  rw [vT'_eval] at e
  exact w23_coset_ne hi e

theorem digit23_coset_ne {i : ℕ} (hi : i < 2 ^ 24) :
    (digitPoly 23 : E[X]).eval (ofK (cosetOffset 24 + point i)) ≠ 0 := by
  rw [digitPoly_eval, ← H.ofK_S_iterate]
  intro h0
  exact w23_coset_ne hi (Kc5Deployed.ofK_injective (h0.trans Compose.Reduce.ofK_zero.symm))

theorem digit24_coset {i : ℕ} (hi : i < 2 ^ 24) :
    (digitPoly 24 : E[X]).eval (ofK (cosetOffset 24 + point i)) = 1 := by
  rw [digitPoly_eval, ← H.ofK_S_iterate, w24_coset hi, Compose.Reduce.ofK_one]

theorem point_xor_one (i : ℕ) : point (i ^^^ 1) = point i + 1 := by
  rw [H.point_xor_low, H.point_one]

theorem xor_one_lt {i : ℕ} (hi : i < 2 ^ 24) : i ^^^ 1 < 2 ^ 24 :=
  Nat.xor_lt_two_pow hi (by norm_num)

/-! ## The coset values -/

theorem getD_ge' {A : Type} (a : Array A) (d : A) {j : ℕ} (h : a.size ≤ j) : a.getD j d = d := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]
  rfl

theorem padTo_getD_K (a : Array K) {j : ℕ} (hj : j < 2 ^ 24) : (padTo a (2 ^ 24)).getD j 0 = a.getD j 0 := by
  unfold padTo
  rw [H.getD_ofFn _ hj]
  rfl

theorem padTo_getD_E (a : Array E) {j : ℕ} (hj : j < 2 ^ 24) : (padTo a (2 ^ 24)).getD j 0 = a.getD j 0 := by
  unfold padTo
  rw [H.getD_ofFn _ hj]
  rfl

/-- **The coset values of `2^23` coefficients over `K`**: `novK a` at the coset's point. -/
theorem values_pad_eval (a : Array K) (ha : a.size = 2 ^ 23) {n : ℕ} (hn : n = 2 ^ 24) {i : ℕ} (hi : i < 2 ^ 24) :
    (values 24 (cosetOffset 24) (padTo a n)).getD i 0 = (novK a).eval (cosetOffset 24 + point i) := by
  subst hn
  apply Kc5Deployed.ofK_injective
  show ofK _ = ofK _
  have e : (Novel.nov 0 24 fun j => ofK ((padTo a (2 ^ 24)).getD j 0)) = Kc5.mapE (novK a) := by
    rw [novK, Kc5.mapE, mapE_nov,
      Novel.nov_congr 0 24 (g := fun j => ofK (a.getD j 0)) fun j hj => by rw [padTo_getD_K a hj]]
    exact H.nov_extend 23 _ (fun j hj => by rw [getD_ge' _ _ (by omega), Compose.Reduce.ofK_zero]) 1
  rw [H.values_getD_nov_K (m := 24) (by norm_num) (cosetOffset 24) (padTo a (2 ^ 24)) (by simp [padTo]) hi, e]
  exact Kc5.mapE_eval (K := K) (E := E) (novK a) _

/-- **The coset values of `2^23` coefficients over `E`**: `novE a` at the coset's point. -/
theorem values_pad_evalE (a : Array E) (ha : a.size = 2 ^ 23) {n : ℕ} (hn : n = 2 ^ 24) {i : ℕ}
    (hi : i < 2 ^ 24) :
    (values 24 (cosetOffset 24) (padTo a n)).getD i 0 = (novE a).eval (ofK (cosetOffset 24 + point i)) := by
  subst hn
  have e : (Novel.nov 0 24 fun j => (padTo a (2 ^ 24)).getD j 0) = novE a := by
    rw [novE, Novel.nov_congr 0 24 (g := fun j => a.getD j 0) fun j hj => by rw [padTo_getD_E a hj]]
    exact H.nov_extend 23 _ (fun j hj => getD_ge' _ _ (by omega)) 1
  refine (H.values_getD_nov (m := 24) (by norm_num) (cosetOffset 24) (padTo a (2 ^ 24)) (by simp [padTo]) hi).trans ?_
  rw [e]

/-! ## The arrays' sizes -/

theorem sigmaCoeffs_size : hc5.sigmaCoeffs.1.size = 2 ^ 23 ∧ hc5.sigmaCoeffs.2.size = 2 ^ 23 := by
  simp only [HalfCircuit.sigmaCoeffs, HalfCircuit.sigmaVals, Bridge.Ntt.coefficients_size, Array.size_ofFn,
    hc5_cellVars]
  norm_num

theorem honestUV_size (w : Secret) (coins : V5zCore.Coins5) :
    (honestUV w coins).1.size = 2 ^ 23 ∧ (honestUV w coins).2.size = 2 ^ 23 := by
  simp only [honestUV, columnCoeffs, Bridge.Ntt.coefficients_size, Array.size_ofFn, hc5_cellVars]
  norm_num

/-- `σ_u`'s and `σ_v`'s coset values are `sigmaU5`, `sigmaV5`. -/
theorem sigmaU5_eq : sigmaU5 = novK hc5.sigmaCoeffs.1 := rfl
theorem sigmaV5_eq : sigmaV5 = novK hc5.sigmaCoeffs.2 := rfl

/-! ## Axioms -/

/-- info: 'PcsQuotient5.C5.HonestQ.vT'_P5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vT'_P5

/-- info: 'PcsQuotient5.C5.HonestQ.coset_ext24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coset_ext24

/-- info: 'PcsQuotient5.C5.HonestQ.values_pad_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms values_pad_eval

end PcsQuotient5.C5.HonestQ
