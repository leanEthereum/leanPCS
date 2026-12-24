-- Ported from b928045d:formal/legacy/Completeness5/Completeness5/{Bad,Check}.lean (`coefficientsF_sum`, `coefficientsF_ofK`,
-- `pairD_mul`, `ddGetD`, `bden5_eq`, `bdenPoly_ne`): leanVM module style, on `Spec.Membership.Index.bDenominator`;
-- the vanishing of the `α³` and `α⁴` parts is proved here (it was evaluated before).
module

public import Membership.Completeness.Quotient.Q

/-!
# The `b` correction's denominator

`tableData`'s denominator is `D_u D_v`'s coefficient `n'` on the coset plus `c_u c_v`. The transform is linear, so it
is `Σ_{e ≤ 4} α^e c_e + c_u c_v`, `c_e` the coefficient `n'` of `D_u D_v`'s `α^e` part (`eK`) on the coset
(`ddC_top`). The `α⁴` part is `1` and the `α³` part is `σ_u + σ_v + γ + 1` (characteristic two), both of degree
below `n'`: their coefficient `n'` is zero (`c4_eq_zero`, `c3_eq_zero`). The other three are `b_denominator`'s
(`Index.bDenominator`), so **`den_eq`**: the denominator is `bPoly` at `α`; **`bPoly_ne`**: `wiringCheck` makes
`bPoly` nonzero, so off its roots the denominator is not zero (`den_ne_zero`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial QuotientSecurity

attribute [local irreducible] Spec.Membership.membership

namespace Membership.Completeness.Honest

open LeanVM.Parameters Spec.Membership
open Membership.Claims.Ntt (stageF coefficientsF valuesF lamAt)

/-! ## The transform is linear -/

section Linear

variable {M : Type} [CommRing M] [Algebra K M] [CharP M 2]

theorem coefficientsF_congr (lamOf : ℕ → ℕ → K) (m : ℕ) {a b : ℕ → M} (h : ∀ i < 2 ^ m, a i = b i) {p : ℕ}
    (hp : p < 2 ^ m) : coefficientsF lamOf m a p = coefficientsF lamOf m b p :=
  Membership.Claims.Ntt.foldl_congr false lamOf (List.range m) (fun _ hk ↦ List.mem_range.mp hk) h p hp

theorem stageF_sum {ι : Type} (s : Finset ι) (a : ι → M) (gg : ι → ℕ → M) (fwd : Bool) (lam : ℕ → K)
    (k p : ℕ) :
    stageF fwd lam k (fun i ↦ ∑ j ∈ s, a j * gg j i) p = ∑ j ∈ s, a j * stageF fwd lam k (gg j) p := by
  unfold stageF
  simp only
  split_ifs <;> simp only [Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem coefficientsF_sum {ι : Type} (s : Finset ι) (a : ι → M) (lamOf : ℕ → ℕ → K) :
    ∀ (m : ℕ) (gg : ι → ℕ → M) (p : ℕ),
      coefficientsF lamOf m (fun i ↦ ∑ j ∈ s, a j * gg j i) p = ∑ j ∈ s, a j * coefficientsF lamOf m (gg j) p
  | 0, _, _ => rfl
  | m + 1, gg, p => by
    rw [Membership.Claims.Ntt.coefficientsF_succ]
    have e : coefficientsF lamOf m (fun i ↦ ∑ j ∈ s, a j * gg j i) =
        fun i ↦ ∑ j ∈ s, a j * coefficientsF lamOf m (gg j) i :=
      funext fun i ↦ coefficientsF_sum s a lamOf m gg i
    rw [e, stageF_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Membership.Claims.Ntt.coefficientsF_succ]

theorem stageF_add (fwd : Bool) (lam : ℕ → K) (k : ℕ) (a b : ℕ → M) (p : ℕ) :
    stageF fwd lam k (fun i ↦ a i + b i) p = stageF fwd lam k a p + stageF fwd lam k b p := by
  unfold stageF
  simp only
  split_ifs <;> ring

theorem coefficientsF_add (lamOf : ℕ → ℕ → K) : ∀ (m : ℕ) (a b : ℕ → M) (p : ℕ),
    coefficientsF lamOf m (fun i ↦ a i + b i) p = coefficientsF lamOf m a p + coefficientsF lamOf m b p
  | 0, _, _, _ => rfl
  | m + 1, a, b, p => by
    rw [Membership.Claims.Ntt.coefficientsF_succ, Membership.Claims.Ntt.coefficientsF_succ,
      Membership.Claims.Ntt.coefficientsF_succ]
    have e : coefficientsF lamOf m (fun i ↦ a i + b i) =
        fun i ↦ coefficientsF lamOf m a i + coefficientsF lamOf m b i :=
      funext fun i ↦ coefficientsF_add lamOf m a b i
    rw [e, stageF_add]

theorem stageF_mul (fwd : Bool) (lam : ℕ → K) (k : ℕ) (c : M) (a : ℕ → M) (p : ℕ) :
    stageF fwd lam k (fun i ↦ c * a i) p = c * stageF fwd lam k a p := by
  unfold stageF
  simp only
  split_ifs <;> ring

theorem coefficientsF_mul (lamOf : ℕ → ℕ → K) (c : M) : ∀ (m : ℕ) (a : ℕ → M) (p : ℕ),
    coefficientsF lamOf m (fun i ↦ c * a i) p = c * coefficientsF lamOf m a p
  | 0, _, _ => rfl
  | m + 1, a, p => by
    rw [Membership.Claims.Ntt.coefficientsF_succ, Membership.Claims.Ntt.coefficientsF_succ]
    have e : coefficientsF lamOf m (fun i ↦ c * a i) = fun i ↦ c * coefficientsF lamOf m a i :=
      funext fun i ↦ coefficientsF_mul lamOf c m a i
    rw [e, stageF_mul]

end Linear

theorem stageF_ofK (fwd : Bool) (lam : ℕ → K) (k : ℕ) (a : ℕ → K) (p : ℕ) :
    algebraMap K E (stageF fwd lam k a p) = stageF fwd lam k (fun i ↦ algebraMap K E (a i)) p := by
  unfold stageF
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs <;> simp [map_add, map_mul]

theorem coefficientsF_ofK (lamOf : ℕ → ℕ → K) : ∀ (m : ℕ) (v : ℕ → K) (p : ℕ),
    algebraMap K E (coefficientsF lamOf m v p) = coefficientsF lamOf m (fun i ↦ algebraMap K E (v i)) p
  | 0, _, _ => rfl
  | m + 1, v, p => by
    rw [Membership.Claims.Ntt.coefficientsF_succ, Membership.Claims.Ntt.coefficientsF_succ, stageF_ofK]
    congr 1
    funext i
    exact coefficientsF_ofK lamOf m v i

/-- The twiddles of the coset's transform. -/
abbrev lam24 : ℕ → ℕ → K := lamAt (chain (cosetOffset 24) 24)

/-- The coset transform of the values of a polynomial of `2^24` coefficients (the entries `c`) gives them back. -/
theorem coefficientsF_values (c : Array K) (hc : c.size = 2 ^ 24) {p : ℕ} (hp : p < 2 ^ 24) :
    coefficientsF lam24 24 (fun i ↦ (values 24 (cosetOffset 24) c).getD i 0) p = c.getD p 0 := by
  rw [coefficientsF_congr lam24 24 (b := valuesF lam24 24 fun i ↦ c.getD i 0)
      (fun i hi ↦ Membership.Claims.Ntt.values_getD_K' 24 _ c hc i hi) hp,
    Membership.Claims.Ntt.coefficientsF_valuesF]

/-- The transform of the constant `1` is `1` at coefficient `0`, `0` elsewhere. -/
theorem coefficientsF_one {p : ℕ} (hp : p < 2 ^ 24) (hp0 : p ≠ 0) : coefficientsF lam24 24 (fun _ ↦ (1 : K)) p = 0 := by
  have hv : ∀ i < 2 ^ 24, (1 : K) = valuesF lam24 24 (fun j ↦ if j = 0 then 1 else 0) i := fun i hi => by
    rw [Membership.Claims.Ntt.valuesF_eval (Membership.Claims.Ntt.cantorUpTo (by decide)) _ (by decide) _ hi,
      Membership.Claims.Ntt.nov, Finset.sum_eq_single 0 (fun j _ hj ↦ by rw [ite_eq_right hj, mul_zero])
        (fun h ↦ absurd (Finset.mem_range.mpr (by norm_num)) h), ite_eq_left rfl, mul_one]
    simp [Membership.Claims.Ntt.X]
  rw [coefficientsF_congr lam24 24 hv hp, Membership.Claims.Ntt.coefficientsF_valuesF, ite_eq_right hp0]

/-! ## `D_u D_v`'s parts in `α` -/

/-- `D_u D_v`'s coefficient of `α^e` at the coset point `i` (`b_denominator`'s `E₀, E₁, E₂`, then `E₃`, `E₄ = 1`), on
the values `su`, `sv` of `σ_u`, `σ_v`. -/
noncomputable def eK (su sv : Array K) (e i : ℕ) : K :=
  let x := xc i
  let g := gamma1 (2 ^ 23)
  let s1 := su.getD i 0
  let s2 := sv.getD i 0
  if e = 0 then x * s1 * ((x + g) * s2)
  else if e = 1 then (x + s1) * ((x + g) * s2) + x * s1 * (x + g + s2)
  else if e = 2 then x * s1 + (x + g) * s2 + (x + s1) * (x + g + s2)
  else if e = 3 then s1 + s2 + g else 1

theorem eK_0 (su sv : Array K) (i : ℕ) :
    eK su sv 0 i = xc i * su.getD i 0 * ((xc i + gamma1 (2 ^ 23)) * sv.getD i 0) := rfl

theorem eK_1 (su sv : Array K) (i : ℕ) :
    eK su sv 1 i = (xc i + su.getD i 0) * ((xc i + gamma1 (2 ^ 23)) * sv.getD i 0) +
      xc i * su.getD i 0 * (xc i + gamma1 (2 ^ 23) + sv.getD i 0) := rfl

theorem eK_2 (su sv : Array K) (i : ℕ) :
    eK su sv 2 i = xc i * su.getD i 0 + (xc i + gamma1 (2 ^ 23)) * sv.getD i 0 +
      (xc i + su.getD i 0) * (xc i + gamma1 (2 ^ 23) + sv.getD i 0) := rfl

theorem eK_3 (su sv : Array K) (i : ℕ) : eK su sv 3 i = su.getD i 0 + sv.getD i 0 + gamma1 (2 ^ 23) := rfl

theorem eK_4 (su sv : Array K) (i : ℕ) : eK su sv 4 i = 1 := rfl

theorem eK_congr {su sv su' sv' : Array K} {i : ℕ} (h1 : su.getD i 0 = su'.getD i 0)
    (h2 : sv.getD i 0 = sv'.getD i 0) (e : ℕ) : eK su sv e i = eK su' sv' e i := by
  unfold eK; rw [h1, h2]

/-- `(α + x)(α + s₁)(α + x + g)(α + s₂) = Σ_e α^e E_e`. -/
theorem pair_expand (α : E) (su sv : Array K) (i : ℕ) :
    pairD α (xc i) (su.getD i 0) * pairD α (xc i + gamma1 (2 ^ 23)) (sv.getD i 0) =
      ∑ e ∈ range 5, α ^ e * ofK (eK su sv e i) := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, eK_0, eK_1, eK_2, eK_3, eK_4]
  simp only [pairD, ofK_add, ofK_mul, ofK_one]
  linear_combination (α ^ 3 * ofK (xc i)) * h2

/-! ## `b_denominator` -/

/-- `b_denominator`'s `E_e` at the coset point `i`, on `m` variables. -/
def atB (m : ℕ) (su sv : Array K) (e i : ℕ) : K :=
  let x := cosetOffset m + point i
  let gamma := gamma1 (2 ^ (m - 1))
  let (u, v) := (su.getD i 0, sv.getD i 0)
  let (xu, xgv, xs, xgs) := (x + u, x + gamma + v, x * u, (x + gamma) * v)
  if e = 0 then xs * xgs else if e = 1 then xu * xgs + xs * xgv else xs + xgs + xu * xgv

/-- `b_denominator`'s coefficient `n'` of `E_e`. -/
def coeffB (m : ℕ) (su sv : Array K) (e : ℕ) : K :=
  (coefficients m (cosetOffset m) (Array.ofFn (n := 2 * 2 ^ (m - 1)) fun i ↦ atB m su sv e i.val)).getD
    (2 ^ (m - 1)) 0

/-- `σ_u`'s values on the coset, as `b_denominator` computes them. -/
def bsu (index : Index) : Array K := values index.vars (cosetOffset index.vars) (toWords index.vars index.sigmaU).toArray

/-- `σ_v`'s values on the coset, as `b_denominator` computes them. -/
def bsv (index : Index) : Array K := values index.vars (cosetOffset index.vars) (toWords index.vars index.sigmaV).toArray

theorem bDenominator_eq (index : Index) : index.bDenominator =
    (coeffB index.vars (bsu index) (bsv index) 0 +
        index.sigmaU.getD (2 ^ (index.vars - 1) - 1) 0 * index.sigmaV.getD (2 ^ (index.vars - 1) - 1) 0,
      coeffB index.vars (bsu index) (bsv index) 1, coeffB index.vars (bsu index) (bsv index) 2) := rfl

theorem atB_eq (su sv : Array K) (i : ℕ) : ∀ e ≤ 2, atB 24 su sv e i = eK su sv e i
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | _ + 3, h => absurd h (by omega)

theorem coeffB_eq (su sv : Array K) (e : ℕ) (he : e ≤ 2) :
    coeffB 24 su sv e = coefficientsF lam24 24 (eK su sv e) (2 ^ 23) := by
  have h : ∀ i < 2 ^ 24, (Array.ofFn (n := 2 * 2 ^ (24 - 1)) fun i ↦ atB 24 su sv e i.val).getD i 0 =
      eK su sv e i := fun i hi ↦ (getD_ofFn _ (lt_of_lt_of_eq hi (by norm_num)) 0).trans (atB_eq su sv i e he)
  unfold coeffB
  rw [Membership.Claims.Ntt.coefficients_getD_K' 24 _ _ (by rw [Array.size_ofFn]; norm_num) _ (by norm_num)]
  exact coefficientsF_congr lam24 24 h (by norm_num)

theorem toWords_toArray (n : ℕ) (a : Array K) : (toWords n a).toArray = padTo a (2 ^ n) := rfl

theorem bsu_getD {i : ℕ} (hi : i < 2 ^ 24) : (bsu deployedIndex).getD i 0 = (cv 24 deployedIndex.sigmaU).getD i 0 := by
  rw [cv_sigmaU hi, bsu, deployedIndex_vars, toWords_toArray,
    values_pad_K _ Membership.Claims.sigmaU_size rfl hi, I0_sigmaU]

theorem bsv_getD {i : ℕ} (hi : i < 2 ^ 24) : (bsv deployedIndex).getD i 0 = (cv 24 deployedIndex.sigmaV).getD i 0 := by
  rw [cv_sigmaV hi, bsv, deployedIndex_vars, toWords_toArray,
    values_pad_K _ Membership.Claims.sigmaV_size rfl hi, I0_sigmaV]

/-! ## The denominator -/

section Run

variable (st : Statement) (u v : Array K) (α : E)

/-- `D_u D_v`'s coset coefficient `n'` of the `α^e` part. -/
noncomputable abbrev cE (e : ℕ) : K :=
  coefficientsF lam24 24 (eK (cv 24 deployedIndex.sigmaU) (cv 24 deployedIndex.sigmaV) e) (2 ^ 23)

/-- **The denominator's `D_u D_v` part, by linearity**: `Σ_e α^e c_e`. -/
theorem ddC_top : (ddC st u v α).getD (2 ^ 23) 0 = ∑ e ∈ range 5, α ^ e * ofK (cE e) := by
  have hV : ∀ i < 2 ^ 24,
      ((qParts 24 deployedIndex st.words (coefficients 23 0 u) (coefficients 23 0 v) (hC u v α) α).map
        (·.2)).getD i 0 =
      ∑ e ∈ range 5, α ^ e * ofK (eK (cv 24 deployedIndex.sigmaU) (cv 24 deployedIndex.sigmaV) e i) :=
    fun i hi ↦ (qParts_getD _ _ _ _ _ _ _ hi).trans (pair_expand α _ _ i)
  rw [ddC_eq, Membership.Claims.Ntt.coefficients_getD_E' 24 _ _ (qParts_size _ _ _ _ _ _ _) _ (by norm_num),
    coefficientsF_congr lam24 24 hV (by norm_num), coefficientsF_sum]
  exact Finset.sum_congr rfl fun e _ ↦ congrArg (α ^ e * ·) (coefficientsF_ofK lam24 24 _ (2 ^ 23)).symm

theorem c4_eq_zero : cE 4 = 0 := by
  show coefficientsF lam24 24 (fun _ ↦ (1 : K)) (2 ^ 23) = 0
  exact coefficientsF_one (by norm_num) (by norm_num)

theorem cv_coefficientsF (a : Array K) (ha : a.size = 2 ^ 23) :
    coefficientsF lam24 24 (fun i ↦ (cv 24 a).getD i 0) (2 ^ 23) = 0 := by
  rw [cv, coefficientsF_values _ (by rw [padTo, Array.size_ofFn]; norm_num) (by norm_num),
    padTo_getD_K _ (by norm_num), getD_ge a 0 (le_of_eq ha)]

theorem c3_eq_zero : cE 3 = 0 := by
  have e : eK (cv 24 deployedIndex.sigmaU) (cv 24 deployedIndex.sigmaV) 3 =
      fun i ↦ ((cv 24 deployedIndex.sigmaU).getD i 0 + (cv 24 deployedIndex.sigmaV).getD i 0) +
        gamma1 (2 ^ 23) * 1 := by
    funext i; rw [eK_3, mul_one]
  rw [cE, e, coefficientsF_add, coefficientsF_add, coefficientsF_mul,
    cv_coefficientsF _ Membership.Claims.sigmaU_size, cv_coefficientsF _ Membership.Claims.sigmaV_size,
    coefficientsF_one (by norm_num) (by norm_num)]
  ring

theorem coeffB_cE (e : ℕ) (he : e ≤ 2) :
    coeffB 24 (bsu deployedIndex) (bsv deployedIndex) e = cE e := by
  rw [coeffB_eq _ _ e he]
  exact coefficientsF_congr lam24 24 (fun i hi ↦ eK_congr (bsu_getD hi) (bsv_getD hi) e) (by norm_num)

/-- **The denominator is `bPoly` at `α`.** -/
theorem den_eq : (ddC st u v α).getD (2 ^ 23) 0 + ofK sigmaTop = bPoly.eval α := by
  have hd : deployedIndex.bDenominator = (cE 0 + sigmaTop, cE 1, cE 2) := by
    rw [bDenominator_eq, deployedIndex_vars, coeffB_cE 0 (by norm_num), coeffB_cE 1 (by norm_num),
      coeffB_cE 2 (by norm_num)]
    rfl
  rw [ddC_top, bPoly, hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c3_eq_zero, c4_eq_zero, ofK_zero, mul_zero,
    add_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ofK_add, pow_zero, pow_one, one_mul]
  ring

end Run

/-- **`wiringCheck` makes `bPoly` nonzero.** -/
theorem bPoly_ne (hW : wiringCheck = true) : bPoly ≠ 0 := by
  intro h
  have h2 : bPoly.coeff 2 = ofK deployedIndex.bDenominator.2.2 := by unfold bPoly; simp
  have h1 : bPoly.coeff 1 = ofK deployedIndex.bDenominator.2.1 := by unfold bPoly; simp
  have h0 : bPoly.coeff 0 = ofK deployedIndex.bDenominator.1 := by unfold bPoly; simp
  rw [h, coeff_zero] at h2 h1 h0
  have e2 := ofK_injective (h2.symm.trans ofK_zero.symm)
  have e1 := ofK_injective (h1.symm.trans ofK_zero.symm)
  have e0 := ofK_injective (h0.symm.trans ofK_zero.symm)
  unfold wiringCheck at hW
  simp [e0, e1, e2] at hW

/-- **Off `alphaBad` the denominator is not zero.** -/
theorem den_ne_zero (hW : wiringCheck = true) (st : Statement) (u v : Array K) {α : E} (hα : α ∉ alphaBad) :
    (ddC st u v α).getD (2 ^ 23) 0 + ofK sigmaTop ≠ 0 := by
  rw [den_eq]
  intro h0
  exact hα (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (bPoly_ne hW)).mpr h0)))

end Membership.Completeness.Honest

/-! ## Axioms -/

/-- info: 'Membership.Completeness.Honest.den_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Honest.den_eq

/-- info: 'Membership.Completeness.Honest.den_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Honest.den_ne_zero

end
