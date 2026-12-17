-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q; `docs/membership/V5.md` §2, the `b` correction): the degenerate challenges
-- of v5z's honest run and the evaluated check `WiringCheck5`, in the style of `E2ECompleteness/PcsHBad.lean`.
import Completeness5.Claims
import E2ECompleteness.PcsHBad

/-!
# The degenerate challenges are rare

* **The `b` correction's denominator** `bden5 stmt α` (`D_u D_v`'s coefficient `n'` on the coset plus `c_u c_v`) is
  `Σ_{k ≤ 4} α^k c_k + c_u c_v`, `c_k ∈ K` the coefficient `n'` of the `k`-th elementary symmetric function of
  `D_u D_v`'s four roots `x, σ_u, x + γ, σ_v` over the coset (`bden5_eq`; the transform is linear). **`WiringCheck5`**,
  an evaluated check on the deployed index: `c₄ = c₃ = 0` and `(c₂, c₁, c₀ + c_u c_v) ≠ 0`. Then the denominator is a
  nonzero polynomial of degree at most two in `α`: at most two roots.
* **`alphaBad`**: the labels (`2^24`), those roots, `σ_u(0)`, `σ_v(0)`; at most `2^24 + 4` values (`card_alphaBad_le`).
* **`badS alphaBad α`** (`Claims.lean`): the roots of the product of the reduction's denominators at `s`, a nonzero
  polynomial of degree at most `5 · 2^23 + 12` off `alphaBad` (`card_badS_le`).
-/

open Polynomial Finset
open LeanVM.Parameters LeanVM.Protocol
open PcsQuotient PcsQuotient.Domain QuotientSecurity

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder

namespace PcsQuotient5.C5

/-! ## Roots -/

/-- A nonzero polynomial vanishes at most `natDegree` times. -/
theorem card_filter_eval_le (p : E[X]) (hp : p ≠ 0) :
    (univ.filter fun x ↦ p.eval x = 0).card ≤ p.natDegree := by
  classical
  calc (univ.filter fun x ↦ p.eval x = 0).card ≤ p.roots.toFinset.card :=
        card_le_card fun x hx ↦ by
          rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
          exact (mem_filter.mp hx).2
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p

/-! ## The transform is linear -/

section Linear

open Bridge.Ntt

theorem stageF_sum {ι : Type} (s : Finset ι) (a : ι → E) (gg : ι → ℕ → E) (fwd : Bool) (lam : ℕ → K) (k p : ℕ) :
    stageF fwd lam k (fun i ↦ ∑ j ∈ s, a j * gg j i) p = ∑ j ∈ s, a j * stageF fwd lam k (gg j) p := by
  unfold stageF
  simp only
  split_ifs <;> simp only [Finset.mul_sum, ← Finset.sum_add_distrib] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem coefficientsF_sum {ι : Type} (s : Finset ι) (a : ι → E) (lamOf : ℕ → ℕ → K) :
    ∀ (m : ℕ) (gg : ι → ℕ → E) (p : ℕ),
      coefficientsF lamOf m (fun i ↦ ∑ j ∈ s, a j * gg j i) p = ∑ j ∈ s, a j * coefficientsF lamOf m (gg j) p
  | 0, _, _ => rfl
  | m + 1, gg, p => by
    rw [coefficientsF_succ]
    have e : coefficientsF lamOf m (fun i ↦ ∑ j ∈ s, a j * gg j i) =
        fun i ↦ ∑ j ∈ s, a j * coefficientsF lamOf m (gg j) i := funext fun i ↦ coefficientsF_sum s a lamOf m gg i
    rw [e, stageF_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coefficientsF_succ]

theorem stageF_ofK (fwd : Bool) (lam : ℕ → K) (k : ℕ) (a : ℕ → K) (p : ℕ) :
    algebraMap K E (stageF fwd lam k a p) = stageF fwd lam k (fun i ↦ algebraMap K E (a i)) p := by
  unfold stageF
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs <;> simp [map_add, map_mul]

theorem coefficientsF_ofK (lamOf : ℕ → ℕ → K) : ∀ (m : ℕ) (v : ℕ → K) (p : ℕ),
    algebraMap K E (coefficientsF lamOf m v p) = coefficientsF lamOf m (fun i ↦ algebraMap K E (v i)) p
  | 0, _, _ => rfl
  | m + 1, v, p => by
    rw [coefficientsF_succ, coefficientsF_succ, stageF_ofK]
    congr 1
    funext i
    exact coefficientsF_ofK lamOf m v i

/-- The transform reads only the first `2^m` entries. -/
theorem coefficientsF_congr {M : Type} [CommRing M] [Algebra K M] [CharP M 2] (lamOf : ℕ → ℕ → K) (m : ℕ)
    {a b : ℕ → M} (h : ∀ i < 2 ^ m, a i = b i) {p : ℕ} (hp : p < 2 ^ m) :
    coefficientsF lamOf m a p = coefficientsF lamOf m b p :=
  foldl_congr false lamOf (List.range m) (fun _ hk ↦ List.mem_range.mp hk) h p hp

end Linear

/-! ## The denominator of the `b` correction -/

/-- The coset's point `i`: `β₂₄ + B(i)`. -/
def cosetPt (i : ℕ) : K := cosetOffset 24 + point i

/-- `σ_u`'s value at the coset's point `i` (`quotientRaw`'s `suX`). -/
def suX5 (c : HalfCircuit) (i : ℕ) : K := (values 24 (cosetOffset 24) (padTo c.sigmaCoeffs.1 (2 ^ 24))).getD i 0

/-- `σ_v`'s value at the coset's point `i`. -/
def svX5 (c : HalfCircuit) (i : ℕ) : K := (values 24 (cosetOffset 24) (padTo c.sigmaCoeffs.2 (2 ^ 24))).getD i 0

/-- The elementary symmetric function `e_k` of `a, b, c, d` (`(α + a)(α + b)(α + c)(α + d) = Σ_k α^k e_{4−k}`). -/
def esym (a b c d : K) : ℕ → K
  | 0 => a * b * c * d
  | 1 => a * b * c + a * b * d + a * c * d + b * c * d
  | 2 => a * b + a * c + a * d + b * c + b * d + c * d
  | 3 => a + b + c + d
  | _ => 1

/-- `D_u D_v`'s `k`-th coefficient in `α` at the coset's point `i`. -/
def ddE (c : HalfCircuit) (k i : ℕ) : K :=
  esym (cosetPt i) (suX5 c i) (cosetPt i + point (2 ^ 23)) (svX5 c i) k

/-- **`c_k`**: the coefficient `n'` of `ddE k` on the coset. -/
def ddCoef (c : HalfCircuit) (k : ℕ) : K :=
  (coefficients 24 (cosetOffset 24) (Array.ofFn (n := 2 ^ 24) fun i ↦ ddE c k i.val)).getD (2 ^ 23) 0

theorem pairD_mul (α : E) (a b c d : K) :
    pairD α a b * pairD α c d = ∑ k ∈ range 5, α ^ k * ofK (esym a b c d k) := by
  simp only [pairD, Finset.sum_range_succ, Finset.sum_range_zero, esym, V5zCore.ofK_eq_algebraMap, map_add,
    map_mul, map_one, zero_add, pow_zero, pow_one, one_mul]
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination (α ^ 3 * (algebraMap K E a + algebraMap K E b + algebraMap K E c + algebraMap K E d) * 0 +
    0) * h2

private theorem getD_ofFn_lt {A : Type} {n : ℕ} (f : Fin n → A) {i : ℕ} (h : i < n) (d : A) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- `D_u D_v`'s coefficients on the coset, at index `n'`: `Σ_k α^k c_k` (before the top coefficient). -/
theorem ddGetD (c : HalfCircuit) (hcv : c.cellVars = 24) (stmt : Statement) (α : E) :
    (quotientRaw c stmt #[] #[] #[] #[] α).2.getD (2 ^ 23) 0 =
      ∑ k ∈ range 5, α ^ k * ofK (ddCoef c k) := by
  unfold quotientRaw
  simp -implicitDefEqProofs only [hcv, Array.map_ofFn, Function.comp_def, show (24 : ℕ) - 1 = 23 from rfl]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  simp only [show (0 : ℕ) ≠ 2 ^ 23 by norm_num, ite_false]
  rw [← Array.getD_eq_getD_getElem?, Bridge.Ntt.coefficients_getD_E' 24 _ _ (by simp [hcv]) _ (by norm_num)]
  rw [coefficientsF_congr _ 24 (b := fun i ↦ ∑ k ∈ range 5, α ^ k *
      (fun k i ↦ ofK ((Array.ofFn (n := 2 ^ 24) fun i : Fin (2 ^ 24) ↦ ddE c k i.val).getD i 0)) k i) ?_
      (by norm_num)]
  · rw [coefficientsF_sum]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (α ^ k * ·) ?_
    rw [ddCoef, V5zCore.ofK_eq_algebraMap, Bridge.Ntt.coefficients_getD_K' 24 _ _ (by simp) _ (by norm_num),
      coefficientsF_ofK]
    simp only [V5zCore.ofK_eq_algebraMap]
  · intro i hi
    have hi' : i < 2 * 2 ^ (c.cellVars - 1) := by rw [hcv]; norm_num at hi ⊢; omega
    rw [getD_ofFn_lt _ hi']
    simp only [getD_ofFn_lt _ hi]
    exact pairD_mul _ _ _ _ _

/-- **The evaluated check on the deployed index**: `c₄ = c₃ = 0` and the quadratic `c₂ α² + c₁ α + c₀ + c_u c_v` is
not zero (`lake exe membership-v5z-wiring-check`). -/
def WiringCheck5 : Prop :=
  ddCoef hc5 4 = 0 ∧ ddCoef hc5 3 = 0 ∧ ¬ (ddCoef hc5 2 = 0 ∧ ddCoef hc5 1 = 0 ∧ ddCoef hc5 0 + sigmaTop = 0)

/-- The denominator as a polynomial in `α`. -/
noncomputable def bdenPoly : E[X] :=
  C (ofK (ddCoef hc5 2)) * X ^ 2 + C (ofK (ddCoef hc5 1)) * X + C (ofK (ddCoef hc5 0 + sigmaTop))

theorem bden5_eq (hW : WiringCheck5) (stmt : Statement) (α : E) : bden5 stmt α = bdenPoly.eval α := by
  unfold bden5 ddArr
  rw [ddGetD hc5 cellVars_hc5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bdenPoly, hW.1, hW.2.1, V5zCore.ofK_eq_algebraMap,
    map_zero, map_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

theorem bdenPoly_ne (hW : WiringCheck5) : bdenPoly ≠ 0 := by
  intro h
  have hinj : Function.Injective (ofK : K → E) := (algebraMap K E).injective
  have h2 := congrArg (fun p : E[X] ↦ p.coeff 2) h
  have h1 := congrArg (fun p : E[X] ↦ p.coeff 1) h
  have h0 := congrArg (fun p : E[X] ↦ p.coeff 0) h
  simp only [bdenPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h2 h1 h0
  norm_num at h2 h1 h0
  refine hW.2.2 ⟨hinj (by simpa using h2), hinj (by simpa using h1), hinj (by simpa using h0)⟩

theorem natDegree_bdenPoly : bdenPoly.natDegree ≤ 2 := by
  unfold bdenPoly
  compute_degree

/-! ## The degenerate `α` -/

/-- **The degenerate `α`**: the labels, the roots of the `b` correction's denominator, `σ_u(0)` and `σ_v(0)`. -/
noncomputable def alphaBad : Finset E :=
  labelsE ∪ univ.filter (fun α ↦ bdenPoly.eval α = 0) ∪ {ofK (sigmaU5.eval 0), ofK (sigmaV5.eval 0)}

theorem not_badAlpha (hW : WiringCheck5) (stmt : Statement) (α : E) (h : α ∉ alphaBad) : α ∉ badAlpha stmt := by
  simp only [alphaBad, mem_union, not_or, mem_filter, mem_univ, true_and] at h
  simp only [badAlpha, mem_union, not_or, mem_filter, mem_univ, true_and]
  exact ⟨h.1.1, by rw [bden5_eq hW]; exact h.1.2⟩

theorem card_alphaBad_le (hW : WiringCheck5) : alphaBad.card ≤ 2 ^ 24 + 4 := by
  have h1 : (labelsE ∪ univ.filter (fun α ↦ bdenPoly.eval α = 0)).card ≤ 2 ^ 24 + 2 :=
    (card_union_le _ _).trans (add_le_add (card_image_le.trans (by simp))
      ((card_filter_eval_le _ (bdenPoly_ne hW)).trans natDegree_bdenPoly))
  calc alphaBad.card ≤ _ + _ := card_union_le _ _
    _ ≤ (2 ^ 24 + 2) + 2 := add_le_add h1 card_le_two
    _ = 2 ^ 24 + 4 := by norm_num

end PcsQuotient5.C5
