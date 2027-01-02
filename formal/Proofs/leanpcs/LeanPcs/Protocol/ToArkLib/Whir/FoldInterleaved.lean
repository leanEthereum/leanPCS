/-
  LeanPcs.Protocol.ToArkLib.Whir.FoldInterleaved

  The fold of interleaved words by exact line agreement over an extension field: the exceptional
  challenges of one pair of words over the extension serve every lane at once. Candidate for
  ArkLib.
-/

module

public import LeanVM.Protocol.ToArkLib.Whir.Fold
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Lagrange

/-!
# Folding interleaved words without the lane factor

Folding lane by lane pays one exceptional set per lane. A family `b` of an extension `F'` of
`F`, linearly independent over `F`, packs the lanes `w : ρ → ι → F` into the one word
`x ↦ ∑ u, w u x • b u` over `F'`, and a tuple `P` of polynomials over `F` into the polynomial
`∑ u, b u (P u)` over `F'`, which determines `P`. Exact line agreement of the code over `F'`, on
the same domain, then gives one exceptional set for all lanes.

* `exists_pair_of_lineExact_ext`: **the fold by exact line agreement over an extension.** If the
  code over `F'` has uniform exact line agreement with a threshold `A ≥ k`, at most `⌊B⌋₊`
  challenges `s` are exceptional, whatever the number of lanes, and for every other `s` every
  tuple `P` of degree below `k` agreeing with the fold `(1 − s) f + s g` on a set `S` of at least
  `A` columns is `(1 − s) P₀ + s P₁` for a pair of degree below `k` agreeing with `(f, g)` on all
  of `S`. A polynomial of degree below `k` over `F'` taking a packed word on at least `k` points
  is the packing of a tuple over `F`, which is why the threshold exceeds the degree.
* `exists_finite_ext_linearIndependent`: a finite field `F` has a finite extension with `|ρ|`
  elements linearly independent over `F` (the splitting field of `X^(q^(|ρ|+1)) − X`, `q = |F|`,
  of degree above `|ρ|`).
* `exists_pair_of_lineExact_interleaved`: the same from exact line agreement over every finite
  field, at that extension.
-/

namespace LeanPcs.Protocol.Whir
open LeanVM.Protocol LeanVM.Protocol.Whir

open Finset Polynomial

@[expose] public section

variable {F F' ι ρ : Type*} [Field F] [Field F'] [Algebra F F'] [Fintype ρ]

/-- The tuple `P` of polynomials over `F` as one polynomial over the extension `F'`, combined by
the family `b`: `∑ u, b u (P u)`. -/
private noncomputable def combine (b : ρ → F') (P : ρ → F[X]) : F'[X] :=
  ∑ u, C (b u) * (P u).map (algebraMap F F')

/-- The coefficients of `combine b P` are the combinations by `b` of the coefficients of `P`. -/
private theorem coeff_combine (b : ρ → F') (P : ρ → F[X]) (i : ℕ) :
    (combine b P).coeff i = Fintype.linearCombination F b fun u ↦ (P u).coeff i := by
  simp [combine, Fintype.linearCombination_apply, Algebra.smul_def, mul_comm]

/-- The values of `combine b P` on `F` are the combinations by `b` of the values of `P`. -/
private theorem eval_combine (b : ρ → F') (P : ρ → F[X]) (y : F) :
    (combine b P).eval (algebraMap F F' y) =
      Fintype.linearCombination F b fun u ↦ (P u).eval y := by
  simp only [combine, eval_finsetSum, eval_mul, eval_C, eval_map_apply,
    Fintype.linearCombination_apply, Algebra.smul_def, mul_comm]

/-- A combination of polynomials of degree below `k` has degree below `k`. -/
private theorem degree_combine_lt (b : ρ → F') {P : ρ → F[X]} {k : ℕ} (hP : ∀ u, (P u).degree < k) :
    (combine b P).degree < k :=
  (degree_lt_iff_coeff_zero _ _).mpr fun i hi ↦ by
    rw [coeff_combine, show (fun u ↦ (P u).coeff i) = 0 from
      funext fun u ↦ (degree_lt_iff_coeff_zero _ _).mp (hP u) i hi, map_zero]

/-- The combination by a linearly independent family determines the tuple. -/
private theorem combine_injective {b : ρ → F'} (hb : LinearIndependent F b) :
    Function.Injective (combine (F := F) b) := fun P Q h ↦ by
  ext u i
  exact congrFun (hb.fintypeLinearCombination_injective
    ((coeff_combine b P i).symm.trans (h ▸ coeff_combine b Q i))) u

/-- The combination of `Q₀ + s Q₁`. -/
private theorem combine_add_C_mul (b : ρ → F') (Q₀ Q₁ : ρ → F[X]) (s : F) :
    combine b (fun u ↦ Q₀ u + C s * Q₁ u) =
      combine b Q₀ + C (algebraMap F F' s) * combine b Q₁ := by
  simp only [combine, Polynomial.map_add, Polynomial.map_mul, map_C, mul_add, sum_add_distrib,
    mul_sum]
  exact congrArg _ (sum_congr rfl fun u _ ↦ mul_left_comm _ _ _)

/-- **Descent of a combination**: a polynomial of degree below `k` over `F'` that takes, on a set
`S` of at least `k` points of `F`, the combination by a linearly independent `b` of the words `w`,
is the combination of a tuple of degree below `k` over `F` agreeing with `w` on `S`. -/
private theorem exists_combine_eq {b : ρ → F'} (hb : LinearIndependent F b) (domain : ι ↪ F) {k : ℕ}
    {S : Finset ι} (hS : k ≤ S.card) (w : ρ → ι → F) {Q' : F'[X]} (hQ' : Q'.degree < k)
    (hev : ∀ x ∈ S, Q'.eval (algebraMap F F' (domain x)) =
      Fintype.linearCombination F b fun u ↦ w u x) :
    ∃ Q : ρ → F[X], (∀ u, (Q u).degree < k) ∧ combine b Q = Q' ∧
      ∀ u, ∀ x ∈ S, (Q u).eval (domain x) = w u x := by
  classical
  obtain ⟨T, hTS, rfl⟩ := exists_subset_card_eq hS
  have hinj : Set.InjOn (domain : ι → F) T := domain.injective.injOn
  have hdeg (u : ρ) : (Lagrange.interpolate T domain (w u)).degree < T.card :=
    Lagrange.degree_interpolate_lt _ hinj
  have heq : combine b (fun u ↦ Lagrange.interpolate T domain (w u)) = Q' :=
    eq_of_degrees_lt_of_eval_index_eq (v := fun x ↦ algebraMap F F' (domain x)) T
      (((algebraMap F F').injective.comp domain.injective).injOn) (degree_combine_lt b hdeg) hQ'
      fun x hx ↦ by
        rw [eval_combine, hev x (hTS hx)]
        simp only [Lagrange.eval_interpolate_at_node _ hinj hx]
  exact ⟨_, hdeg, heq, fun u x hx ↦ congrFun (hb.fintypeLinearCombination_injective
    ((eval_combine b _ _).symm.trans (heq ▸ hev x hx))) u⟩

/-- **The fold by exact line agreement over an extension, per agreement set**: if the code of
degree below `k` over an extension `F'` with a family of `|ρ|` elements linearly independent over
`F` has exact line agreement on the domain at a threshold `A ≥ k`, then outside at most `⌊B⌋₊`
challenges, a tuple of degree below `k` agreeing with the fold `(1 − s) f + s g` on a set of at
least `A` columns is the fold of a pair of degree below `k` agreeing with `(f, g)` on that set. -/
theorem exists_pair_of_lineExact_ext [Fintype ι] [DecidableEq F'] {b : ρ → F'}
    (hb : LinearIndependent F b) (domain : ι ↪ F) {k A : ℕ} {B : ℝ} (hkA : k ≤ A)
    (hline : ReedSolomon.LineExactAgreementBound
      (domain.trans ⟨algebraMap F F', (algebraMap F F').injective⟩) k A B)
    (f g : ρ → ι → F) :
    ∃ ex : Finset F, ex.card ≤ ⌊B⌋₊ ∧ ∀ s ∉ ex, ∀ (P : ρ → F[X]) (S : Finset ι),
      A ≤ S.card → (∀ u, (P u).degree < k) →
      (∀ u, ∀ x ∈ S, (P u).eval (domain x) = (1 - s) * f u x + s * g u x) →
      ∃ P₀ P₁ : ρ → F[X], (∀ u, (P₀ u).degree < k) ∧ (∀ u, (P₁ u).degree < k) ∧
        (∀ u, P u = (1 - C s) * P₀ u + C s * P₁ u) ∧
        ∀ u, ∀ x ∈ S, (P₀ u).eval (domain x) = f u x ∧ (P₁ u).eval (domain x) = g u x := by
  have hφ := (algebraMap F F').injective
  obtain ⟨ex', hcard, hgood⟩ := hline (fun x ↦ Fintype.linearCombination F b fun u ↦ f u x)
    (fun x ↦ Fintype.linearCombination F b fun u ↦ g u x - f u x)
  refine ⟨ex'.preimage _ hφ.injOn, (card_le_card_of_injOn _ (fun _ hs ↦ mem_preimage.mp hs)
    hφ.injOn).trans (Nat.le_floor hcard), fun s hs P S hS hP hagree ↦ ?_⟩
  rw [mem_preimage] at hs
  have hsub : S ⊆ ReedSolomon.polynomialAgreementSet
      (domain.trans ⟨algebraMap F F', hφ⟩)
      (fun x ↦ (Fintype.linearCombination F b fun u ↦ f u x) +
        algebraMap F F' s * Fintype.linearCombination F b fun u ↦ g u x - f u x)
      (combine b P) := fun x hx ↦ by
    rw [ReedSolomon.mem_polynomialAgreementSet]
    refine (eval_combine b P (domain x)).trans ?_
    rw [← Algebra.smul_def, ← map_smul, ← map_add]
    refine congrArg _ (funext fun u ↦ ?_)
    simp only [hagree u x hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨Q₀', Q₁', hQ₀', hQ₁', hPeq, hset⟩ :=
    hgood _ hs _ (degree_combine_lt b hP) (hS.trans (card_le_card hsub))
  have hcommon : ∀ x ∈ S, Q₀'.eval (algebraMap F F' (domain x)) =
        (Fintype.linearCombination F b fun u ↦ f u x) ∧
      Q₁'.eval (algebraMap F F' (domain x)) =
        Fintype.linearCombination F b fun u ↦ g u x - f u x := fun x hx ↦ by
    have hmem := hsub hx
    rwa [hset, ReedSolomon.mem_commonPolynomialAgreementSet] at hmem
  obtain ⟨Q₀, hQ₀, rfl, hev₀⟩ := exists_combine_eq hb domain (hkA.trans hS) f hQ₀'
    fun x hx ↦ (hcommon x hx).1
  obtain ⟨Q₁, hQ₁, rfl, hev₁⟩ := exists_combine_eq hb domain (hkA.trans hS)
    (fun u x ↦ g u x - f u x) hQ₁' fun x hx ↦ (hcommon x hx).2
  have hP' := congrFun (combine_injective hb (hPeq.trans (combine_add_C_mul b Q₀ Q₁ s).symm))
  refine ⟨Q₀, fun u ↦ Q₀ u + Q₁ u, hQ₀, fun u ↦ (degree_add_le _ _).trans_lt
    (max_lt (hQ₀ u) (hQ₁ u)), fun u ↦ ?_, fun u x hx ↦ ⟨hev₀ u x hx, ?_⟩⟩
  · rw [hP' u]
    ring
  · rw [eval_add, hev₀ u x hx, hev₁ u x hx]
    ring

/-- **A finite field has a finite extension with `|ρ|` elements linearly independent over it**:
the splitting field of `X^N − X`, `N = q^(|ρ|+1)`, `q = |F|`, holds its `N` distinct roots
(`X^N − X` is separable, `N` a multiple of the characteristic), so its degree `d` has
`q^(|ρ|+1) ≤ q^d`, and `|ρ|` vectors of a basis are independent. -/
theorem exists_finite_ext_linearIndependent (F : Type) [Field F] [Finite F] (ρ : Type*)
    [Fintype ρ] :
    ∃ (F' : Type) (_ : Field F') (_ : Finite F') (_ : Algebra F F') (b : ρ → F'),
      LinearIndependent F b := by
  classical
  let _ := Fintype.ofFinite F
  set q := Fintype.card F
  set m := Fintype.card ρ
  have hq : 1 < q := FiniteField.isPrimePow_card F |>.one_lt
  let f : F[X] := X ^ q ^ (m + 1) - X
  let F' := f.SplittingField
  have hfin : Finite F' := Module.finite_of_finite F
  let _ := Fintype.ofFinite F'
  have hp : ringChar F ∣ q ^ (m + 1) :=
    dvd_pow ((CharP.cast_eq_zero_iff F (ringChar F) q).mp (FiniteField.cast_card_eq_zero F))
      (Nat.succ_ne_zero m)
  have hsep : f.Separable := galois_poly_separable (ringChar F) _ hp
  have hroots : Fintype.card (f.rootSet F') = q ^ (m + 1) := by
    rw [card_rootSet_eq_natDegree hsep (SplittingField.splits f)]
    exact natDegree_X_pow_sub_X (Nat.one_lt_pow (Nat.succ_ne_zero m) hq)
  have hcard : q ^ (m + 1) ≤ q ^ Module.finrank F F' := by
    rw [← hroots, ← Module.card_eq_pow_finrank (K := F) (V := F')]
    exact Fintype.card_subtype_le _
  have hm : m < Module.finrank F F' := by
    have := (Nat.pow_le_pow_iff_right hq).mp hcard
    omega
  refine ⟨F', inferInstance, hfin, inferInstance,
    (Module.finBasis F F') ∘ Fin.castLE hm.le ∘ Fintype.equivFin ρ, ?_⟩
  exact (Module.finBasis F F').linearIndependent.comp _
    ((Fin.castLE_injective hm.le).comp (Fintype.equivFin ρ).injective)

/-- **The fold of interleaved words by exact line agreement, per agreement set**: if the code of
degree below `k` has exact line agreement over every finite field at a threshold `A ≥ k`, then
outside at most `⌊B⌋₊` challenges, whatever the number of lanes, a tuple of degree below `k`
agreeing with the fold `(1 − s) f + s g` on a set of at least `A` columns is the fold of a pair of
degree below `k` agreeing with `(f, g)` on that set. -/
theorem exists_pair_of_lineExact_interleaved {F : Type} [Field F] [Finite F] {ι : Type*}
    [Fintype ι] (domain : ι ↪ F) {k A : ℕ} {B : ℝ} (hkA : k ≤ A)
    (hline : ∀ (F' : Type) [Field F'] [Finite F'] [DecidableEq F'] (domain' : ι ↪ F'),
      ReedSolomon.LineExactAgreementBound domain' k A B)
    (f g : ρ → ι → F) :
    ∃ ex : Finset F, ex.card ≤ ⌊B⌋₊ ∧ ∀ s ∉ ex, ∀ (P : ρ → F[X]) (S : Finset ι),
      A ≤ S.card → (∀ u, (P u).degree < k) →
      (∀ u, ∀ x ∈ S, (P u).eval (domain x) = (1 - s) * f u x + s * g u x) →
      ∃ P₀ P₁ : ρ → F[X], (∀ u, (P₀ u).degree < k) ∧ (∀ u, (P₁ u).degree < k) ∧
        (∀ u, P u = (1 - C s) * P₀ u + C s * P₁ u) ∧
        ∀ u, ∀ x ∈ S, (P₀ u).eval (domain x) = f u x ∧ (P₁ u).eval (domain x) = g u x := by
  classical
  obtain ⟨F', _, _, _, b, hb⟩ := exists_finite_ext_linearIndependent F ρ
  exact exists_pair_of_lineExact_ext hb domain hkA (hline _ _) f g

end
end LeanPcs.Protocol.Whir
