-- Copied from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch `mumbai`, commit
-- 6175f1a07f0dc33bd3d640de0063d1006143ee91, files `lean_vm/LeanVM/Protocol/ToCompPoly/Fingerprint.lean`,
-- `ToArkLib/GrandProductPoly.lean` and `Fingerprint.lean` (as vendored in b928045d:formal/legacy/leanervm), concatenated,
-- in the namespace `LeanVM.Protocol.Eq4`: leanVM `3f48028f`'s files of those names state a linear fingerprint on
-- sixteen weights, while π1's bus fingerprints a tuple by the equality kernel at `α ∈ E⁴` (the legacy `Heap.Bus`).
-- MIT OR Apache-2.0. Copyright (c) 2026 leanerVM Contributors; derived-source notice: Copyright (c) 2026 Leanth
-- Contributors (Verified-zkEVM/leanth 23929f8c, `Leanth/ProofSystem/Logup.lean`).
module

public import LeanVM.Protocol.ToCompPoly.Multilinear
public import LeanVM.Protocol.FieldOracle
public import Common.FieldLaws
public import ToMathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.Equiv
public import VCVio.OracleComp.Constructions.SampleableType.Measure

-- From leanerVM `mumbai` 6175f1a0, `lean_vm/LeanVM/Protocol/ToCompPoly/Fingerprint.lean`.

/-!
# Multilinear fingerprints

Candidate for CompPoly: the symbolic multilinear extension of a hypercube value table,
with coordinate `j` reading the low-order bit `j`. Evaluation agrees with CompPoly's
mixed-ring evaluator. No base/extension-field protocol assembly is defined here.

Derived from Verified-zkEVM/leanth at 23929f8c922cd4461ab22dbfaa6520f3ad23a3b2,
by Aristotle (Harmonic), Stefano Rocca and Elias Judin,
`Leanth/ProofSystem/Logup.lean:275-444`: `fingerprintPoly`, `eval_fingerprintPoly`,
`fingerprintPoly_injective`, and `totalDegree_fingerprintPoly`. The original notice above
is retained for this derived algebra. No logarithmic derivative or
characteristic-versus-multiplicity assumption enters this module.

The fingerprint has `n` variables. The grand-product challenge is a separate polynomial
variable over this coefficient ring, so it cannot be confused with a fingerprint coordinate.
-/

namespace LeanVM.Protocol.Eq4

open CompPoly CMlPolynomialEval

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- The symbolic multilinear extension of a tuple, with little-endian Boolean indexing. -/
noncomputable def fingerprintPoly (t : CMlPolynomialEval R n) : MvPolynomial (Fin n) R :=
  ∑ i : Fin (2 ^ n), MvPolynomial.C t[i] *
    ∏ j : Fin n, if i.val.testBit j.val then MvPolynomial.X j else 1 - MvPolynomial.X j

/-- Symbolic evaluation agrees with the actual CompPoly mixed-ring multilinear evaluator. -/
theorem eval₂_fingerprintPoly (t : CMlPolynomialEval R n) (φ : R →+* S)
    (z : Vector S n) :
    MvPolynomial.eval₂ φ (fun j ↦ z[j]) (fingerprintPoly t) = eval₂Mle t φ z := by
  rw [eval₂Mle, evalMle_eq_sum]
  simp [fingerprintPoly, CMlPolynomialEval.map, lagrangeBasis_getElem_nat, apply_ite]

/-- Boolean evaluation reads the corresponding input coordinate, in every characteristic. -/
theorem eval_fingerprintPoly_boolVec (t : CMlPolynomialEval R n) (i : Fin (2 ^ n)) :
    MvPolynomial.eval (fun j ↦ (boolVec i : Vector R n)[j]) (fingerprintPoly t) = t[i] := by
  have h := eval₂_fingerprintPoly t (RingHom.id R) (boolVec i)
  simpa [eval₂Mle, CMlPolynomialEval.map, evalMle_boolVec] using h

/-- Distinct tuples give distinct symbolic fingerprints; no field hypothesis is needed. -/
theorem fingerprintPoly_injective :
    Function.Injective (fingerprintPoly (R := R) (n := n)) := by
  intro t u h
  apply Vector.ext
  intro i hi
  have ht := eval_fingerprintPoly_boolVec t ⟨i, hi⟩
  have hu := eval_fingerprintPoly_boolVec u ⟨i, hi⟩
  rw [h] at ht
  simpa only [Fin.getElem_fin] using ht.symm.trans hu

/-- Each Boolean basis factor has degree at most one, so the total degree is at most `n`. -/
theorem totalDegree_fingerprintPoly (t : CMlPolynomialEval R n) :
    (fingerprintPoly t).totalDegree ≤ n := by
  classical
  nontriviality R using (Subsingleton.elim (fingerprintPoly t) 0)
  unfold fingerprintPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun i _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro j _
      split
      · simp
      · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
        simp
    _ = n := by simp

/-- Coefficient mapping commutes with fingerprints, including noninjective maps. -/
theorem map_fingerprintPoly (t : CMlPolynomialEval R n) (φ : R →+* S) :
    MvPolynomial.map φ (fingerprintPoly t) =
      fingerprintPoly (CMlPolynomialEval.map φ t) := by
  classical
  simp [fingerprintPoly, CMlPolynomialEval.map, apply_ite]

/-- Reflecting inequality after a coefficient map needs the map's injectivity. -/
theorem mapped_fingerprint_ne {R S : Type*} [Semiring R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ)
    {t u : CMlPolynomialEval R n} (htu : t ≠ u) :
    fingerprintPoly (CMlPolynomialEval.map φ t) ≠
      fingerprintPoly (CMlPolynomialEval.map φ u) := by
  exact fun h ↦ htu ((Vector.map_inj_right fun _ _ h ↦ hφ h).mp
    (fingerprintPoly_injective h))

/-- A grand-product factor with a distinct formal challenge at `none`; the fingerprint
coordinates occupy `some j`. -/
noncomputable def fingerprintFactorPoly (t : CMlPolynomialEval R n) :
    MvPolynomial (Option (Fin n)) R :=
  MvPolynomial.X none - MvPolynomial.rename some (fingerprintPoly t)

/-- The extra formal variable evaluates to the grand-product challenge. -/
theorem eval₂_fingerprintFactorPoly (t : CMlPolynomialEval R n) (φ : R →+* S)
    (z : Vector S n) (β : S) :
    MvPolynomial.eval₂ φ (fun i ↦ i.elim β (fun j ↦ z[j])) (fingerprintFactorPoly t) =
      β - eval₂Mle t φ z := by
  rw [fingerprintFactorPoly, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_rename]
  exact congrArg (β - ·) (eval₂_fingerprintPoly t φ z)

/-- Adding the separate grand-product challenge gives joint degree at most `max 1 n`, not
`n + 1`. -/
theorem totalDegree_fingerprintFactorPoly (t : CMlPolynomialEval R n) :
    (fingerprintFactorPoly t).totalDegree ≤ max 1 n := by
  classical
  nontriviality R using (Subsingleton.elim (fingerprintFactorPoly t) 0)
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  apply max_le_max
  · simp
  · exact (MvPolynomial.totalDegree_rename_le some (fingerprintPoly t)).trans
      (totalDegree_fingerprintPoly t)

end
end LeanVM.Protocol.Eq4

-- From leanerVM `mumbai` 6175f1a0, `lean_vm/LeanVM/Protocol/ToArkLib/GrandProductPoly.lean`.

/-!
# Grand products of multilinear fingerprints

A tuple is a table on `n` variables, and its fingerprint is the symbolic multilinear extension
`fingerprintPoly` (`LeanVM.Protocol.ToCompPoly.Fingerprint`). The grand product of a multiset
`M` of tuples is `grandProductPoly M = Π_{t ∈ M} (X − fingerprint(t))`, a polynomial in the `n`
fingerprint variables and one more, `X`, indexed by `none`.

* Over an integral domain the polynomial determines the multiset, multiplicities included
  (`grandProductPoly_injective`): read as a polynomial in `X` over the fingerprint variables, it
  is monic and its roots are the fingerprints, and fingerprints determine their tuples. No bound
  relates the characteristic to the multiset's size.
* Each factor has total degree at most `max 1 n`, so two different multisets of at most `cap`
  tuples differ by a nonzero polynomial of degree at most `max 1 n · cap`, which vanishes at no
  more than `max 1 n · cap · |F|ⁿ` of the `|F|ⁿ⁺¹` points over a finite field `F`
  (`card_grandProduct_collision_le`, by ArkLib's counting Schwartz-Zippel). The multisets are
  fixed before the point.

The fingerprint is derived from leanth PR 16, revision
`23929f8c922cd4461ab22dbfaa6520f3ad23a3b2`, as attributed in `ToCompPoly/Fingerprint.lean`; the
product argument is new and uses Mathlib's `Polynomial.roots_multiset_prod_X_sub_C`. Requested
upstream as [ArkLib #901](https://github.com/Verified-zkEVM/ArkLib/issues/901).
-/

namespace LeanVM.Protocol.Eq4

open CompPoly CMlPolynomialEval

@[expose] public section

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The product in a separate univariate challenge over the fingerprint coefficient ring. -/
noncomputable def grandProductUnivariate (M : Multiset (CMlPolynomialEval R n)) :
    Polynomial (MvPolynomial (Fin n) R) :=
  (M.map fun t ↦ Polynomial.X - Polynomial.C (fingerprintPoly t)).prod

/-- The same grand product with the product and fingerprint challenges as separate variables. -/
noncomputable def grandProductPoly (M : Multiset (CMlPolynomialEval R n)) :
    MvPolynomial (Option (Fin n)) R :=
  (M.map fingerprintFactorPoly).prod

/-- The product of the fingerprints of a multiset of tuples, in the fingerprint variables of the
joint ones: a factor that involves no `X`. -/
noncomputable def fingerprintProdPoly (U : Multiset (CMlPolynomialEval R n)) :
    MvPolynomial (Option (Fin n)) R :=
  (U.map fun u ↦ MvPolynomial.rename some (fingerprintPoly u)).prod

/-- A grand product times a product of fingerprints: a bus side whose padding leaves are the
fingerprints of `U` (`doc/leanvm`, Proposition `prop:pad`). -/
noncomputable def paddedProductPoly (U M : Multiset (CMlPolynomialEval R n)) :
    MvPolynomial (Option (Fin n)) R :=
  fingerprintProdPoly U * grandProductPoly M

/-- Renaming by `some` lands in the constant coefficients of the polynomial in the variable
`none`. -/
private theorem optionEquivLeft_rename_some {R σ : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) :
    MvPolynomial.optionEquivLeft R σ (MvPolynomial.rename some p) =
      Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The joint-variable and univariate representations agree through the standard equivalence. -/
theorem optionEquivLeft_grandProductPoly (M : Multiset (CMlPolynomialEval R n)) :
    MvPolynomial.optionEquivLeft R (Fin n) (grandProductPoly M) =
      grandProductUnivariate M := by
  simp [grandProductPoly, grandProductUnivariate, map_multiset_prod,
    Multiset.map_map, Function.comp_def, fingerprintFactorPoly,
    optionEquivLeft_rename_some]

/-- Evaluation of the symbolic grand product is the actual product of fingerprint factors. -/
theorem eval₂_grandProductPoly {S : Type*} [CommRing S]
    (M : Multiset (CMlPolynomialEval R n)) (φ : R →+* S) (z : Vector S n) (β : S) :
    MvPolynomial.eval₂ φ (fun i ↦ i.elim β (fun j ↦ z[j])) (grandProductPoly M) =
      (M.map fun t ↦ β - eval₂Mle t φ z).prod := by
  change MvPolynomial.eval₂Hom φ (fun i ↦ i.elim β (fun j ↦ z[j]))
    (grandProductPoly M) = _
  simp only [grandProductPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
    MvPolynomial.coe_eval₂Hom, eval₂_fingerprintFactorPoly]

/-- Evaluation of the product of fingerprints is the product of the extensions. -/
theorem eval₂_fingerprintProdPoly {S : Type*} [CommRing S]
    (U : Multiset (CMlPolynomialEval R n)) (φ : R →+* S) (z : Vector S n) (β : S) :
    MvPolynomial.eval₂ φ (fun i ↦ i.elim β (fun j ↦ z[j])) (fingerprintProdPoly U) =
      (U.map fun u ↦ eval₂Mle u φ z).prod := by
  change MvPolynomial.eval₂Hom φ (fun i ↦ i.elim β (fun j ↦ z[j])) (fingerprintProdPoly U) = _
  simp only [fingerprintProdPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun u _ ↦ eval₂_fingerprintPoly u φ z)

/-- Products of fingerprints commute with coefficient maps. -/
theorem map_fingerprintProdPoly {S : Type*} [CommRing S]
    (φ : R →+* S) (U : Multiset (CMlPolynomialEval R n)) :
    MvPolynomial.map φ (fingerprintProdPoly U) =
      fingerprintProdPoly (U.map (CMlPolynomialEval.map φ)) := by
  simp [fingerprintProdPoly, map_multiset_prod, Multiset.map_map, MvPolynomial.map_rename,
    map_fingerprintPoly]

/-- Grand products commute with coefficient maps, including noninjective maps. -/
theorem map_grandProductPoly {S : Type*} [CommRing S]
    (φ : R →+* S) (M : Multiset (CMlPolynomialEval R n)) :
    MvPolynomial.map φ (grandProductPoly M) =
      grandProductPoly (M.map (CMlPolynomialEval.map φ)) := by
  simp [grandProductPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
    fingerprintFactorPoly, MvPolynomial.map_rename, map_fingerprintPoly]

/-- An injective coefficient embedding preserves the complete multiset of tuples. -/
theorem map_tupleMultiset_injective {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (hφ : Function.Injective φ) :
    Function.Injective (Multiset.map (CMlPolynomialEval.map (n := n) φ)) := by
  exact Multiset.map_injective fun _ _ h ↦
    (Vector.map_inj_right fun _ _ h ↦ hφ h).mp h

/-- Every tuple contributes at most `max 1 n` to the joint total degree. -/
theorem totalDegree_grandProductPoly (M : Multiset (CMlPolynomialEval R n)) :
    (grandProductPoly M).totalDegree ≤ max 1 n * M.card := by
  refine (MvPolynomial.totalDegree_multiset_prod _).trans ?_
  simp only [Multiset.map_map, Function.comp_def]
  simpa [Nat.mul_comm] using
    (Multiset.sum_le_card_nsmul
      (M.map fun t ↦ (fingerprintFactorPoly t).totalDegree) (max 1 n)
      (by simpa using fun t (_ : t ∈ M) ↦ totalDegree_fingerprintFactorPoly t))

/-- A product of `|U|` fingerprints has total degree at most `n·|U|`. -/
theorem totalDegree_fingerprintProdPoly (U : Multiset (CMlPolynomialEval R n)) :
    (fingerprintProdPoly U).totalDegree ≤ n * U.card := by
  refine (MvPolynomial.totalDegree_multiset_prod _).trans ?_
  simp only [Multiset.map_map, Function.comp_def]
  simpa [Nat.mul_comm] using
    (Multiset.sum_le_card_nsmul
      (U.map fun u ↦ (MvPolynomial.rename some (fingerprintPoly u)).totalDegree) n
      (by simpa using fun u (_ : u ∈ U) ↦
        (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_fingerprintPoly u)))

/-- A padded product has total degree at most `max 1 n` per tuple, padding or not. -/
theorem totalDegree_paddedProductPoly (U M : Multiset (CMlPolynomialEval R n)) :
    (paddedProductPoly U M).totalDegree ≤ max 1 n * (U.card + M.card) := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hU := totalDegree_fingerprintProdPoly U
  have hM := totalDegree_grandProductPoly M
  have : n * U.card ≤ max 1 n * U.card := Nat.mul_le_mul_right _ (le_max_right _ _)
  rw [Nat.mul_add]
  omega

/-- A tuple with a nonzero entry has a nonzero fingerprint. -/
theorem fingerprintPoly_ne_zero {u : CMlPolynomialEval R n} {i : Fin (2 ^ n)} (hu : u[i] ≠ 0) :
    fingerprintPoly u ≠ 0 := by
  intro h
  have := eval_fingerprintPoly_boolVec u i
  rw [h, map_zero] at this
  exact hu this.symm

section Domain

variable [IsDomain R]

/-- The roots are exactly the fingerprints, with their original natural multiplicities. -/
theorem roots_grandProductUnivariate (M : Multiset (CMlPolynomialEval R n)) :
    (grandProductUnivariate M).roots = M.map fingerprintPoly := by
  have h := Polynomial.roots_multiset_prod_X_sub_C (M.map fingerprintPoly)
  simpa only [Multiset.map_map, Function.comp_def, grandProductUnivariate] using h

/-- Symbolic grand products determine tuple multisets in every characteristic. -/
theorem grandProductPoly_injective :
    Function.Injective (grandProductPoly (R := R) (n := n)) := by
  intro M N h
  have hu := congrArg (MvPolynomial.optionEquivLeft R (Fin n)) h
  rw [optionEquivLeft_grandProductPoly, optionEquivLeft_grandProductPoly] at hu
  have hr := congrArg Polynomial.roots hu
  rw [roots_grandProductUnivariate, roots_grandProductUnivariate] at hr
  exact Multiset.map_injective fingerprintPoly_injective hr

/-- Distinct multisets yield a nonzero difference polynomial without a cardinality premise. -/
theorem grandProduct_difference_ne_zero
    {M N : Multiset (CMlPolynomialEval R n)} (h : M ≠ N) :
    grandProductPoly M - grandProductPoly N ≠ 0 := by
  intro hz
  exact h (grandProductPoly_injective (sub_eq_zero.mp hz))

/-- **Padded grand products determine their unpadded tuples** (`doc/leanvm`, Proposition
`prop:pad`): if no padding tuple is zero, equal padded products have equal multisets of tuples,
whatever the padding. As a polynomial in `X`, a padded product is a nonzero constant times the
grand product, so it has the same roots. -/
theorem paddedProductPoly_eq {U V M N : Multiset (CMlPolynomialEval R n)}
    (hU : ∀ u ∈ U, ∃ i : Fin (2 ^ n), u[i] ≠ 0)
    (hV : ∀ v ∈ V, ∃ i : Fin (2 ^ n), v[i] ≠ 0)
    (h : paddedProductPoly U M = paddedProductPoly V N) : M = N := by
  have hc (W : Multiset (CMlPolynomialEval R n)) (hW : ∀ w ∈ W, ∃ i : Fin (2 ^ n), w[i] ≠ 0) :
      MvPolynomial.optionEquivLeft R (Fin n) (fingerprintProdPoly W) =
        Polynomial.C (W.map fingerprintPoly).prod ∧ (W.map fingerprintPoly).prod ≠ 0 := by
    refine ⟨?_, Multiset.prod_ne_zero fun h0 ↦ ?_⟩
    · simp [fingerprintProdPoly, map_multiset_prod, Multiset.map_map, optionEquivLeft_rename_some]
    · obtain ⟨w, hw, h0⟩ := Multiset.mem_map.mp h0
      obtain ⟨i, hi⟩ := hW w hw
      exact fingerprintPoly_ne_zero hi h0
  have hu := congrArg (MvPolynomial.optionEquivLeft R (Fin n)) h
  simp only [paddedProductPoly, map_mul, (hc U hU).1, (hc V hV).1,
    optionEquivLeft_grandProductPoly] at hu
  have hr := congrArg Polynomial.roots hu
  rw [Polynomial.roots_C_mul _ (hc U hU).2, Polynomial.roots_C_mul _ (hc V hV).2,
    roots_grandProductUnivariate, roots_grandProductUnivariate] at hr
  exact Multiset.map_injective fingerprintPoly_injective hr

end Domain

/-- A common cardinality cap bounds the degree of the difference; the cardinalities may differ. -/
theorem totalDegree_grandProduct_difference_le
    (M N : Multiset (CMlPolynomialEval R n)) {cap : ℕ}
    (hM : M.card ≤ cap) (hN : N.card ≤ cap) :
    (grandProductPoly M - grandProductPoly N).totalDegree ≤ max 1 n * cap := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_grandProductPoly M).trans (Nat.mul_le_mul_left _ hM)
  · exact (totalDegree_grandProductPoly N).trans (Nat.mul_le_mul_left _ hN)

section FiniteField

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Two different multisets of at most `cap` tuples have grand products that agree at no more
than `max 1 n · cap · |F|ⁿ` of the `|F|ⁿ⁺¹` points, the bound attained in dimension zero. -/
theorem card_grandProduct_collision_le
    (M N : Multiset (CMlPolynomialEval F n)) (hne : M ≠ N) {cap : ℕ}
    (hM : M.card ≤ cap) (hN : N.card ≤ cap) :
    (Finset.univ.filter fun x : Option (Fin n) → F ↦
      MvPolynomial.eval x (grandProductPoly M) =
        MvPolynomial.eval x (grandProductPoly N)).card ≤
      (max 1 n * cap) * Fintype.card F ^ n := by
  have h := MvPolynomial.card_zeros_le_of_totalDegree_le
    (grandProductPoly M - grandProductPoly N)
    (grandProduct_difference_ne_zero hne)
    (totalDegree_grandProduct_difference_le M N hM hN)
  simpa only [MvPolynomial.eval_sub, sub_eq_zero, Fintype.card_option,
    Fintype.card_fin, Nat.add_sub_cancel] using h

/-- **Proposition `prop:pad`, counting form**: with no zero padding tuple, two sides with
different multisets of tuples and at most `cap` leaves each, padding included, have padded
products that agree at no more than `max 1 n · cap · |F|ⁿ` of the `|F|ⁿ⁺¹` points. -/
theorem card_paddedProduct_collision_le
    {U V M N : Multiset (CMlPolynomialEval F n)} (hU : ∀ u ∈ U, ∃ i : Fin (2 ^ n), u[i] ≠ 0) (hV : ∀ v ∈ V, ∃ i : Fin (2 ^ n), v[i] ≠ 0)
    (hne : M ≠ N) {cap : ℕ} (hM : U.card + M.card ≤ cap) (hN : V.card + N.card ≤ cap) :
    (Finset.univ.filter fun x : Option (Fin n) → F ↦
      MvPolynomial.eval x (paddedProductPoly U M) =
        MvPolynomial.eval x (paddedProductPoly V N)).card ≤
      (max 1 n * cap) * Fintype.card F ^ n := by
  have hd : paddedProductPoly U M - paddedProductPoly V N ≠ 0 :=
    fun hz ↦ hne (paddedProductPoly_eq hU hV (sub_eq_zero.mp hz))
  have hdeg : (paddedProductPoly U M - paddedProductPoly V N).totalDegree ≤ max 1 n * cap :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((totalDegree_paddedProductPoly U M).trans (Nat.mul_le_mul_left _ hM))
      ((totalDegree_paddedProductPoly V N).trans (Nat.mul_le_mul_left _ hN)))
  have h := MvPolynomial.card_zeros_le_of_totalDegree_le _ hd hdeg
  simpa only [MvPolynomial.eval_sub, sub_eq_zero, Fintype.card_option,
    Fintype.card_fin, Nat.add_sub_cancel] using h

end FiniteField

end
end LeanVM.Protocol.Eq4

-- From leanerVM `mumbai` 6175f1a0, `lean_vm/LeanVM/Protocol/Fingerprint.lean`.

/-!
# Fingerprints and the products of the bus

Specification §5.2 (`doc/leanvm/body/05-arithmetization.tex:22-59` at leanVM
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`). A bus tuple is sixteen elements of `K`. The verifier
draws `α ∈ E⁴` and maps a tuple `t` to `π_α(t) = Σ_{i<16} eq(α, i)·t_i` (`fingerprint`), where
`eq(α, i)` is the equality kernel at `α` and the four bits of `i`, low bit first: the tuple read
as a table on four variables and evaluated at `α`. The bit order is the one §5.2 now states
(`:24-26`), the specification's convention for an integer's bits (Annex D,
`d-novel-basis.tex:6`; §8, `08-end-to-end-protocol.tex:9`), and that of the deployed weights (the
prover's `crates/leanvm_core/src/leaf.rs:81-90`, the verifier's `eq_kernel`,
`crates/verifier/src/multilinear.rs:7-19`, at `crates/verifier/src/bus.rs:114`). It then draws
`β ∈ E`, and a side of the bus with the multiset `P` of tuples has the product
`Π_{t ∈ P} (β − π_α(t))` (`sideProduct`).

Over the five formal variables `A_0, …, A_3, X` the product is the polynomial
`Π_P = grandProductPoly P` of `LeanVM.Protocol.ToArkLib.GrandProductPoly`, with coefficients in
`K`; `sideProduct` is its value at `(α, β)` (`sideProduct_eq_eval₂`).

* Lemma 5.2 (`sideProduct_poly_eq_iff`): `Π_P = Π_Q` exactly when `P = Q`, multiplicities
  included. The specification leaves its proof `TODO`; it is unique factorization, carried out
  on the roots of `Π_P` as a polynomial in `X`.
* Theorem 5.1 (`card_sideProduct_collision_le`, `sideProduct_collision`): for `P ≠ Q` of at most
  `N` tuples each, at most `4·N·|E|⁴` of the `|E|⁵` challenges give equal products, so a uniform
  challenge does with probability at most `4·N / |E|`. The `4` is the total degree of a factor
  `β − π_α(t)` in `(α, β)`: `π_α` is multilinear in the four coordinates of `α`, and `β` is a
  separate term of degree one. The bound is nearly attained: a tuple whose fingerprint is
  `α_0 α_1 α_2 α_3` and the zero tuple collide at more than `3·|E|⁴` challenges. The multisets
  are fixed before the challenge is drawn.
* Proposition `prop:pad` (`card_paddedSideProduct_collision_le`): a side whose padding rows add
  leaves `π_α(u)` (`padProduct`) for tuples `u` that are not zero collides with another at no
  more than the same `4·N·|E|⁴` challenges when its tuples `P ≠ Q`, `N` now counting the padding
  leaves too: a padded product is a nonzero polynomial in `α` times `Π_P`, so it still determines
  `P` (`paddedProductPoly_eq`). The padding tuples may be anything else, chosen by the prover.

Written from the specification; the bit order of the weights was then checked against the
deployed verifier.
-/

namespace LeanVM.Protocol.Eq4

open LeanVM.Parameters CompPoly CMlPolynomialEval OracleComp
open scoped ENNReal

@[expose] public section

/-- The fingerprint's weights: `eq(α, i)` for the sixteen coordinates `i`, the bits of `i` low
first. -/
def fingerprintWeights (α : Fin 4 → E) : CMlPolynomialEval E 4 := lagrangeBasis (Vector.ofFn α)

/-- The fingerprint of a bus tuple (§5.2): `π_α(t) = Σ_{i<16} eq(α, i)·t_i`, the weights computed
once. -/
def fingerprint (α : Fin 4 → E) (t : Vector K 16) : E :=
  let w := fingerprintWeights α
  ∑ i : Fin 16, w[i.val] * ofK t[i]

/-- The fingerprint is the extension of the tuple, read as a table on four variables, at `α`. -/
theorem fingerprint_eq_eval₂Mle (α : Fin 4 → E) (t : Vector K 16) :
    fingerprint α t = eval₂Mle (n := 4) t (algebraMap K E) (Vector.ofFn α) := by
  simp only [fingerprint, fingerprintWeights]
  rw [eval₂Mle, evalMle_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [CMlPolynomialEval.map, Fin.getElem_fin, Vector.getElem_map,
    LeanVM.Parameters.algebraMap_apply_eq_ofK]
  exact mul_comm _ _

/-- The product of one side of the bus at the challenges `(α, β)`: `Π_{t ∈ P} (β − π_α(t))`. -/
def sideProduct (α : Fin 4 → E) (β : E) (P : Multiset (Vector K 16)) : E :=
  (P.map fun t ↦ β - fingerprint α t).prod

/-- The product is the value at `(α, β)` of the product polynomial, `A_i ↦ α_i` and `X ↦ β`. -/
theorem sideProduct_eq_eval₂ (α : Fin 4 → E) (β : E) (P : Multiset (Vector K 16)) :
    sideProduct α β P =
      MvPolynomial.eval₂ (algebraMap K E) (fun i ↦ i.elim β α) (grandProductPoly (n := 4) P) := by
  have h := eval₂_grandProductPoly (n := 4) P (algebraMap K E) (Vector.ofFn α) β
  have hpt : (fun i : Option (Fin 4) ↦ i.elim β fun j ↦ (Vector.ofFn α)[j]) =
      fun i ↦ i.elim β α :=
    funext fun i ↦ by cases i <;> simp
  rw [hpt] at h
  rw [h, sideProduct]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun t _ ↦ by rw [fingerprint_eq_eval₂Mle])

/-- The fingerprint of `1 − a + b`, slot by slot, is `1 − π_α(a) + π_α(b)`: the weights sum to
`1`. -/
theorem fingerprint_one_sub_add (α : Fin 4 → E) (a b : Vector K 16) :
    fingerprint α (Vector.ofFn fun i ↦ 1 - a[i] + b[i]) =
      1 - fingerprint α a + fingerprint α b := by
  have hw : ∑ i : Fin 16, (fingerprintWeights α)[i.val] = 1 := by
    have h1 := sumCube_lagrangeBasis (Vector.ofFn α)
    simpa [sumCube, fingerprintWeights] using h1
  have hk (i : Fin 16) : ofK (1 - a[i.val] + b[i.val]) = 1 - ofK a[i.val] + ofK b[i.val] := by
    change algebraMap K E _ = _
    rw [map_add, map_sub, map_one]
    rfl
  simp only [fingerprint, Fin.getElem_fin, Vector.getElem_ofFn]
  simp only [hk, mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, hw]

/-- The product of the fingerprints of a multiset of tuples: a side's padding leaves
(`doc/leanvm`, Proposition `prop:pad`). -/
def padProduct (α : Fin 4 → E) (U : Multiset (Vector K 16)) : E :=
  (U.map (fingerprint α)).prod

/-- The padding product is the value at `α` of the product of the fingerprint polynomials. -/
theorem padProduct_eq_eval₂ (α : Fin 4 → E) (β : E) (U : Multiset (Vector K 16)) :
    padProduct α U =
      MvPolynomial.eval₂ (algebraMap K E) (fun i ↦ i.elim β α) (fingerprintProdPoly (n := 4) U) := by
  have h := eval₂_fingerprintProdPoly (n := 4) U (algebraMap K E) (Vector.ofFn α) β
  have hpt : (fun i : Option (Fin 4) ↦ i.elim β fun j ↦ (Vector.ofFn α)[j]) =
      fun i ↦ i.elim β α :=
    funext fun i ↦ by cases i <;> simp
  rw [hpt] at h
  rw [h, padProduct]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun t _ ↦ by rw [fingerprint_eq_eval₂Mle])

/-- **Lemma 5.2**: the product polynomial determines the multiset of tuples. -/
theorem sideProduct_poly_eq_iff (P Q : Multiset (Vector K 16)) :
    grandProductPoly (n := 4) P = grandProductPoly (n := 4) Q ↔ P = Q :=
  ⟨fun h ↦ grandProductPoly_injective h, congrArg _⟩

/-- The pairs `(α, β)` are the points of the five formal variables: `A_i ↦ α_i`, `X ↦ β`. -/
private def challengeEquiv : (Fin 4 → E) × E ≃ (Option (Fin 4) → E) where
  toFun ab := fun i ↦ i.elim ab.2 ab.1
  invFun x := (fun i ↦ x (some i), x none)
  left_inv _ := rfl
  right_inv x := funext fun i ↦ by cases i <;> rfl

/-- **Theorem 5.1**, counting form: two different multisets of at most `N` tuples each have
equal products at no more than `4·N·|E|⁴` challenges `(α, β)`. -/
theorem card_sideProduct_collision_le {P Q : Multiset (Vector K 16)} (hne : P ≠ Q) {N : ℕ}
    (hP : P.card ≤ N) (hQ : Q.card ≤ N) :
    Nat.card {ab : (Fin 4 → E) × E // sideProduct ab.1 ab.2 P = sideProduct ab.1 ab.2 Q} ≤
      4 * N * Nat.card E ^ 4 := by
  classical
  -- The tuples read in `E`: the polynomials over `E`, their values at the points of `E⁵`.
  let φ := algebraMap K E
  let P' := P.map (CMlPolynomialEval.map (n := 4) φ)
  let Q' := Q.map (CMlPolynomialEval.map (n := 4) φ)
  have hne' : P' ≠ Q' := fun h ↦ hne (map_tupleMultiset_injective φ φ.injective h)
  have hval (ab : (Fin 4 → E) × E) (M : Multiset (Vector K 16)) :
      sideProduct ab.1 ab.2 M = MvPolynomial.eval (challengeEquiv ab)
        (grandProductPoly (M.map (CMlPolynomialEval.map (n := 4) φ))) := by
    rw [sideProduct_eq_eval₂, ← map_grandProductPoly, MvPolynomial.eval_map]
    rfl
  have hcount := card_grandProduct_collision_le P' Q' hne' (cap := N) (by simpa [P'] using hP)
    (by simpa [Q'] using hQ)
  rw [Nat.card_congr (challengeEquiv.subtypeEquiv (q := fun x ↦
      MvPolynomial.eval x (grandProductPoly P') = MvPolynomial.eval x (grandProductPoly Q'))
      fun ab ↦ by rw [hval, hval]),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card]
  exact hcount.trans_eq (by simp)

/-- **Proposition `prop:pad`, counting form**: two sides whose tuples `P ≠ Q` come with padding
leaves the fingerprints of `U` and `V`, none of them a zero tuple, and at most `N` leaves each,
have equal products at no more than `4·N·|E|⁴` challenges `(α, β)`, whatever the padding. -/
theorem card_paddedSideProduct_collision_le {P Q U V : Multiset (Vector K 16)} (hne : P ≠ Q)
    (hU : ∀ u ∈ U, ∃ i : Fin 16, u[i] ≠ 0) (hV : ∀ v ∈ V, ∃ i : Fin 16, v[i] ≠ 0) {N : ℕ}
    (hP : U.card + P.card ≤ N) (hQ : V.card + Q.card ≤ N) :
    Nat.card {ab : (Fin 4 → E) × E // sideProduct ab.1 ab.2 P * padProduct ab.1 U =
      sideProduct ab.1 ab.2 Q * padProduct ab.1 V} ≤ 4 * N * Nat.card E ^ 4 := by
  classical
  let φ := algebraMap K E
  let m := Multiset.map (CMlPolynomialEval.map (n := 4) φ)
  have hne' : m P ≠ m Q := fun h ↦ hne (map_tupleMultiset_injective φ φ.injective h)
  have hnz (W : Multiset (Vector K 16)) (hW : ∀ w ∈ W, ∃ i : Fin 16, w[i] ≠ 0) :
      ∀ w ∈ m W, ∃ i : Fin (2 ^ 4), w[i] ≠ 0 := by
    intro w' hw'
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hw'
    obtain ⟨i, hi⟩ := hW w hw
    refine ⟨i, ?_⟩
    simp only [CMlPolynomialEval.map, Fin.getElem_fin, Vector.getElem_map]
    exact fun h0 ↦ hi (φ.injective (h0.trans (map_zero φ).symm))
  have hval (ab : (Fin 4 → E) × E) (M W : Multiset (Vector K 16)) :
      sideProduct ab.1 ab.2 M * padProduct ab.1 W =
        MvPolynomial.eval (challengeEquiv ab) (paddedProductPoly (m W) (m M)) := by
    rw [sideProduct_eq_eval₂ _ ab.2, padProduct_eq_eval₂ _ ab.2, paddedProductPoly,
      MvPolynomial.eval_mul, ← map_grandProductPoly, ← map_fingerprintProdPoly,
      MvPolynomial.eval_map, MvPolynomial.eval_map, mul_comm]
    rfl
  have hcount := card_paddedProduct_collision_le (hnz U hU) (hnz V hV) hne' (cap := N)
    (by simpa [m] using hP) (by simpa [m] using hQ)
  rw [Nat.card_congr (challengeEquiv.subtypeEquiv (q := fun x ↦
      MvPolynomial.eval x (paddedProductPoly (m U) (m P)) =
        MvPolynomial.eval x (paddedProductPoly (m V) (m Q)))
      fun ab ↦ by rw [hval, hval]),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card]
  exact hcount.trans_eq (by simp)

/-- **Theorem 5.1**: two different multisets of at most `N` tuples each have equal products at
a uniform challenge `(α, β)` with probability at most `4·N / |E|`. -/
theorem sideProduct_collision {P Q : Multiset (Vector K 16)} (hne : P ≠ Q) {N : ℕ}
    (hP : P.card ≤ N) (hQ : Q.card ≤ N) :
    Pr{let ab ← $ᵗ ((Fin 4 → E) × E)}[sideProduct ab.1 ab.2 P = sideProduct ab.1 ab.2 Q] ≤
      (4 * N : ℕ) / (Fintype.card E : ℝ≥0∞) := by
  classical
  have hcard : Fintype.card ((Fin 4 → E) × E) = Fintype.card E * Fintype.card E ^ 4 := by
    simp [mul_comm]
  have hdiv : ((4 * N : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) =
      ((4 * N * Fintype.card E ^ 4 : ℕ) : ℝ≥0∞) / (Fintype.card ((Fin 4 → E) × E) : ℝ≥0∞) := by
    rw [hcard, Nat.cast_mul (4 * N), Nat.cast_mul (Fintype.card E),
      ENNReal.mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero))
        (ENNReal.natCast_ne_top _)]
  rw [hdiv, SampleableType.prEvent_uniformSample_le_div_iff, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact card_sideProduct_collision_le hne hP hQ

end
end LeanVM.Protocol.Eq4

/-- info: 'LeanVM.Protocol.Eq4.card_sideProduct_collision_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Protocol.Eq4.card_sideProduct_collision_le

/-- info: 'LeanVM.Protocol.Eq4.sideProduct_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Protocol.Eq4.sideProduct_collision
