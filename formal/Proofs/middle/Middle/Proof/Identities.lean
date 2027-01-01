module

public import Middle.Proof.Parts.Identities
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Field

/-!
# The identities at `t` and the poles

A nonzero polynomial over a finite field has at most its degree of roots (`card_roots_le'`). The batch
`Σ_i η^i I_i(t)` is a polynomial in `η` that is not zero where the nonzero `I_i` is not zero, so the pairs `(t, η)`
are counted one `t` at a time (**`identitiesSound`**).
-/

@[expose] public section

namespace Middle.Proof

open Finset Polynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A nonzero polynomial over a finite field has at most its degree of roots. -/
theorem card_roots_le' {p : F[X]} (hp : p ≠ 0) : (univ.filter fun x : F ↦ p.eval x = 0).card ≤ p.natDegree :=
  (card_le_card fun x hx ↦ by
    simp only [mem_filter, mem_univ, true_and] at hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx)).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' p))

/-- The batch at `t` as a polynomial in `η`. -/
noncomputable def batchAt (I : ℕ → F[X]) (n : ℕ) (t : F) : F[X] := ∑ i ∈ range n, C ((I i).eval t) * X ^ i

/-- **The identities at `t`.** -/
theorem identitiesSound (F : Type) [Field F] [Fintype F] [DecidableEq F] : Middle.Statement.IdentitiesSound F := by
  intro I n d hdeg ⟨i, hi, hne⟩
  have hcard : (univ.filter fun te : F × F ↦ ∑ j ∈ range n, te.2 ^ j * (I j).eval te.1 = 0).card =
      ∑ t : F, (univ.filter fun η : F ↦ (batchAt I n t).eval η = 0).card := by
    simp only [card_filter, Fintype.sum_prod_type, batchAt, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp only [mul_comm]
  rw [hcard]
  calc ∑ t : F, (univ.filter fun η : F ↦ (batchAt I n t).eval η = 0).card
      ≤ ∑ t : F, ((if (I i).eval t = 0 then Fintype.card F else 0) + (n - 1)) := by
        refine sum_le_sum fun t _ ↦ ?_
        split_ifs with ht
        · exact (card_le_univ _).trans (by omega)
        · have hb : batchAt I n t ≠ 0 := fun h0 ↦ by
            have hc := congrArg (fun q : F[X] ↦ q.coeff i) h0
            simp only [batchAt, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
            rw [sum_eq_single_of_mem i (mem_range.mpr hi) fun j _ hj ↦ by simp [Ne.symm hj]] at hc
            simp only [↓reduceIte] at hc
            exact ht hc
          exact (card_roots_le' hb).trans (natDegree_sum_le_of_forall_le _ _ fun j hj ↦
            (natDegree_C_mul_X_pow_le _ _).trans (by simp only [mem_range] at hj; omega))
    _ = (univ.filter fun t : F ↦ (I i).eval t = 0).card * Fintype.card F + (n - 1) * Fintype.card F := by
        rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, sum_const, smul_eq_mul, card_univ, mul_comm (n - 1)]
    _ ≤ d * Fintype.card F + (n - 1) * Fintype.card F :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ((card_roots_le' hne).trans (hdeg i hi))) _
    _ = (d + n - 1) * Fintype.card F := by
        rw [← add_mul, Nat.add_sub_assoc (by omega)]

/-! ## The poles -/

/-- The cleared numerator `Σ_(q ∈ P) R_q Π_(q' ∈ P, q' ≠ q) (X + q')` of `Σ_(q ∈ P) R_q / (X + q)`. -/
noncomputable def poleNum (P : Finset F) (R : F → F) : F[X] := ∑ q ∈ P, C (R q) * ∏ q' ∈ P.erase q, (X + C q')

omit [Fintype F] in
theorem eval_poleNum (P : Finset F) (R : F → F) {α : F} (hα : ∀ q ∈ P, α + q ≠ 0) :
    (poleNum P R).eval α = (∏ q ∈ P, (α + q)) * ∑ q ∈ P, R q / (α + q) := by
  simp only [poleNum, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X, mul_sum]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [← mul_prod_erase P (fun q' ↦ α + q') hq]
  field_simp [hα q hq]

omit [Fintype F] in
theorem eval_poleNum_neg (P : Finset F) (R : F → F) {q : F} (hq : q ∈ P) :
    (poleNum P R).eval (-q) = R q * ∏ q' ∈ P.erase q, (-q + q') := by
  simp only [poleNum, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
  refine (sum_eq_single_of_mem q hq fun q' hq' hne ↦ ?_)
  rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, hq⟩) (neg_add_cancel q), mul_zero]

omit [Fintype F] in
theorem natDegree_poleNum_le (P : Finset F) (R : F → F) : (poleNum P R).natDegree ≤ P.card - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun q hq ↦ (natDegree_C_mul_le _ _).trans (by
    refine (natDegree_prod_le _ _).trans ((sum_le_sum fun q' _ ↦ (natDegree_X_add_C q').le).trans ?_)
    rw [sum_const, card_erase_of_mem hq, smul_eq_mul, mul_one])

/-- **The poles.** -/
theorem poleSound (F : Type) [Field F] [Fintype F] [DecidableEq F] : Middle.Statement.PoleSound F := by
  intro ι _ S p r ⟨q0, hq0⟩
  set P := S.image p
  set R : F → F := fun q ↦ ∑ k ∈ S with p k = q, r k
  have hq0P : q0 ∈ P := by
    by_contra h
    refine hq0 (sum_eq_zero fun k hk ↦ absurd ?_ h)
    simp only [mem_filter] at hk
    exact hk.2 ▸ mem_image_of_mem p hk.1
  have hN : poleNum P R ≠ 0 := fun h0 ↦ by
    have he := eval_poleNum_neg P R hq0P
    rw [h0, eval_zero] at he
    refine (mul_ne_zero hq0 (prod_ne_zero_iff.mpr fun q' hq' ↦ ?_)) he.symm
    rw [Ne, neg_add_eq_zero]
    exact fun h ↦ (mem_erase.mp hq').1 h.symm
  have hsub : (univ.filter fun α : F ↦ (∃ k ∈ S, α + p k = 0) ∨ ∑ k ∈ S, r k / (α + p k) = 0) ⊆
      P.image (fun q ↦ -q) ∪ univ.filter fun α : F ↦ (poleNum P R).eval α = 0 := by
    intro α hα
    simp only [mem_filter, mem_univ, true_and] at hα
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
    by_cases hpole : ∃ k ∈ S, α + p k = 0
    · obtain ⟨k, hk, hz⟩ := hpole
      exact Or.inl ⟨p k, mem_image_of_mem p hk, (eq_neg_of_add_eq_zero_left hz).symm⟩
    · have hα' : ∀ q ∈ P, α + q ≠ 0 := fun q hq h ↦ by
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
        exact hpole ⟨k, hk, h⟩
      refine Or.inr ?_
      rw [eval_poleNum P R hα']
      have hsum : ∑ q ∈ P, R q / (α + q) = ∑ k ∈ S, r k / (α + p k) := by
        rw [← sum_fiberwise_of_maps_to (g := p) (t := P) fun k hk ↦ mem_image_of_mem p hk]
        simp only [R, sum_div]
        exact sum_congr rfl fun q _ ↦ sum_congr rfl fun k hk ↦ by rw [(mem_filter.mp hk).2]
      rw [hsum, hα.resolve_left hpole, mul_zero]
  have hP : 0 < P.card := card_pos.mpr ⟨q0, hq0P⟩
  calc _ ≤ (P.image fun q ↦ -q).card + (univ.filter fun α : F ↦ (poleNum P R).eval α = 0).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ P.card + (P.card - 1) :=
        Nat.add_le_add card_image_le ((card_roots_le' hN).trans (natDegree_poleNum_le P R))
    _ = 2 * P.card - 1 := by omega

/-! ## The `ρ` batch -/

/-- **The `ρ` batch.** -/
theorem rhoSound (F : Type) [Field F] [Fintype F] [DecidableEq F] : Middle.Statement.RhoSound F := by
  intro e ⟨i, hi, hne⟩
  have hp : ∑ j ∈ range 5, C (e j) * X ^ j ≠ (0 : F[X]) := fun h0 ↦ by
    have hc := congrArg (fun q : F[X] ↦ q.coeff i) h0
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [sum_eq_single_of_mem i (mem_range.mpr hi) fun j _ hj ↦ by simp [Ne.symm hj]] at hc
    simp only [↓reduceIte] at hc
    exact hne hc
  refine (card_le_card fun ρ hρ ↦ ?_).trans ((card_roots_le' hp).trans (natDegree_sum_le_of_forall_le _ _
    fun j hj ↦ (natDegree_C_mul_X_pow_le _ _).trans (by simp only [mem_range] at hj; omega)))
  simp only [mem_filter, mem_univ, true_and] at hρ ⊢
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [← hρ]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

end Middle.Proof

end
