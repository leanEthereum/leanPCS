-- Ported from b928045d:formal/legacy/QuotientSecurity/Tables.lean: leanVM module style, imports renamed to `Base.*`,
-- declarations unchanged. Its origin, as the legacy header gave it:
-- Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
-- file formal/quotient/QuotientSecurity/Tables.lean. MIT OR Apache-2.0; see AGENTS.md.
module

public import Base.QuotientSecurity.Cantor
public import Base.QuotientSecurity.Protocol

@[expose] public section

/-!
# The four claims, on tables

The verifier's claims are multilinear evaluations of committed tables. This file states each
claim on its table, at the point and with the value the verifier computes, and proves it
equivalent to the statement about polynomials that `Params.Accepts` makes. The tables' entries
are in the large field, which covers tables over the small one.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace QuotientSecurity

variable {F : Type*} [Field F] [CharP F 2]

/-- The two coordinates of the extension: with `y₀ = Y / (1 + Y)` and `y₁ = Y^2 / (1 + Y^2)`,
four values enter as `(1, Y, Y^2, Y^3)` over `(1 + Y)(1 + Y^2)`. -/
theorem limbs_combine {Y : F} (hY : 1 + Y ≠ 0) (hY2 : 1 + Y ^ 2 ≠ 0) (a b c d : F) :
    (1 + Y ^ 2 / (1 + Y ^ 2)) * ((1 + Y / (1 + Y)) * a + Y / (1 + Y) * b)
        + Y ^ 2 / (1 + Y ^ 2) * ((1 + Y / (1 + Y)) * c + Y / (1 + Y) * d)
      = (a + Y * b + Y ^ 2 * c + Y ^ 3 * d) / ((1 + Y) * (1 + Y ^ 2)) := by
  have h0 : 1 + Y / (1 + Y) = 1 / (1 + Y) := by
    rw [eq_div_iff hY, add_mul, one_mul, div_mul_cancel₀ _ hY, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  have h1 : 1 + Y ^ 2 / (1 + Y ^ 2) = 1 / (1 + Y ^ 2) := by
    rw [eq_div_iff hY2, add_mul, one_mul, div_mul_cancel₀ _ hY2, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  rw [h0, h1]
  field_simp
  ring

/-! ## The wiring claim -/

/-! ## The witness claim -/

/-! ## The quotient table -/

/-! ## The claim at the fixed point -/

/-! ## Degrees -/

theorem natDegree_digitPoly_le (k : ℕ) : (digitPoly k : F[X]).natDegree ≤ 2 ^ k := by
  induction k with
  | zero => simp [digitPoly]
  | succ k ih =>
    refine natDegree_comp_le.trans ?_
    have h2 : (X ^ 2 + X : F[X]).natDegree ≤ 2 := by compute_degree
    calc (X ^ 2 + X : F[X]).natDegree * (digitPoly k : F[X]).natDegree ≤ 2 * 2 ^ k :=
          Nat.mul_le_mul h2 ih
      _ = 2 ^ (k + 1) := by ring

theorem sum_two_pow_fin (m : ℕ) : ∑ k : Fin m, 2 ^ (k : ℕ) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- Strictly below `2^m`, in fact. -/
theorem natDegree_tablePoly_lt {m : ℕ} (c : (Fin m → Bool) → F) :
    (tablePoly c).natDegree < 2 ^ m := by
  have hpos : 0 < 2 ^ m := by positivity
  refine lt_of_le_of_lt (b := 2 ^ m - 1) ?_ (by omega)
  unfold tablePoly
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (Nat.le_sub_one_of_lt (sum_two_pow_fin m))
  split_ifs
  · exact natDegree_digitPoly_le _
  · simp

/-- A monic polynomial with as many distinct roots as its degree is the product over them. -/
theorem eq_prod_of_monic_of_roots {ι : Type*} [Fintype ι] {p : F[X]} (hmon : p.Monic)
    (hdeg : p.natDegree = Fintype.card ι) {f : ι → F} (hf : Function.Injective f)
    (hroot : ∀ i, p.eval (f i) = 0) : p = ∏ i, (X - C (f i)) := by
  have hqmon : (∏ i, (X - C (f i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hqdeg : (∏ i, (X - C (f i))).natDegree = Fintype.card ι := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  rw [← sub_eq_zero]
  by_contra hne
  have hlt : (p - ∏ i, (X - C (f i))).natDegree < Fintype.card ι := by
    have hdd : p.degree = (∏ i, (X - C (f i))).degree := by
      rw [degree_eq_natDegree hmon.ne_zero, degree_eq_natDegree hqmon.ne_zero, hdeg, hqdeg]
    have hlc : p.leadingCoeff = (∏ i, (X - C (f i))).leadingCoeff := by
      rw [hmon.leadingCoeff, hqmon.leadingCoeff]
    have := degree_sub_lt_left hdd hmon.ne_zero hlc
    rw [degree_eq_natDegree hmon.ne_zero, hdeg] at this
    exact (natDegree_lt_iff_degree_lt hne).mpr this
  refine hne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf (fun i => ?_) hlt)
  rw [eval_sub, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), sub_zero]
  exact hroot i

end QuotientSecurity

end
