-- Ported from b928045d:formal/legacy/Kc3/RoundTwo.lean: leanVM module style, imports renamed to `Base.*`,
-- declarations unchanged. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- The second challenge, in the style of `formal/QuotientSecurity/RoundTwo.lean` and `Degrees.lean` (adapted from
-- leanVM, branch PCS-openings-aggregation, commit 651453c6).
module

public import Base.Kc3.Cells
public import Mathlib

@[expose] public section

/-!
# The second challenge

If the second message is not consistent with the first, the identity, a nonzero polynomial of degree at most
`4 n − 1`, vanishes at fewer than `D2 = 4 n` points `t` (`card_round2_le`). The degrees: the cells' polynomials
below `n` (row polynomials below `n / 4`), `d`, `d'` below `n`, `q` and `x h` at most `2 n`, `Z g` at most
`3 n − 2`; so `X Z q` at most `3 n + 1`, `d d' P` at most `4 n − 2`, `X R` at most `3 n − 1`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Kc3

open QuotientSecurity QuotientSecurity.Params

variable {F : Type*} [Field F] [DecidableEq F] [CharP F 2] (P : Params F)

namespace Params

theorem natDegree_digit_le (j : Fin 4) : (digit j : F[X]).natDegree ≤ 3 := by
  fin_cases j <;> simp only [digit, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
    Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;> compute_degree <;> norm_num

theorem natDegree_rowPoly : (rowPoly : F[X]).natDegree = 4 := by
  unfold rowPoly; compute_degree!

/-- The cells' polynomials are below `n`. -/
theorem natDegree_cellPoly_le (g : P.Msg₁) (c : Fin 4) :
    (P.cellPoly g.1 c).natDegree ≤ P.nCells - 1 := by
  rw [P.nCells_eq]
  have hN := P.card_T_pos
  unfold cellPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine (natDegree_mul_le_of_le (m := 3) (n := 4 * (P.T.card - 1)) ?_ ?_).trans (by omega)
  · rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact natDegree_digit_le j
  · rw [natDegree_comp, natDegree_rowPoly]
    have := g.2 j
    have : (g.1 j).natDegree ≤ P.T.card - 1 := by omega
    calc (g.1 j).natDegree * 4 ≤ (P.T.card - 1) * 4 := Nat.mul_le_mul_right _ this
      _ = 4 * (P.T.card - 1) := by ring

theorem natDegree_prod_sub_C_le {ι : Type*} (s : Finset ι) (a : ι → F) :
    (∏ i ∈ s, (X - C (a i))).natDegree ≤ s.card := by
  refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun i _ => natDegree_X_sub_C (a i)]
  simp

theorem natDegree_pinPoly_le (stmt : Stmt F) : (P.pinPoly stmt).natDegree ≤ 10 := by
  by_cases h : P.pinPoly stmt = 0
  · rw [h, natDegree_zero]; omega
  · have hd := Lagrange.degree_interpolate_lt (s := (univ : Finset (Fin pinCount))) (v := P.pinPt) stmt
      P.pinPt_injective.injOn
    rw [Finset.card_univ, Fintype.card_fin] at hd
    have := (natDegree_lt_iff_degree_lt h).mpr hd
    have h11 : pinCount = 11 := rfl
    omega

variable [Fintype F]

end Params

end Kc3

end
