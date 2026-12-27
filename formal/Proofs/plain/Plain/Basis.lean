-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from `Proofs/membership/Membership/F0/Basis.lean`
-- (membership's half domain at `2^22` rows), at `2^23` rows.
module

public import Spec.Membership.Half
public import Membership.F0.Basis
public import Membership.F1.Cantor
public import LeanPcs.Common.FieldLaws
public import Base.Ntt.Basis

/-!
# v5p's half domain at `2^23` rows: the labels, the rows and cells by number

Membership's `F0.Basis` at `2^23` rows (`2^25` cells): on the statement's Cantor basis (`Base.Ntt.cB`), `point` is
injective below `2^25` (`point_injOn`). On it:

* **the labels** (`cellLabel c (2^25)`, `half::label`): a bijection of the `2^25` cells onto `span(β₀ … β₂₄)`, row
  `r`'s cells `X, Y, C, V` at `y, y + γ, y + 1 + γ, y + 1`, `y = point (2r)`, `γ = β₂₄` (`cellLabel_row`);
* **the rows' points** `R' = span(β₁ … β₂₃)` (`R'`, F1's `cantorR'`), row `r` at `point (2r)` (`rowE`); the cells
  `R' × Fin 4` by number, `(y, role) ↦ 4 · rowIdx y + role` (`idx`, `cellE`).
-/

@[expose] public section

open Finset Polynomial

namespace Plain

open Base.Ntt

open Spec.Membership Spec.Field LeanPcs.Field
open Membership.F1 (Cell)
open Membership.F0 (point_add_two_pow column_eq column_lt)

/-! ## The basis -/

/-- **Distinct numbers below `2^25` are distinct points.** -/
theorem point_injOn {i j : ℕ} (hi : i < 2 ^ 25) (hj : j < 2 ^ 25) (h : point i = point j) : i = j :=
  point_injOn' (M := 25) (by decide) hi hj h

/-! ## The labels -/

/-- `γ = β₂₄`: the `ṽ`-positions' shift. -/
def gammaH : K := betaAt 24

theorem labelIndex_eq (c : ℕ) : labelIndex c (2 ^ 25) = c / 2 + column c * 2 ^ 24 := by
  unfold labelIndex; norm_num

/-- A cell's label: `point (c / 2)`, plus `γ` for a `ṽ`-cell. -/
theorem cellLabel_eq {c : ℕ} (hc : c < 2 ^ 25) :
    cellLabel c (2 ^ 25) = point (c / 2) + if column c = 1 then gammaH else 0 := by
  unfold cellLabel gammaH
  rw [labelIndex_eq]
  have := column_lt c
  rcases (by omega : column c = 0 ∨ column c = 1) with h | h
  · rw [h, ite_eq_right (by norm_num)]; simp
  · rw [h, ite_eq_left rfl, one_mul, point_add_two_pow (by decide) (by omega)]

/-- **Row `r`'s labels**: `X, Y, C, V` at `y, y + γ, y + 1 + γ, y + 1`, `y = point (2r)`. -/
theorem cellLabel_row {r j : ℕ} (hr : r < 2 ^ 23) (hj : j < 4) :
    cellLabel (4 * r + j) (2 ^ 25) =
      point (2 * r) + (if j = 2 ∨ j = 3 then 1 else 0) + (if j = 1 ∨ j = 2 then gammaH else 0) := by
  rw [cellLabel_eq (by omega), column_eq]
  interval_cases j
  · rw [show (4 * r + 0) / 2 = 2 * r by omega, show (4 * r + 0) % 2 = 0 by omega,
      show (2 * r) % 2 = 0 by omega]; simp
  · rw [show (4 * r + 1) / 2 = 2 * r by omega, show (4 * r + 1) % 2 = 1 by omega,
      show (2 * r) % 2 = 0 by omega]; simp
  · rw [show (4 * r + 2) / 2 = 2 * r + 1 by omega, show (4 * r + 2) % 2 = 0 by omega,
      show (2 * r + 1) % 2 = 1 by omega, point_two_mul_add_one]; simp
  · rw [show (4 * r + 3) / 2 = 2 * r + 1 by omega, show (4 * r + 3) % 2 = 1 by omega,
      show (2 * r + 1) % 2 = 1 by omega, point_two_mul_add_one]; simp

/-! ## Rows and cells by number -/

/-- The rows' points `R' = span(β₁ … β₂₃)`, as `F1.Params.ofCantor` takes them on the statement's basis. -/
noncomputable abbrev R' : Finset K := Membership.F1.cantorR' cB 23

theorem bitsOf_two_mul (r : ℕ) : bitsOf 24 (2 * r) = (Fin.cons false (bitsOf 23 r) : Fin 24 → Bool) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Base.Ntt.bitsOf, Nat.testBit_zero]
  · simp only [Base.Ntt.bitsOf, Fin.cons_succ, Fin.val_succ]
    rw [Nat.testBit_succ, show 2 * r / 2 = r by omega]

theorem row_mem (r : Fin (2 ^ 23)) : point (2 * (r : ℕ)) ∈ R' := by
  rw [point_eq_cB (M := 24) (by decide) (by have := r.isLt; omega), bitsOf_two_mul]
  exact mem_image_of_mem _ (mem_univ _)

/-- The rows' points by number: row `r` at `point (2r)`. -/
noncomputable def rowE : Fin (2 ^ 23) ≃ R' :=
  have hinj : Function.Injective (fun r : Fin (2 ^ 23) => (⟨point (2 * (r : ℕ)), row_mem r⟩ : R')) :=
    fun r r' h => Fin.ext (by
      have := point_injOn (i := 2 * (r : ℕ)) (j := 2 * (r' : ℕ)) (by omega) (by omega) (congrArg Subtype.val h)
      omega)
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, Membership.F1.card_cantorR' cB (by decide)]⟩)

/-- Row `r`'s point is `point (2r)`. -/
theorem rowE_val (r : Fin (2 ^ 23)) : (rowE r : K) = point (2 * (r : ℕ)) := rfl

/-- A row's number. -/
noncomputable def rowIdx (y : R') : ℕ := (rowE.symm y : ℕ)

/-- A row's number is below `2^23`. -/
theorem rowIdx_lt (y : R') : rowIdx y < 2 ^ 23 := (rowE.symm y).isLt

/-- `point (2 · rowIdx y) = y`. -/
theorem point_rowIdx (y : R') : point (2 * rowIdx y) = y := by
  have := rowE_val (rowE.symm y)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- Row `r`'s number is `r`. -/
theorem rowIdx_rowE (r : Fin (2 ^ 23)) : rowIdx (rowE r) = r := by unfold rowIdx; rw [Equiv.symm_apply_apply]

/-- **The cells by number**: `(y, role) ↦ 4 · rowIdx y + role`. -/
noncomputable def cellE : Cell R' ≃ Fin (2 ^ 25) :=
  (Equiv.prodCongr rowE.symm (Equiv.refl (Fin 4))).trans (finProdFinEquiv.trans (finCongr (by norm_num)))

/-- A cell's number. -/
noncomputable def idx (i : Cell R') : ℕ := cellE i

/-- A cell's number is `4 · rowIdx` of its row plus its role. -/
theorem idx_eq (i : Cell R') : idx i = 4 * rowIdx i.1 + i.2 := by
  unfold idx cellE rowIdx
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, finCongr_apply,
    Fin.val_cast]
  show (i.2 : ℕ) + 4 * (rowE.symm i.1 : ℕ) = _
  ring

/-- A cell's number is below `4 · 2^23`. -/
theorem idx_lt (i : Cell R') : idx i < 4 * 2 ^ 23 := by
  have := (cellE i).isLt; unfold idx; norm_num at this ⊢; omega

/-- Cell numbering is injective. -/
theorem idx_injective : Function.Injective idx := fun _ _ h => cellE.injective (Fin.ext h)

/-- The number of cell `(rowE r, j)` is `4r + j`. -/
theorem idx_row (r : Fin (2 ^ 23)) (j : Fin 4) : idx (rowE r, j) = 4 * (r : ℕ) + j := by
  rw [idx_eq, rowIdx_rowE]

/-- Every number below `4 · 2^23` is that of a cell. -/
theorem exists_idx {c : ℕ} (hc : c < 4 * 2 ^ 23) : ∃ i, idx i = c :=
  ⟨cellE.symm ⟨c, by norm_num at hc ⊢; omega⟩, by unfold idx; rw [Equiv.apply_symm_apply]⟩

/-- **A cell's label is `half::label` of its number**: F1's `label γ` on `R'` at `γ = β₂₄`. -/
theorem label_eq_cellLabel (i : Cell R') :
    Membership.F1.label (R' := R') gammaH i = cellLabel (idx i) (2 ^ 25) := by
  rw [idx_eq, cellLabel_row (rowIdx_lt i.1) i.2.isLt, point_rowIdx]
  unfold Membership.F1.label
  obtain ⟨y, j⟩ := i
  fin_cases j <;> simp

end Plain

end
