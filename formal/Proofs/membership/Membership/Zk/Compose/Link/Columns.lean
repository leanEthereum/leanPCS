module

public import Membership.Zk.Compose.Link.Novel
public import Membership.Zk.Compose.Reveal.Table
import Mathlib.LinearAlgebra.Lagrange
import Base.Ntt.Novel

/-!
# The prover's columns on the half domain

`Spec.Membership.columnsOf` lays the columns `ũ`, `ṽ` out on `T' = {B(j) : j < 2^h}` (`halfDomain`, `h = logRows +
1`): position `j` holds row `j / 2`'s cells, the padding rows' (from `usedRows` on) taken from the padding words.

* `addClosed_halfDomain`, `one_mem_halfDomain`: `T'` is an additive subgroup holding `1` (`B(a ⊕ b) = B(a) + B(b)`);
* `polyOf_coefficients_eval`, **`polyOf_eq_interpOn`**: the polynomial of a column's coefficients takes the column's
  value at each point of `T'`, so it is the column's interpolant on `T'` with the Lagrange basis `lagrangeW T'`, at
  every `z ∈ E`;
* `distinct_padPoint`, **`colFun_columnsOf_fst`**, **`colFun_columnsOf_snd`**: the padding rows' cells
  `t_i = B(2 (usedRows + i))` and `t_i + 1` are
  `2N` distinct points of `T'`, and on `T'` the columns are `fill`'s tables: the cells of the columns drawn with no
  padding, overwritten at the padding cells by `x_i`, `y_i + c_i + x_i c_i` (`ũ`) and `y_i`, `c_i` (`ṽ`), the padding
  words `3i`, `3i + 1`, `3i + 2` (`padWord`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.Zk.Compose

open LeanVM.Parameters Spec.Membership QuotientSecurity
open Base.Ntt (cubeIdx cubeIdx_lt)

/-! ## The half domain -/

/-- **The half domain** `T' = {B(j) : j < 2^h}`. -/
def halfDomain (h : ℕ) : Finset K := (Finset.range (2 ^ h)).image point

theorem point_mem_halfDomain {h j : ℕ} (hj : j < 2 ^ h) : point j ∈ halfDomain h :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)

/-- `B(a ⊕ b) = B(a) + B(b)`. -/
theorem point_xor {M a b : ℕ} (hM : M ≤ basisSize) (ha : a < 2 ^ M) (hb : b < 2 ^ M) :
    point (a ^^^ b) = point a + point b := by
  rw [Base.Ntt.point_eq_sum_of_lt hM ha, Base.Ntt.point_eq_sum_of_lt hM hb,
    Base.Ntt.point_eq_sum_of_lt hM (Nat.xor_lt_two_pow ha hb), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Nat.testBit_xor]
  cases a.testBit t <;> cases b.testBit t <;> simp [CharTwo.add_self_eq_zero]

/-- **`T'` is an additive subgroup.** -/
theorem addClosed_halfDomain {h : ℕ} (hh : h ≤ basisSize) : AddClosed (halfDomain h) where
  zero := by rw [← Base.Ntt.point_zero]; exact point_mem_halfDomain (by positivity)
  add a ha b hb := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.mem_range] at hi hj
    rw [← point_xor hh hi hj]
    exact point_mem_halfDomain (Nat.xor_lt_two_pow hi hj)

/-- `1` lies in the half domain. -/
theorem one_mem_halfDomain {h : ℕ} (hh : 1 ≤ h) : (1 : K) ∈ halfDomain h := by
  have : point 1 = 1 := by
    have := Base.Ntt.point_two_mul_add_one 0
    rwa [Nat.mul_zero, Base.Ntt.point_zero, zero_add] at this
  rw [← this]
  exact point_mem_halfDomain (Nat.one_lt_two_pow (by omega))

theorem card_halfDomain {h : ℕ} (hh : h ≤ basisSize) : (halfDomain h).card = 2 ^ h := by
  rw [halfDomain, Finset.card_image_of_injOn fun i hi j hj hij ↦
    Base.Ntt.point_injOn' hh (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij, Finset.card_range]

/-! ## Columns as functions on the half domain -/

open Classical in
/-- **A column as a function on `K`**: its entry at `B(j)`, `j < 2^h`; `0` off `T'`. -/
noncomputable def colFun (h : ℕ) (col : Array K) (y : K) : K :=
  if hy : ∃ j, j < 2 ^ h ∧ point j = y then col.getD hy.choose 0 else 0

theorem colFun_point {h : ℕ} (hh : h ≤ basisSize) (col : Array K) {j : ℕ} (hj : j < 2 ^ h) :
    colFun h col (point j) = col.getD j 0 := by
  have hex : ∃ i, i < 2 ^ h ∧ point i = point j := ⟨j, hj, rfl⟩
  unfold colFun
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [Base.Ntt.point_injOn' hh hex.choose_spec.1 hj hex.choose_spec.2]

/-- `interpOn` reads its table on the domain only. -/
theorem interpOn_congr (L : K → E → E) (D : Finset K) {f g : K → K} (hfg : ∀ y ∈ D, f y = g y) (z : E) :
    interpOn L D f z = interpOn L D g z :=
  Finset.sum_congr rfl fun y hy ↦ by rw [hfg y hy]

/-- **A polynomial of degree below `|D|`** taking values `f` of `K` on `D` is their interpolant with `lagrangeW D`. -/
theorem eval_eq_interpOn (D : Finset K) (p : E[X]) (hp : p.natDegree < D.card) (f : K → K)
    (hf : ∀ y ∈ D, p.eval (algebraMap K E y) = algebraMap K E (f y)) (z : E) :
    p.eval z = interpOn (lagrangeW D) D f z := by
  have hdeg : p.degree < D.card :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hp)
  have hp' := Lagrange.eq_interpolate (s := D) (v := algebraMap K E) (algebraMap K E).injective.injOn hdeg
  conv_lhs => rw [hp']
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [eval_mul, eval_C, hf y hy, Lagrange.basis, eval_prod, lagrangeW]
  congr 1
  refine Finset.prod_congr rfl fun y' _ ↦ ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, map_add, CharTwo.sub_eq_add,
    CharTwo.sub_eq_add, div_eq_mul_inv, mul_comm]

/-- **The polynomial of a column's coefficients takes the column's values on `T'`.** -/
theorem polyOf_coefficients_eval {h : ℕ} (hh : h ≤ basisSize) (col : Array K) (hcol : col.size = 2 ^ h) {p : ℕ}
    (hp : p < 2 ^ h) :
    (polyOf h (coefficients h 0 col)).eval (algebraMap K E (point p)) = algebraMap K E (col.getD p 0) := by
  have hmap := Membership.Claims.map_tablePoly (fun b : Fin h → Bool ↦ (coefficients h 0 col).getD (cubeIdx b) 0)
  have hpoly : polyOf h (coefficients h 0 col) =
      (tablePoly fun b : Fin h → Bool ↦ (coefficients h 0 col).getD (cubeIdx b) 0).map (algebraMap K E) := by
    rw [hmap]; rfl
  rw [hpoly, eval_map, eval₂_hom, ← Membership.Claims.Ntt.tablePoly_coefficients (Base.Ntt.cantorUpTo hh)
    hh 0 col hcol hp, zero_add]

/-- **A column's polynomial is its interpolant on `T'`**, at every `z ∈ E`. -/
theorem polyOf_eq_interpOn {h : ℕ} (hh : h ≤ basisSize) (col : Array K) (hcol : col.size = 2 ^ h) (z : E) :
    (polyOf h (coefficients h 0 col)).eval z = interpOn (lagrangeW (halfDomain h)) (halfDomain h) (colFun h col) z := by
  refine eval_eq_interpOn _ _ ?_ _ (fun y hy ↦ ?_) z
  · rw [card_halfDomain hh]; exact natDegree_tablePoly_lt _
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hp
    rw [polyOf_coefficients_eval hh col hcol hp, colFun_point hh col hp]

/-! ## The padding rows -/

/-- The padding rows of an index: `2^logRows − usedRows` of them. -/
abbrev PadRow (index : Index) : Type := Fin (2 ^ index.circuit.logRows - index.circuit.usedRows)

/-- **Padding row `i`'s first cell** `t_i = B(2 (usedRows + i))` (its second `t_i + 1`). -/
def padPoint (index : Index) (i : PadRow index) : K := point (2 * (index.circuit.usedRows + i.val))

/-- **Padding row `i`'s word `k`** (`x, y, c` at `k = 0, 1, 2`: `columnsOf`'s `pad`). -/
def padWord {index : Index} (padding : Array K) (k : ℕ) (i : PadRow index) : K := padding.getD (3 * i.val + k) 0

section Index

variable {index : Index} (hh : index.circuit.logRows + 1 ≤ basisSize)
  (hused : index.circuit.usedRows ≤ 2 ^ index.circuit.logRows)
include hh hused

theorem padIdx_lt (i : PadRow index) : 2 * (index.circuit.usedRows + i.val) + 1 < 2 ^ (index.circuit.logRows + 1) := by
  have := i.isLt
  rw [pow_succ]
  omega

/-- **The padding cells are `2N` distinct points.** -/
theorem distinct_padPoint : Distinct (padPoint index) where
  inj i j hij := by
    have := Base.Ntt.point_injOn' hh (by have := padIdx_lt hh hused i; omega)
      (by have := padIdx_lt hh hused j; omega) hij
    exact Fin.ext (by omega)
  succ_ne i j hij := by
    simp only [padPoint] at hij
    rw [← Base.Ntt.point_two_mul_add_one] at hij
    have := Base.Ntt.point_injOn' hh (padIdx_lt hh hused i) (by have := padIdx_lt hh hused j; omega) hij
    omega

/-- A padding row's point lies in the half domain. -/
theorem padPoint_mem (i : PadRow index) :
    padPoint index i ∈ halfDomain (index.circuit.logRows + 1) :=
  point_mem_halfDomain (by have := padIdx_lt hh hused i; omega)

/-- The first column has `2^(logRows + 1)` entries. -/
theorem size_columnsOf_fst (cells padding : Array K) :
    (columnsOf index cells padding).1.size = 2 ^ (index.circuit.logRows + 1) := by
  simp [columnsOf]

/-- The second column has `2^(logRows + 1)` entries. -/
theorem size_columnsOf_snd (cells padding : Array K) :
    (columnsOf index cells padding).2.size = 2 ^ (index.circuit.logRows + 1) := by
  simp [columnsOf]

/-- A position of `T'` below the padding rows is no padding cell. -/
theorem not_padCell {j : ℕ} (hj : j < 2 ^ (index.circuit.logRows + 1)) (hlow : j / 2 < index.circuit.usedRows) :
    (∀ i, padPoint index i ≠ point j) ∧ ∀ i, padPoint index i + 1 ≠ point j := by
  refine ⟨fun i h ↦ ?_, fun i h ↦ ?_⟩
  · have := Base.Ntt.point_injOn' hh (by have := padIdx_lt hh hused i; omega) hj h
    omega
  · rw [padPoint, ← Base.Ntt.point_two_mul_add_one] at h
    have := Base.Ntt.point_injOn' hh (padIdx_lt hh hused i) hj h
    omega

/-- **A column on `T'` is `fill`'s table**: a column `A` that agrees with `A₀` below the padding rows and holds
`a i`, `b i` at padding row `i`'s two cells is, on the half domain, `A₀` overwritten at the padding cells by `a`
and `b`. -/
theorem colFun_eq_fill {A A₀ : Array K} (a b : PadRow index → K)
    (hlow : ∀ j < 2 ^ (index.circuit.logRows + 1), j / 2 < index.circuit.usedRows → A.getD j 0 = A₀.getD j 0)
    (ha : ∀ i : PadRow index, A.getD (2 * (index.circuit.usedRows + i.val)) 0 = a i)
    (hb : ∀ i : PadRow index, A.getD (2 * (index.circuit.usedRows + i.val) + 1) 0 = b i) :
    ∀ y ∈ halfDomain (index.circuit.logRows + 1),
      colFun (index.circuit.logRows + 1) A y =
        fill (padPoint index) (colFun (index.circuit.logRows + 1) A₀) a b y := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_range] at hj
  have hhb : index.circuit.logRows + 1 ≤ basisSize := hh
  rw [colFun_point hhb _ hj]
  by_cases hl : j / 2 < index.circuit.usedRows
  · obtain ⟨h1, h2⟩ := not_padCell hh hused hj hl
    rw [fill_off _ _ _ h1 h2, colFun_point hhb _ hj, hlow j hj hl]
  have hi : j / 2 - index.circuit.usedRows < 2 ^ index.circuit.logRows - index.circuit.usedRows := by
    rw [pow_succ] at hj; omega
  let i : PadRow index := ⟨j / 2 - index.circuit.usedRows, hi⟩
  rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
  · have hj' : j = 2 * (index.circuit.usedRows + i.val) := by simp only [i]; omega
    rw [hj', show point (2 * (index.circuit.usedRows + i.val)) = padPoint index i from rfl,
      fill_at (distinct_padPoint hh hused), ha]
  · have hj' : j = 2 * (index.circuit.usedRows + i.val) + 1 := by simp only [i]; omega
    rw [hj', Base.Ntt.point_two_mul_add_one,
      show point (2 * (index.circuit.usedRows + i.val)) = padPoint index i from rfl,
      fill_at_succ (distinct_padPoint hh hused), hb]

omit hh hused in
/-- `columnsOf`'s cells below the padding rows do not depend on the padding. -/
theorem columnsOf_getD_low (cells padding : Array K) {j : ℕ} (hj : j < 2 ^ (index.circuit.logRows + 1))
    (hl : j / 2 < index.circuit.usedRows) :
    (columnsOf index cells padding).1.getD j 0 = (columnsOf index cells #[]).1.getD j 0 ∧
      (columnsOf index cells padding).2.getD j 0 = (columnsOf index cells #[]).2.getD j 0 := by
  simp only [columnsOf]
  rw [Base.Novel.getD_ofFn _ hj, Base.Novel.getD_ofFn _ hj, Base.Novel.getD_ofFn _ hj,
    Base.Novel.getD_ofFn _ hj]
  simp only [hl, ↓reduceIte, and_self]

/-- `columnsOf`'s cells at padding row `i`: `x_i`, `y_i + c_i + x_i c_i` in `ũ`, `y_i`, `c_i` in `ṽ`. -/
theorem columnsOf_getD_pad (cells padding : Array K) (i : PadRow index) :
    (columnsOf index cells padding).1.getD (2 * (index.circuit.usedRows + i.val)) 0 = padWord padding 0 i ∧
      (columnsOf index cells padding).1.getD (2 * (index.circuit.usedRows + i.val) + 1) 0 =
        padWord padding 1 i + padWord padding 2 i + padWord padding 0 i * padWord padding 2 i ∧
      (columnsOf index cells padding).2.getD (2 * (index.circuit.usedRows + i.val)) 0 = padWord padding 1 i ∧
      (columnsOf index cells padding).2.getD (2 * (index.circuit.usedRows + i.val) + 1) 0 =
        padWord padding 2 i := by
  have h1 := padIdx_lt hh hused i
  have e0 : 2 * (index.circuit.usedRows + i.val) / 2 = index.circuit.usedRows + i.val := by omega
  have e1 : (2 * (index.circuit.usedRows + i.val) + 1) / 2 = index.circuit.usedRows + i.val := by omega
  have m0 : 2 * (index.circuit.usedRows + i.val) % 2 = 0 := by omega
  have m1 : (2 * (index.circuit.usedRows + i.val) + 1) % 2 = 1 := by omega
  have hn : ¬ index.circuit.usedRows + i.val < index.circuit.usedRows := by omega
  simp only [columnsOf]
  rw [Base.Novel.getD_ofFn _ (by omega), Base.Novel.getD_ofFn _ h1, Base.Novel.getD_ofFn _ (by omega),
    Base.Novel.getD_ofFn _ h1]
  simp only [e0, e1, m0, m1, hn, ↓reduceIte, one_ne_zero, Nat.add_sub_cancel_left, padWord, add_zero,
    and_self]

/-- **On `T'`, `ũ` is `fill`'s table**: the cells of `ũ` drawn with no padding, overwritten at the padding cells by
`x_i` and `y_i + c_i + x_i c_i`. -/
theorem colFun_columnsOf_fst (cells padding : Array K) :
    ∀ y ∈ halfDomain (index.circuit.logRows + 1),
      colFun (index.circuit.logRows + 1) (columnsOf index cells padding).1 y =
        fill (padPoint index) (colFun (index.circuit.logRows + 1) (columnsOf index cells #[]).1) (padWord padding 0)
          (fun i ↦ padWord padding 1 i + padWord padding 2 i + padWord padding 0 i * padWord padding 2 i) y :=
  colFun_eq_fill hh hused _ _ (fun _ hj hl ↦ (columnsOf_getD_low cells padding hj hl).1)
    (fun i ↦ (columnsOf_getD_pad hh hused cells padding i).1)
    (fun i ↦ (columnsOf_getD_pad hh hused cells padding i).2.1)

/-- **On `T'`, `ṽ` is `fill`'s table**: the cells of `ṽ` drawn with no padding, overwritten at the padding cells by
`y_i` and `c_i`. -/
theorem colFun_columnsOf_snd (cells padding : Array K) :
    ∀ y ∈ halfDomain (index.circuit.logRows + 1),
      colFun (index.circuit.logRows + 1) (columnsOf index cells padding).2 y =
        fill (padPoint index) (colFun (index.circuit.logRows + 1) (columnsOf index cells #[]).2) (padWord padding 1)
          (padWord padding 2) y :=
  colFun_eq_fill hh hused _ _ (fun _ hj hl ↦ (columnsOf_getD_low cells padding hj hl).2)
    (fun i ↦ (columnsOf_getD_pad hh hused cells padding i).2.2.1)
    (fun i ↦ (columnsOf_getD_pad hh hused cells padding i).2.2.2)

end Index

end Membership.Zk.Compose

end
