-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M, fork E): the extractor's computable reading of `W` (`cellsOfW5`) is `Kc5`'s cells of `readW5`.
import PcsBridge5.Read

/-!
# The extractor's cells are `Kc5`'s

`cellsOfW5` (the extractor's reading, `Cells.lean`) takes `W`'s data (`dataOfW5`: the words at
`MaskHA.dataIndex 26 j`), splits it into `ũ`'s and `ṽ`'s `2^23` coefficients and evaluates each on `T'`
(`Domain.values 23 0`). **`cells_readW5`**: at every cell `c` of the deployed instance (number `idx c = 4 rowIdx r + j`),
its entry is `Kc5.cells deployedParams5 (readW5 q).1 c` (`Bridge.Ntt.values_getD_tablePoly`: `values` evaluates the
novel-basis polynomial at `B(p)`; the data's halves are `readW5`'s tables, `wData_eq`, `Completeness.idx_snoc`).
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open Finset Polynomial

namespace PcsBridge5

open LeanVM.Parameters LeanVM.Protocol QuotientSecurity PcsQuotient PcsQuotient.Domain
open V5zCore.Kc5 (Cell)
open Kc5Deployed (deployedParams5)

theorem dataOfW5_size (a : Array K) : (dataOfW5 a).size = 2 ^ 24 := by
  unfold dataOfW5; rw [Array.size_ofFn]

theorem dataOfW5_getD (a : Array K) {j : ℕ} (hj : j < 2 ^ 24) :
    (dataOfW5 a).getD j 0 = a.getD (PcsQuotient5.MaskHA.dataIndex 26 j) 0 := by
  unfold dataOfW5
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some]

/-- The data's first half, `ũ`'s coefficients. -/
def uArr (a : Array K) : Array K := (dataOfW5 a).extract 0 (2 ^ 23)

/-- The data's second half, `ṽ`'s coefficients. -/
def vArr (a : Array K) : Array K := (dataOfW5 a).extract (2 ^ 23) (2 ^ 24)

theorem uArr_size (a : Array K) : (uArr a).size = 2 ^ 23 := by
  unfold uArr; rw [Array.size_extract, dataOfW5_size]; norm_num

theorem vArr_size (a : Array K) : (vArr a).size = 2 ^ 23 := by
  unfold vArr; rw [Array.size_extract, dataOfW5_size]; norm_num

theorem uArr_getD (a : Array K) {j : ℕ} (hj : j < 2 ^ 23) : (uArr a).getD j 0 = (dataOfW5 a).getD j 0 := by
  unfold uArr
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  rw [ite_eq_left (by rw [dataOfW5_size]; norm_num; omega), zero_add]

theorem vArr_getD (a : Array K) {j : ℕ} (hj : j < 2 ^ 23) :
    (vArr a).getD j 0 = (dataOfW5 a).getD (2 ^ 23 + j) 0 := by
  unfold vArr
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  rw [ite_eq_left (by rw [dataOfW5_size]; norm_num; omega)]

/-- `ũ`'s coefficients of the extractor are `readW5`'s. -/
theorem uArr_idx (q : Column 26) (b : Fin 23 → Bool) :
    (uArr q.values.toArray).getD (Completeness.idx b) 0 = uTab q b := by
  have hb := Completeness.idx_lt b
  rw [uArr_getD _ hb, dataOfW5_getD _ (by omega), uTab, wData_eq, Completeness.idx_snoc]
  simp

/-- `ṽ`'s coefficients of the extractor are `readW5`'s. -/
theorem vArr_idx (q : Column 26) (b : Fin 23 → Bool) :
    (vArr q.values.toArray).getD (Completeness.idx b) 0 = vTab q b := by
  have hb := Completeness.idx_lt b
  rw [vArr_getD _ hb, dataOfW5_getD _ (by omega), vTab, wData_eq, Completeness.idx_snoc]
  simp only [ite_true]
  rw [Nat.add_comm]

theorem cantor23' : Bridge.Ntt.CantorUpTo 23 :=
  Bridge.Ntt.cantorUpTo_of_isCantorBasis Kc5Circuit.isCantorBasis (by unfold basisSize; norm_num)

/-- `ũ` on `T'`, the extractor's way. -/
theorem uValues (q : Column 26) {p : ℕ} (hp : p < 2 ^ 23) :
    (values 23 0 (uArr q.values.toArray)).getD p 0 = (tablePoly (uTab q)).eval (point p) := by
  have hf : (fun b : Fin 23 → Bool => (uArr q.values.toArray).getD (Completeness.idx b) 0) = uTab q := by
    funext b
    exact uArr_idx q b
  have h := Bridge.Ntt.values_getD_tablePoly cantor23' (by unfold basisSize; norm_num) 0 _ (uArr_size q.values.toArray) hp
  rw [zero_add, hf] at h
  exact h

/-- `ṽ` on `T'`, the extractor's way. -/
theorem vValues (q : Column 26) {p : ℕ} (hp : p < 2 ^ 23) :
    (values 23 0 (vArr q.values.toArray)).getD p 0 = (tablePoly (vTab q)).eval (point p) := by
  have hf : (fun b : Fin 23 → Bool => (vArr q.values.toArray).getD (Completeness.idx b) 0) = vTab q := by
    funext b
    exact vArr_idx q b
  have h := Bridge.Ntt.values_getD_tablePoly cantor23' (by unfold basisSize; norm_num) 0 _ (vArr_size q.values.toArray) hp
  rw [zero_add, hf] at h
  exact h

theorem cellsOfW5_getD (a : Array K) {c : ℕ} (hc : c < 2 ^ 24) :
    (cellsOfW5 a).getD c 0 =
      if PcsQuotient5.column c = 0 then (values 23 0 (uArr a)).getD (c / 2) 0
      else (values 23 0 (vArr a)).getD (c / 2) 0 := by
  unfold cellsOfW5
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hc, Option.getD_some]
  rfl

/-- **A row's cells' columns**: `ũ` for the roles `X, V` (`0`, `3`), `ṽ` for `Y, C` (`1`, `2`). -/
theorem column_four_mul_add (k j : ℕ) (hj : j < 4) :
    PcsQuotient5.column (4 * k + j) = if j = 1 ∨ j = 2 then 1 else 0 := by
  unfold PcsQuotient5.column
  rw [Nat.and_one_is_mod, Nat.xor_mod_two_eq, Nat.shiftRight_eq_div_pow]
  interval_cases j <;> simp <;> omega

/-- **The extractor's cells are `Kc5`'s cells of `readW5`**, at every cell of the deployed instance. -/
theorem cells_readW5 (q : Column 26) (c : Cell Kc5Deployed.R5) :
    Kc5.cells deployedParams5 (readW5 q).1 c = (cellsOfW5 q.values.toArray).getD (Kc5Deployed.idx c) 0 := by
  obtain ⟨y, j⟩ := c
  have hk := Kc5Deployed.rowIdx_lt y
  have hy : (y : K) = point (2 * Kc5Deployed.rowIdx y) := (Kc5Deployed.point_rowIdx y).symm
  have hy1 : (y : K) + 1 = point (2 * Kc5Deployed.rowIdx y + 1) := by
    rw [hy, Kc5Circuit.point_two_mul_add_one]
  have hc : 4 * Kc5Deployed.rowIdx y + (j : ℕ) < 2 ^ 24 := by have := j.isLt; omega
  rw [Kc5Deployed.idx_eq]
  dsimp only
  rw [cellsOfW5_getD _ hc]
  unfold Kc5.cells
  rw [readW5_u, readW5_v]
  have c0 := column_four_mul_add (Kc5Deployed.rowIdx y) 0 (by norm_num)
  have c1 := column_four_mul_add (Kc5Deployed.rowIdx y) 1 (by norm_num)
  have c2 := column_four_mul_add (Kc5Deployed.rowIdx y) 2 (by norm_num)
  have c3 := column_four_mul_add (Kc5Deployed.rowIdx y) 3 (by norm_num)
  simp only [add_zero] at c0
  simp at c0 c1 c2 c3
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, add_zero]
    rw [c0, ite_eq_left rfl, show 4 * Kc5Deployed.rowIdx y / 2 = 2 * Kc5Deployed.rowIdx y by omega,
      uValues q (by omega), ← hy]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [c1, ite_eq_right one_ne_zero, show (4 * Kc5Deployed.rowIdx y + 1) / 2 = 2 * Kc5Deployed.rowIdx y by omega,
      vValues q (by omega), ← hy]
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    rw [c2, ite_eq_right one_ne_zero, show (4 * Kc5Deployed.rowIdx y + 2) / 2 = 2 * Kc5Deployed.rowIdx y + 1 by omega,
      vValues q (by omega), ← hy1]
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    rw [c3, ite_eq_left rfl, show (4 * Kc5Deployed.rowIdx y + 3) / 2 = 2 * Kc5Deployed.rowIdx y + 1 by omega,
      uValues q (by omega), ← hy1]

end PcsBridge5

/-- info: 'PcsBridge5.cells_readW5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsBridge5.cells_readW5
