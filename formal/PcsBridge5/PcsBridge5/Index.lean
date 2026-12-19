-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M, fork E): the index's committed table read as `formal/Kc5`'s index of the deployed instance.
import PcsBridge5.Read

/-!
# The index, read as `Kc5`'s

The setup commits `halfCircuit22.wiringTable5` (`wiringCol5`, `24` variables): `σ_u`'s novel-basis coefficients over
`T' = span(β₀ … β₂₂)` (`coefficients 23 0` of the values `halfLabel (σ(cellAt p 0))` at the positions `p < 2^23`), then
`σ_v`'s (the cells `cellAt (p ^^^ 1) 1`: the `ṽ`-cell at `y + 1`, v5c's copy slot). Read through its last coordinate (`suTab`, `svTab`), each is the `K[X]` polynomial
whose value at the position `B(p)` is the label of the successor of the `ũ`-cell (`ṽ`-cell) there
(`Bridge.Ntt.tablePoly_coefficients` on the statement's Cantor basis):

* `su_eval_point`, `sv_eval_point`: the two polynomials at `B(p)`;
* **`index5 : Kc5.Index deployedParams5`** with `σ_u = tablePoly suTab`, `σ_v = tablePoly svTab` (`hu`, `hv`: the
  positions `y_r + j` are `B(2 rowIdx r + j)`, the cells `cellAt p 0`, `cellAt (p ^^^ 1) 1` are `Kc5.uCell`, `Kc5.vCell`, and the padded σ there
  is `deployedParams5`'s, `idx_sigma5`).
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open Finset Polynomial

namespace PcsBridge5

open LeanVM.Parameters LeanVM.Protocol QuotientSecurity PcsQuotient PcsQuotient.Domain
open V5zCore.Kc5 (Cell)
open Kc5Deployed (deployedParams5)

/-! ## The table -/

theorem cellVars22 : halfCircuit22.cellVars = 24 := rfl

theorem sigma22 : halfCircuit22.sigma = Kc5Circuit.paddedSigma := rfl

/-! ## `cellAt` -/

theorem cellAt_zero_even (k : ℕ) : PcsQuotient5.cellAt (2 * k) 0 = 4 * k := by
  simp [PcsQuotient5.cellAt, Nat.and_one_is_mod]; omega

theorem cellAt_zero_odd (k : ℕ) : PcsQuotient5.cellAt (2 * k + 1) 0 = 4 * k + 3 := by
  have : (2 * k + 1) % 2 = 1 := by omega
  simp [PcsQuotient5.cellAt, Nat.and_one_is_mod, this]; omega

theorem cellAt_one_even (k : ℕ) : PcsQuotient5.cellAt (2 * k) 1 = 4 * k + 1 := by
  simp [PcsQuotient5.cellAt, Nat.and_one_is_mod]; omega

theorem cellAt_one_odd (k : ℕ) : PcsQuotient5.cellAt (2 * k + 1) 1 = 4 * k + 2 := by
  have : (2 * k + 1) % 2 = 1 := by omega
  simp [PcsQuotient5.cellAt, Nat.and_one_is_mod, this]; omega

/-- Statement5's `half::column` is `Kc5Circuit`'s. -/
theorem column_eq (c : ℕ) : PcsQuotient5.column c = Kc5Circuit.column c := by
  unfold PcsQuotient5.column Kc5Circuit.column
  rw [Nat.and_one_is_mod, Nat.xor_mod_two_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rcases Nat.mod_two_eq_zero_or_one (c / 2) with h' | h' <;>
    simp [h, h'] <;> omega

section Generic

variable (c : PcsQuotient5.HalfCircuit) (hc : c.cellVars = 24)
include hc

theorem sigmaVals_fst_size_of : c.sigmaVals.1.size = 2 ^ 23 := by
  unfold PcsQuotient5.HalfCircuit.sigmaVals
  rw [hc, Array.size_ofFn]; norm_num

theorem sigmaVals_snd_size_of : c.sigmaVals.2.size = 2 ^ 23 := by
  unfold PcsQuotient5.HalfCircuit.sigmaVals
  rw [hc, Array.size_ofFn]; norm_num

theorem sigmaVals_fst_getD_of {p : ℕ} (hp : p < 2 ^ 23) :
    c.sigmaVals.1.getD p 0 = PcsQuotient5.halfLabel (c.sigma.getD (PcsQuotient5.cellAt p 0) 0) (2 ^ 24) := by
  unfold PcsQuotient5.HalfCircuit.sigmaVals
  rw [hc]
  have hp' : p < 2 ^ 24 / 2 := by norm_num; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hp', Option.getD_some]

theorem sigmaVals_snd_getD_of {p : ℕ} (hp : p < 2 ^ 23) :
    c.sigmaVals.2.getD p 0 = PcsQuotient5.halfLabel (c.sigma.getD (PcsQuotient5.cellAt (p ^^^ 1) 1) 0) (2 ^ 24) := by
  unfold PcsQuotient5.HalfCircuit.sigmaVals
  rw [hc]
  have hp' : p < 2 ^ 24 / 2 := by norm_num; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hp', Option.getD_some]

end Generic

theorem sigmaVals_fst_size : halfCircuit22.sigmaVals.1.size = 2 ^ 23 := sigmaVals_fst_size_of _ cellVars22
theorem sigmaVals_snd_size : halfCircuit22.sigmaVals.2.size = 2 ^ 23 := sigmaVals_snd_size_of _ cellVars22

theorem sigmaVals_fst_getD {p : ℕ} (hp : p < 2 ^ 23) :
    halfCircuit22.sigmaVals.1.getD p 0 =
      PcsQuotient5.halfLabel (halfCircuit22.sigma.getD (PcsQuotient5.cellAt p 0) 0) (2 ^ 24) :=
  sigmaVals_fst_getD_of _ cellVars22 hp

theorem sigmaVals_snd_getD {p : ℕ} (hp : p < 2 ^ 23) :
    halfCircuit22.sigmaVals.2.getD p 0 =
      PcsQuotient5.halfLabel (halfCircuit22.sigma.getD (PcsQuotient5.cellAt (p ^^^ 1) 1) 0) (2 ^ 24) :=
  sigmaVals_snd_getD_of _ cellVars22 hp

/-- A half circuit's wiring table is `σ_u`'s coefficients, then `σ_v`'s. -/
theorem wiringTable5_eq_of (c : PcsQuotient5.HalfCircuit) : c.wiringTable5 =
    coefficients (c.cellVars - 1) 0 c.sigmaVals.1 ++ coefficients (c.cellVars - 1) 0 c.sigmaVals.2 := rfl

/-- The wiring table is `σ_u`'s coefficients, then `σ_v`'s. -/
theorem wiringTable5_eq : halfCircuit22.wiringTable5 =
    coefficients 23 0 halfCircuit22.sigmaVals.1 ++ coefficients 23 0 halfCircuit22.sigmaVals.2 := by
  rw [wiringTable5_eq_of, cellVars22]

theorem coeffs_fst_size : (coefficients 23 0 halfCircuit22.sigmaVals.1).size = 2 ^ 23 := by
  rw [Bridge.Ntt.coefficients_size, sigmaVals_fst_size]

/-- A column of an array, entry by entry. -/
theorem colK_columnOf {n : ℕ} (a : Array K) (b : Fin n → Bool) :
    colK (Bridge.Setup.columnOf n a) b = a.getD (Completeness.idx b) 0 := by
  have hb := Completeness.idx_lt b
  unfold colK Bridge.Setup.columnOf
  rw [Array.getD_eq_getD_getElem?, Vector.toArray_ofFn, Array.getElem?_ofFn, dite_eq_left hb, Option.getD_some]

/-- The first half of an appended array. -/
theorem getD_append_lo (u v : Array K) {k : ℕ} (hk : k < u.size) : (u ++ v).getD k 0 = u.getD k 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_append_left hk]

/-- The second half of an appended array. -/
theorem getD_append_hi (u v : Array K) (k : ℕ) : (u ++ v).getD (k + u.size) 0 = v.getD k 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by omega),
    Nat.add_sub_cancel]

/-- `σ_u`'s table: the coefficients of its values. -/
theorem suTab_eq (b : Fin 23 → Bool) :
    suTab b = (coefficients 23 0 halfCircuit22.sigmaVals.1).getD (Completeness.idx b) 0 := by
  have hb := Completeness.idx_lt b
  unfold suTab wiringCol5
  rw [colK_columnOf, Completeness.idx_snoc, wiringTable5_eq, ite_eq_right Bool.false_ne_true, add_zero,
    getD_append_lo _ _ (by rw [coeffs_fst_size]; exact hb)]

/-- `σ_v`'s table: the coefficients of its values. -/
theorem svTab_eq (b : Fin 23 → Bool) :
    svTab b = (coefficients 23 0 halfCircuit22.sigmaVals.2).getD (Completeness.idx b) 0 := by
  unfold svTab wiringCol5
  rw [colK_columnOf, Completeness.idx_snoc, wiringTable5_eq, ite_eq_left rfl, ← coeffs_fst_size, getD_append_hi]

/-! ## The two polynomials at the positions -/

theorem cantor23 : Bridge.Ntt.CantorUpTo 23 :=
  Bridge.Ntt.cantorUpTo_of_isCantorBasis Kc5Circuit.isCantorBasis (by unfold basisSize; norm_num)

theorem suTab_funext : suTab = fun b : Fin 23 → Bool => (coefficients 23 0 halfCircuit22.sigmaVals.1).getD
      (Completeness.idx b) 0 := by
  funext b
  exact suTab_eq b

theorem svTab_funext : svTab = fun b : Fin 23 → Bool => (coefficients 23 0 halfCircuit22.sigmaVals.2).getD
      (Completeness.idx b) 0 := by
  funext b
  exact svTab_eq b

theorem su_eval_point {p : ℕ} (hp : p < 2 ^ 23) :
    (tablePoly suTab).eval (point p) =
      PcsQuotient5.halfLabel (halfCircuit22.sigma.getD (PcsQuotient5.cellAt p 0) 0) (2 ^ 24) := by
  have h := Bridge.Ntt.tablePoly_coefficients cantor23 (by unfold basisSize; norm_num) 0
    halfCircuit22.sigmaVals.1 sigmaVals_fst_size hp
  rw [zero_add, ← suTab_funext] at h
  exact h.trans (sigmaVals_fst_getD hp)

theorem sv_eval_point {p : ℕ} (hp : p < 2 ^ 23) :
    (tablePoly svTab).eval (point p) =
      PcsQuotient5.halfLabel (halfCircuit22.sigma.getD (PcsQuotient5.cellAt (p ^^^ 1) 1) 0) (2 ^ 24) := by
  have h := Bridge.Ntt.tablePoly_coefficients cantor23 (by unfold basisSize; norm_num) 0
    halfCircuit22.sigmaVals.2 sigmaVals_snd_size hp
  rw [zero_add, ← svTab_funext] at h
  exact h.trans (sigmaVals_snd_getD hp)

/-! ## The labels -/

/-- Statement5's `half::label` at `2^24` cells is `Kc5Circuit`'s. -/
theorem halfLabel5_eq {c : ℕ} (hc : c < 2 ^ 24) :
    PcsQuotient5.halfLabel c (2 ^ 24) = Kc5Circuit.halfLabel c := by
  rw [Kc5Circuit.halfLabel_eq hc]
  unfold PcsQuotient5.halfLabel PcsQuotient5.labelIndex Kc5Circuit.labelIndex
  rw [column_eq]
  norm_num

/-- The padded σ of a cell, as a label. -/
theorem sigma_label {c : ℕ} (hc : c < 4 * 2 ^ 22) :
    PcsQuotient5.halfLabel (halfCircuit22.sigma.getD c 0) (2 ^ 24) = Kc5Circuit.halfLabel (Kc5Circuit.sigP c) := by
  rw [sigma22, ← Kc5Circuit.sigP_def]
  have := Kc5Circuit.sigP_lt hc
  exact halfLabel5_eq (by norm_num at this ⊢; omega)

/-- A row's position `y_r + j` is `B(2 rowIdx r + j)`. -/
theorem pos_eq (r : Kc5Deployed.R5) (j : Fin 2) :
    (r : K) + (if j = 0 then 0 else 1) = point (2 * Kc5Deployed.rowIdx r + j) := by
  have hr : (r : K) = point (2 * Kc5Deployed.rowIdx r) := (Kc5Deployed.point_rowIdx r).symm
  fin_cases j
  · simp [hr]
  · simp [hr, Kc5Circuit.point_two_mul_add_one]

theorem rowIdx_lt' (r : Kc5Deployed.R5) (j : Fin 2) : 2 * Kc5Deployed.rowIdx r + j < 2 ^ 23 := by
  have := Kc5Deployed.rowIdx_lt r
  have := j.isLt
  omega

theorem xor_one_even (k : ℕ) : (2 * k) ^^^ 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rcases i with _ | i
  · simp
  · simp [Nat.testBit_succ, Nat.add_comm, Nat.add_div]

theorem xor_one_odd (k : ℕ) : (2 * k + 1) ^^^ 1 = 2 * k := by
  rw [← xor_one_even k, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- `σ_u` at the position of the `ũ`-cell `(r, j)`: its successor's label. -/
theorem hu5 (r : Kc5Deployed.R5) (j : Fin 2) :
    (tablePoly suTab).eval ((r : K) + if j = 0 then 0 else 1) =
      Kc5Circuit.halfLabel (Kc5Deployed.idx (Kc5Deployed.sigma5 (r, if j = 0 then 0 else 3))) := by
  rw [pos_eq, su_eval_point (rowIdx_lt' r j), Kc5Deployed.idx_sigma5]
  have he : Kc5Deployed.idx (r, if j = 0 then (0 : Fin 4) else 3) =
      PcsQuotient5.cellAt (2 * Kc5Deployed.rowIdx r + j) 0 := by
    rw [Kc5Deployed.idx_eq]
    fin_cases j
    · simp [cellAt_zero_even]
    · simp [cellAt_zero_odd]
  rw [he, sigma_label (by
    rw [← he, Kc5Deployed.idx_eq]
    have := Kc5Deployed.rowIdx_lt r
    have h4 : ((if j = 0 then (0 : Fin 4) else 3 : Fin 4) : ℕ) < 4 := Fin.isLt _
    simp only [Nat.reducePow] at this ⊢
    omega)]

/-- `σ_v` at the position of the `ṽ`-cell `(r, j)`: its successor's label. -/
theorem hv5 (r : Kc5Deployed.R5) (j : Fin 2) :
    (tablePoly svTab).eval ((r : K) + if j = 0 then 0 else 1) =
      Kc5Circuit.halfLabel (Kc5Deployed.idx (Kc5Deployed.sigma5 (r, if j = 0 then 2 else 1))) := by
  rw [pos_eq, sv_eval_point (rowIdx_lt' r j), Kc5Deployed.idx_sigma5]
  have he : Kc5Deployed.idx (r, if j = 0 then (2 : Fin 4) else 1) =
      PcsQuotient5.cellAt ((2 * Kc5Deployed.rowIdx r + j) ^^^ 1) 1 := by
    rw [Kc5Deployed.idx_eq]
    fin_cases j
    · simp [cellAt_one_odd]
    · simp [xor_one_odd, cellAt_one_even]
  rw [he, sigma_label (by
    have := rowIdx_lt' r j
    fin_cases j
    · simp [cellAt_one_odd]; omega
    · simp [xor_one_odd, cellAt_one_even]; omega)]

theorem index5_hu (r : deployedParams5.R') (j : Fin 2) :
    (tablePoly suTab).eval (Kc5.pos deployedParams5 r j) =
      deployedParams5.ℓ (deployedParams5.wiring.σ (Kc5.uCell deployedParams5 r j)) :=
  (hu5 r j).trans (Kc5Deployed.deployedParams5_ℓ _).symm

theorem index5_hv (r : deployedParams5.R') (j : Fin 2) :
    (tablePoly svTab).eval (Kc5.pos deployedParams5 r j) =
      deployedParams5.ℓ (deployedParams5.wiring.σ (Kc5.vCell deployedParams5 r j)) :=
  (hv5 r j).trans (Kc5Deployed.deployedParams5_ℓ _).symm

/-- **The index of the deployed instance**: `σ_u`, `σ_v` read off the committed wiring table. -/
noncomputable def index5 : Kc5.Index deployedParams5 :=
  ⟨tablePoly suTab, tablePoly svTab, index5_hu, index5_hv, natDegree_tablePoly_lt_T' suTab,
    natDegree_tablePoly_lt_T' svTab⟩

theorem index5_sigmaU : index5.sigmaU = tablePoly suTab := by rw [index5]
theorem index5_sigmaV : index5.sigmaV = tablePoly svTab := by rw [index5]

end PcsBridge5

/-- info: 'PcsBridge5.index5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsBridge5.index5
