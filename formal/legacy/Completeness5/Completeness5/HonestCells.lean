-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): the deployed index's and the honest first message's arrays, read in the
-- novel basis over `T'`, are `Kc5`'s index and first message on the deployed instance (`IndexIface`, `CellsIface`).
import Completeness5.Iface
import E2ECompleteness.PcsHBasis
import E2ECompleteness.PcsNovelDiv

/-!
# The index and the honest cells, read in the novel basis

On the deployed instance `P5` (WP-K1's `Kc5Deployed.deployedParams5`: row `r` at `point (2r)`, `T' = {point j :
j < 2^23}`, cell `(y, role)` numbered `4 · rowIdx y + role`):

* `novK_coefficients_eval`: `novK (coefficients 23 0 v)` at `point j` is `v`'s entry `j` (`coefficients`
  interpolates, read over `K`);
* `gOf_u_eval_point`, `gOf_v_eval_point`: `ũ(point j)` is the padded cell `cellAt j 0`, `ṽ(point j)` the cell
  `cellAt j 1` (v5c: row `r`'s `X, Y, C, V` are `ũ(y), ṽ(y), ṽ(y + 1), ũ(y + 1)`, `y = point (2r)`);
  `honestCells_getD`: the padded cells are WP-K1's `Kc5Circuit.cells5` by number;
* **`cells_gOf`**: the cells `Kc5.cells` reads off the honest first message are WP-K1's `honestCells5`, hence
  **`cellsIface : CellsIface`** (`sat_honest_deployed5`);
* `sigmaU5_eval_point`, `sigmaV5_eval_point`: `σ_u(point j)`, `σ_v(point j)` are the labels (`half::label`) of the
  successors of cells `cellAt j 0` and `cellAt (j ⊕ 1) 1` under the Statement's `paddedSigma` (`hc5.sigma`);
* **`indexIface_of`**: given `PaddedSigmaAgrees` (the Statement's `paddedSigma`, the Rust's splice loop, equals
  WP-K1's `sigP` below `2^24`: the check `kc5-dump-circuit` evaluates), `σ_u, σ_v` are an index of `P5`
  (`IndexIface`).
-/

open Polynomial
open LeanVM.Parameters LeanVM.Protocol
open PcsQuotient PcsQuotient.Domain

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership
  PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5.C5

/-! ## The novel basis over `K` -/

/-- The novel basis over `K` at a point: `Σ_j X_j(x) f_j`. -/
theorem nov_eval_K (m : ℕ) (f : ℕ → K) (x : K) :
    (E2ECompleteness.Pcs.Novel.nov 0 m f).eval x = ∑ j ∈ Finset.range (2 ^ m), Bridge.Ntt.X m j x * f j := by
  unfold E2ECompleteness.Pcs.Novel.nov E2ECompleteness.Pcs.Novel.basisAt
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, eval_C, eval_prod, mul_comm]
  congr 1
  unfold Bridge.Ntt.X
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [zero_add, QuotientSecurity.digitPoly_eval]; rfl
  · exact eval_one

/-- **`coefficients` interpolates, over `K`**: `novK (coefficients 23 0 v)` at `point j` is `v`'s entry `j`. -/
theorem novK_coefficients_eval (v : Array K) (hv : v.size = 2 ^ 23) {j : ℕ} (hj : j < 2 ^ 23) :
    (novK (coefficients 23 0 v)).eval (point j) = v.getD j 0 := by
  have hs : (coefficients 23 0 v).size = 2 ^ 23 := by rw [Bridge.Ntt.coefficients_size, hv]
  have h := Bridge.Ntt.values_getD_K (E2ECompleteness.Pcs.H.cantorUpTo (m := 23) (by norm_num))
    (by unfold basisSize; omega) 0 _ hs hj
  rw [Bridge.Ntt.values_coefficients_K 23 0 v hv, zero_add] at h
  unfold novK
  rw [nov_eval_K, h]

theorem natDegree_novK_lt (a : Array K) : (novK a).natDegree < 2 ^ 23 :=
  E2ECompleteness.Pcs.Novel.natDegree_nov_lt 23 _

/-! ## The deployed half circuit's sizes -/

private theorem hc5_eq : hc5 = HalfCircuit.of (membership5 22) := rfl

private theorem of_usedRows (c : Circuit) : (HalfCircuit.of c).usedRows = c.usedRows := rfl

private theorem of_cellVars (c : Circuit) : (HalfCircuit.of c).cellVars = c.logRows + 2 := rfl

private theorem hc5_cellVars : hc5.cellVars = 24 := by
  rw [hc5_eq, of_cellVars, membership5_logRows]

private theorem hc5_usedRows : hc5.usedRows = Kc5Circuit.usedR := by
  rw [hc5_eq, of_usedRows]; exact membership5_usedRows

private theorem fst_mk' (a b : Array K) : (a, b).1 = a := rfl

private theorem snd_mk' (a b : Array K) : (a, b).2 = b := rfl

private theorem wmsg_u (a b : K[X]) : (Kc5.WMsg.mk a b).u = a := rfl

private theorem wmsg_v (a b : K[X]) : (Kc5.WMsg.mk a b).v = b := rfl

private theorem cellsOf5_eq (w : Secret) : cellsOf5 w = ((membership 22).cells (membershipInputs w)).mapIdx fun i v ↦
    if i = 37 ∨ i = 41 then 0 else if i = 39 then 1 else if i = 43 then three else v := rfl

theorem cellsOf5_size (w : Secret) : (cellsOf5 w).size = 2 ^ 24 := by
  rw [cellsOf5_eq, Array.size_mapIdx]
  unfold Circuit.cells
  rw [Array.size_ofFn, Kc3Closed.rows_size]; norm_num

theorem columnCoeffs_eq (c : HalfCircuit) (hcv : c.cellVars = 24) (cells : Array K) :
    columnCoeffs c cells =
      (coefficients 23 0 (Array.ofFn (n := 2 ^ 23) fun j ↦ cells.getD (cellAt j.val 0) 0),
       coefficients 23 0 (Array.ofFn (n := 2 ^ 23) fun j ↦ cells.getD (cellAt j.val 1) 0)) := by
  unfold columnCoeffs
  rw [hcv]

theorem sigmaVals_eq (c : HalfCircuit) (hcv : c.cellVars = 24) :
    c.sigmaVals =
      (Array.ofFn (n := 2 ^ 23) fun j ↦ halfLabel (c.sigma.getD (cellAt j.val 0) 0) (2 ^ 24),
       Array.ofFn (n := 2 ^ 23) fun j ↦ halfLabel (c.sigma.getD (cellAt (j.val ^^^ 1) 1) 0) (2 ^ 24)) := by
  unfold HalfCircuit.sigmaVals
  rw [hcv]
  rfl

theorem sigmaCoeffs_eq (c : HalfCircuit) (hcv : c.cellVars = 24) :
    c.sigmaCoeffs =
      (coefficients 23 0 (Array.ofFn (n := 2 ^ 23) fun j ↦ halfLabel (c.sigma.getD (cellAt j.val 0) 0) (2 ^ 24)),
       coefficients 23 0 (Array.ofFn (n := 2 ^ 23) fun j ↦ halfLabel (c.sigma.getD (cellAt (j.val ^^^ 1) 1) 0) (2 ^ 24))) := by
  unfold HalfCircuit.sigmaCoeffs
  rw [sigmaVals_eq c hcv, hcv]

private theorem getD_ofFn {n : ℕ} (f : Fin n → K) {j : ℕ} (hj : j < n) : (Array.ofFn f).getD j 0 = f ⟨j, hj⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hj]

/-! ## The honest cells -/

/-- The run's padding is WP-K1's `padAt`. -/
theorem honestRun_pad (coins : V5zCore.Coins5) (k : ℕ) :
    (honestRun coins).pad k = Kc5Deployed.padAt coins.pad k := rfl

/-- `padCells` by number: a padding row's cells from its words (WP-K1's `padCell`), else the circuit's. -/
theorem padCells_getD (c : HalfCircuit) (cells₀ : Array K) (coins : RunCoins) {i : ℕ} (hi : i < cells₀.size) :
    (padCells c cells₀ coins).getD i 0 =
      if c.usedRows ≤ i / 4 then Kc5Circuit.padCell (coins.pad (i / 4 - c.usedRows)) (i % 4)
      else cells₀.getD i 0 := by
  unfold padCells
  rw [getD_ofFn _ hi]
  dsimp only
  split_ifs with h
  · unfold Kc5Circuit.padCell
    have h4 : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with h | h | h | h <;>
      simp [h, PcsQuotient.gateK]
  · rfl

theorem patch_getD (a : Array K) {c : ℕ} (hs : c < a.size) :
    (a.mapIdx fun i v ↦
      if i = 37 ∨ i = 41 then 0 else if i = 39 then 1 else if i = 43 then three else v).getD c 0 =
      if c = 37 ∨ c = 41 then 0 else if c = 39 then 1 else if c = 43 then three else a.getD c 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx, Array.getElem?_eq_getElem hs,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs]
  simp

/-- **v5c's circuit's cells** are today's but for the `Y` and `V` cells of anchors `9`, `10` (`Kc5Circuit.cells5`). -/
theorem cellsOf5_getD (w : Secret) {c : ℕ} (hc : c < 4 * Kc5Circuit.usedR) :
    (cellsOf5 w).getD c 0 =
      if c = 37 ∨ c = 41 then 0 else if c = 39 then 1 else if c = 43 then three
        else ((membership 22).cells (membershipInputs w)).getD c 0 := by
  have hs : c < ((membership 22).cells (membershipInputs w)).size := by
    unfold Circuit.cells
    rw [Array.size_ofFn, Kc3Closed.rows_size]
    have := Kc5Circuit.usedR_le; omega
  rw [cellsOf5_eq]
  exact patch_getD _ hs

/-- **The padded cells by number** are WP-K1's `cells5`. -/
theorem honestCells_getD (w : Secret) (coins : V5zCore.Coins5) {c : ℕ} (hc : c < 2 ^ 24) :
    (honestCells w coins).getD c 0 = Kc5Circuit.cells5 w (Kc5Deployed.padAt coins.pad) c := by
  unfold honestCells
  rw [padCells_getD _ _ _ (by rw [cellsOf5_size]; omega), hc5_usedRows]
  unfold Kc5Circuit.cells5
  by_cases hU : c < 4 * Kc5Circuit.usedR
  · simp only [show ¬ Kc5Circuit.usedR ≤ c / 4 by omega, hU, ↓reduceIte]
    exact cellsOf5_getD w hU
  · simp only [show Kc5Circuit.usedR ≤ c / 4 by omega, hU, ↓reduceIte, honestRun_pad]

/-- `cellAt` at an even position: `4r + column`. -/
theorem cellAt_even (r c : ℕ) (hc : c < 2) : cellAt (2 * r) c = 4 * r + c := by
  unfold cellAt
  rw [Nat.and_one_is_mod, show 2 * r % 2 = 0 by omega]
  interval_cases c <;> simp <;> omega

/-- `cellAt` at an odd position: the column swapped. -/
theorem cellAt_odd (r c : ℕ) (hc : c < 2) : cellAt (2 * r + 1) c = 4 * r + 2 + (1 - c) := by
  unfold cellAt
  rw [Nat.and_one_is_mod, show (2 * r + 1) % 2 = 1 by omega]
  interval_cases c <;> simp <;> omega

/-- **`ũ` at `point j`** is the padded cell `cellAt j 0`. -/
theorem gOf_u_eval_point (w : Secret) (coins : V5zCore.Coins5) {j : ℕ} (hj : j < 2 ^ 23) :
    (gOf w coins).u.eval (point j) = (honestCells w coins).getD (cellAt j 0) 0 := by
  rw [gOf, wmsg_u, honestUV, columnCoeffs_eq hc5 hc5_cellVars, fst_mk', novK_coefficients_eval _ (Array.size_ofFn) hj, getD_ofFn _ hj]

/-- **`ṽ` at `point j`** is the padded cell `cellAt j 1`. -/
theorem gOf_v_eval_point (w : Secret) (coins : V5zCore.Coins5) {j : ℕ} (hj : j < 2 ^ 23) :
    (gOf w coins).v.eval (point j) = (honestCells w coins).getD (cellAt j 1) 0 := by
  rw [gOf, wmsg_v, honestUV, columnCoeffs_eq hc5 hc5_cellVars, snd_mk', novK_coefficients_eval _ (Array.size_ofFn) hj, getD_ofFn _ hj]

theorem vec4_zero {α : Type*} (a b c d : α) (h : 0 < 4) : (![a, b, c, d] : Fin 4 → α) ⟨0, h⟩ = a := rfl
theorem vec4_one {α : Type*} (a b c d : α) (h : 1 < 4) : (![a, b, c, d] : Fin 4 → α) ⟨1, h⟩ = b := rfl
theorem vec4_two {α : Type*} (a b c d : α) (h : 2 < 4) : (![a, b, c, d] : Fin 4 → α) ⟨2, h⟩ = c := rfl
theorem vec4_three {α : Type*} (a b c d : α) (h : 3 < 4) : (![a, b, c, d] : Fin 4 → α) ⟨3, h⟩ = d := rfl

set_option maxRecDepth 20000 in
/-- The cells of the honest first message, cell by cell. -/
theorem cells_gOf_apply (w : Secret) (coins : V5zCore.Coins5) (i : V5zCore.Kc5.Cell Kc5Deployed.R5) :
    Kc5.cells P5 (gOf w coins) i = Kc5Deployed.honestCells5 w coins.pad i := by
  obtain ⟨y, j⟩ := i
  have hy : point (2 * Kc5Deployed.rowIdx y) = y.1 := Kc5Deployed.point_rowIdx y
  have hr := Kc5Deployed.rowIdx_lt y
  have hy1 : point (2 * Kc5Deployed.rowIdx y + 1) = y.1 + 1 := by
    rw [Kc5Circuit.point_two_mul_add_one, hy]
  unfold Kc5Deployed.honestCells5
  rw [Kc5Deployed.idx_eq]
  unfold Kc5.cells
  dsimp only
  fin_cases j
  · refine (vec4_zero _ _ _ _ _).trans ?_
    have h := gOf_u_eval_point w coins (j := 2 * Kc5Deployed.rowIdx y) (by omega)
    rw [hy] at h
    rw [h, cellAt_even _ _ (by norm_num), honestCells_getD _ _ (by omega)]
  · refine (vec4_one _ _ _ _ _).trans ?_
    have h := gOf_v_eval_point w coins (j := 2 * Kc5Deployed.rowIdx y) (by omega)
    rw [hy] at h
    rw [h, cellAt_even _ _ (by norm_num), honestCells_getD _ _ (by omega)]
  · refine (vec4_two _ _ _ _ _).trans ?_
    have h := gOf_v_eval_point w coins (j := 2 * Kc5Deployed.rowIdx y + 1) (by omega)
    rw [hy1] at h
    rw [h, cellAt_odd _ _ (by norm_num), honestCells_getD _ _ (by omega)]
    rfl
  · refine (vec4_three _ _ _ _ _).trans ?_
    have h := gOf_u_eval_point w coins (j := 2 * Kc5Deployed.rowIdx y + 1) (by omega)
    rw [hy1] at h
    rw [h, cellAt_odd _ _ (by norm_num), honestCells_getD _ _ (by omega)]
    rfl

/-- **The cells of the honest first message** are WP-K1's honest cells. -/
theorem cells_gOf (w : Secret) (coins : V5zCore.Coins5) :
    Kc5.cells P5 (gOf w coins) = Kc5Deployed.honestCells5 w coins.pad :=
  funext (cells_gOf_apply w coins)

/-- **The honest first message satisfies `P5`** at the statement's pins. -/
theorem cellsIface : CellsIface := fun _ _ h coins => by
  rw [cells_gOf]
  exact Kc5Deployed.sat_honest_deployed5 h coins.pad

/-! ## The index -/

/-- **`σ_u` at `point j`**: the label of the successor of cell `cellAt j 0`. -/
theorem sigmaU5_eval_point {j : ℕ} (hj : j < 2 ^ 23) :
    sigmaU5.eval (point j) = halfLabel (hc5.sigma.getD (cellAt j 0) 0) (2 ^ 24) := by
  rw [sigmaU5, sigmaCoeffs_eq hc5 hc5_cellVars, fst_mk', novK_coefficients_eval _ (Array.size_ofFn) hj, getD_ofFn _ hj]

/-- **`σ_v` at `point j`**: the label of the successor of cell `cellAt (j ⊕ 1) 1`. -/
theorem sigmaV5_eval_point {j : ℕ} (hj : j < 2 ^ 23) :
    sigmaV5.eval (point j) = halfLabel (hc5.sigma.getD (cellAt (j ^^^ 1) 1) 0) (2 ^ 24) := by
  rw [sigmaV5, sigmaCoeffs_eq hc5 hc5_cellVars, snd_mk', novK_coefficients_eval _ (Array.size_ofFn) hj, getD_ofFn _ hj]

/-- **The Statement's padded wiring is WP-K1's** below `2^24`: `paddedSigma` (the Rust's `half::padded_sigma`,
splicing the padding cells out of today's cycles) and `Kc5Circuit.sigP` (the Statement's `wiring` of the padded
rows) agree, as `kc5-dump-circuit` evaluates. -/
def PaddedSigmaAgrees : Prop := ∀ c < 2 ^ 24, hc5.sigma.getD c 0 = Kc5Circuit.sigP c

/-- The two `half::label`s agree on the cells. -/
theorem column_eq_kc5 (c : ℕ) : column c = Kc5Circuit.column c := by
  unfold column Kc5Circuit.column
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have h1 := @Nat.xor_mod_two_eq_one c (c / 2 ^ 1)
  omega

theorem halfLabel_eq_kc5 {d : ℕ} (hd : d < 2 ^ 24) : halfLabel d (2 ^ 24) = Kc5Circuit.halfLabel d := by
  rw [Kc5Circuit.halfLabel_eq hd]
  unfold halfLabel labelIndex Kc5Circuit.labelIndex
  rw [column_eq_kc5]
  norm_num

private theorem T'_card : P5.T'.card = 2 ^ 23 := by
  rw [Kc5Deployed.deployedParams5_T']
  unfold Kc5Circuit.halfT
  rw [Finset.card_image_of_injOn (fun i hi j hj h => Kc5Circuit.point_injOn (by simp at hi; omega)
    (by simp at hj; omega) h), Finset.card_range]

/-- `σ_u` at a `ũ`-position `y_r + j`. -/
theorem sigma_hu (hP : PaddedSigmaAgrees) (r : P5.R') (j : Fin 2) :
    sigmaU5.eval (Kc5.pos P5 r j) = P5.ℓ (P5.wiring.σ (Kc5.uCell P5 r j)) := by
  have hy : point (2 * Kc5Deployed.rowIdx r) = r.1 := Kc5Deployed.point_rowIdx r
  have hr := Kc5Deployed.rowIdx_lt r
  have hy1 : point (2 * Kc5Deployed.rowIdx r + 1) = r.1 + 1 := by
    rw [Kc5Circuit.point_two_mul_add_one, hy]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · have e : Kc5.pos P5 r 0 = point (2 * Kc5Deployed.rowIdx r) := by
      rw [hy]; simp [Kc5.pos]
    have ei : cellAt (2 * Kc5Deployed.rowIdx r) 0 = Kc5Deployed.idx (r, 0) := by
      rw [Kc5Deployed.idx_eq, cellAt_even _ _ (by norm_num)]; simp
    rw [e, sigmaU5_eval_point (by omega), ei, hP _ (by have := Kc5Deployed.idx_lt (r, 0); omega),
      halfLabel_eq_kc5 (by have := Kc5Circuit.sigP_lt (Kc5Deployed.idx_lt (r, 0)); omega),
      ← Kc5Deployed.idx_sigma5, ← Kc5Deployed.label_eq_halfLabel]
    rfl
  · have e : Kc5.pos P5 r 1 = point (2 * Kc5Deployed.rowIdx r + 1) := by
      rw [hy1]; simp [Kc5.pos]
    have ei : cellAt (2 * Kc5Deployed.rowIdx r + 1) 0 = Kc5Deployed.idx (r, 3) := by
      rw [Kc5Deployed.idx_eq, cellAt_odd _ _ (by norm_num)]; simp
    rw [e, sigmaU5_eval_point (by omega), ei, hP _ (by have := Kc5Deployed.idx_lt (r, 3); omega),
      halfLabel_eq_kc5 (by have := Kc5Circuit.sigP_lt (Kc5Deployed.idx_lt (r, 3)); omega),
      ← Kc5Deployed.idx_sigma5, ← Kc5Deployed.label_eq_halfLabel]
    rfl

/-- `σ_v` at a `ṽ`-position `y_r + j`. -/
theorem sigma_hv (hP : PaddedSigmaAgrees) (r : P5.R') (j : Fin 2) :
    sigmaV5.eval (Kc5.pos P5 r j) = P5.ℓ (P5.wiring.σ (Kc5.vCell P5 r j)) := by
  have hy : point (2 * Kc5Deployed.rowIdx r) = r.1 := Kc5Deployed.point_rowIdx r
  have hr := Kc5Deployed.rowIdx_lt r
  have hy1 : point (2 * Kc5Deployed.rowIdx r + 1) = r.1 + 1 := by
    rw [Kc5Circuit.point_two_mul_add_one, hy]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · have e : Kc5.pos P5 r 0 = point (2 * Kc5Deployed.rowIdx r) := by
      rw [hy]; simp [Kc5.pos]
    have hx : (2 * Kc5Deployed.rowIdx r) ^^^ 1 = 2 * Kc5Deployed.rowIdx r + 1 :=
      Nat.xor_one_of_even ⟨_, (two_mul _)⟩
    have ei : cellAt ((2 * Kc5Deployed.rowIdx r) ^^^ 1) 1 = Kc5Deployed.idx (r, 2) := by
      rw [hx, Kc5Deployed.idx_eq, cellAt_odd _ _ (by norm_num)]; simp
    rw [e, sigmaV5_eval_point (by omega), ei, hP _ (by have := Kc5Deployed.idx_lt (r, 2); omega),
      halfLabel_eq_kc5 (by have := Kc5Circuit.sigP_lt (Kc5Deployed.idx_lt (r, 2)); omega),
      ← Kc5Deployed.idx_sigma5, ← Kc5Deployed.label_eq_halfLabel]
    rfl
  · have e : Kc5.pos P5 r 1 = point (2 * Kc5Deployed.rowIdx r + 1) := by
      rw [hy1]; simp [Kc5.pos]
    have hx : (2 * Kc5Deployed.rowIdx r + 1) ^^^ 1 = 2 * Kc5Deployed.rowIdx r := by
      rw [Nat.xor_one_of_odd ⟨_, rfl⟩]; omega
    have ei : cellAt ((2 * Kc5Deployed.rowIdx r + 1) ^^^ 1) 1 = Kc5Deployed.idx (r, 1) := by
      rw [hx, Kc5Deployed.idx_eq, cellAt_even _ _ (by norm_num)]; simp
    rw [e, sigmaV5_eval_point (by omega), ei, hP _ (by have := Kc5Deployed.idx_lt (r, 1); omega),
      halfLabel_eq_kc5 (by have := Kc5Circuit.sigP_lt (Kc5Deployed.idx_lt (r, 1)); omega),
      ← Kc5Deployed.idx_sigma5, ← Kc5Deployed.label_eq_halfLabel]
    rfl

/-- **The deployed index** (given `PaddedSigmaAgrees`): `σ_u = sigmaU5`, `σ_v = sigmaV5`. -/
noncomputable def index5 (hP : PaddedSigmaAgrees) : Kc5.Index P5 where
  sigmaU := sigmaU5
  sigmaV := sigmaV5
  hu := sigma_hu hP
  hv := sigma_hv hP
  hdu := by rw [T'_card]; exact natDegree_novK_lt _
  hdv := by rw [T'_card]; exact natDegree_novK_lt _

/-- **An index of `P5` with the deployed `σ_u, σ_v`**, given `PaddedSigmaAgrees`. -/
theorem indexIface_of (hP : PaddedSigmaAgrees) : IndexIface :=
  ⟨index5 hP, by simp only [index5], by simp only [index5]⟩

end PcsQuotient5.C5

/-- info: 'PcsQuotient5.C5.novK_coefficients_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.novK_coefficients_eval

/-- info: 'PcsQuotient5.C5.cells_gOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.cells_gOf

/-- info: 'PcsQuotient5.C5.cellsIface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.cellsIface

/-- info: 'PcsQuotient5.C5.indexIface_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.indexIface_of
