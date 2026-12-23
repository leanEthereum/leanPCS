-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): `h` of the honest prover (`hCoeffs`) on the deployed instance, after
-- `formal/EndToEnd/Completeness/E2ECompleteness/PcsHHonest.lean` (`top_eq_sum`, `sum_h_zero`) for today's protocol.
import Completeness5.Iface
import E2ECompleteness.PcsHBasis
import E2ECompleteness.PcsHInstance
import Kc5.Identity
import E2ECompleteness.PcsHHonest

/-!
# `h` of the honest prover (`HIface`)

`hCoeffs hc5 cells α` is the coefficients (novel basis over `T' = span(β₀ … β₂₂)`, `n' = 2^23`) of the values
`(D_u ṽ⁺ S_v + D_v ũ S_u) / (D_u D_v)` at the points `y = B(j)`, `j < n'` (v5c: `ṽ⁺(y) = ṽ(y + 1)`,
`D_v = (α + y + 1 + γ)(α + σ_v)`). So:

* the bridges (`novK_coefficients_eval`, `novE_coefficients_eval`): `coefficients 23 0` interpolates, in `K` and in
  `E`; `sigmaU5_eval_point`, `sigmaV5_eval_point`, `gOf_u_eval_point`, `gOf_v_eval_point`, `honestH_eval_point`:
  `σ_u, σ_v, ũ, ṽ, h` at `B(p)`;
* the labels are in `labelsE` (`ofK_label_mem`), so off them `D(c) ≠ 0` for every cell;
* **`h_identity`**: on `T'`, `h D_u D_v = ũ S_u D_v + ṽ⁺ S_v D_u`, for every index with the deployed `σ_u, σ_v`;
* **`honestH_top`**: `h`'s top coefficient is `Σ_{T'} h` (`top_eq_sum23`), which is the copy part `A(α)`
  (`Kc5.sum_eq_A_add_Y3B` with no errors), zero since the honest cells satisfy `P5` (`CellsIface`);
* **`hIface_of`**: `CellsIface → IndexIface → HIface`.
-/

open Finset Polynomial
open LeanVM.Parameters PcsQuotient PcsQuotient.Domain
open V5zCore.Kc5 (Params Cell)

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder Kc3Circuit.membershipBuild PcsQuotient.membership
  PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5.C5

/-! ## Sizes -/

private theorem hc5_cellVars : hc5.cellVars = 24 := by
  show (membership5 22).logRows + 2 = 24
  rw [membership5_logRows]

private theorem sigmaVals_fst_size : hc5.sigmaVals.1.size = 2 ^ 23 := by
  show (Array.ofFn (n := 2 ^ hc5.cellVars / 2) _).size = _
  rw [Array.size_ofFn, hc5_cellVars]
  norm_num

private theorem sigmaVals_snd_size : hc5.sigmaVals.2.size = 2 ^ 23 := by
  show (Array.ofFn (n := 2 ^ hc5.cellVars / 2) _).size = _
  rw [Array.size_ofFn, hc5_cellVars]
  norm_num

/-! ## `coefficients` interpolates -/

private theorem map_digitPoly (k : ℕ) :
    (QuotientSecurity.digitPoly k : K[X]).map (algebraMap K E) = QuotientSecurity.digitPoly k := by
  induction k with
  | zero => simp [QuotientSecurity.digitPoly]
  | succ k ih => rw [QuotientSecurity.digitPoly, QuotientSecurity.digitPoly, Polynomial.map_comp, ih]; simp

private theorem mapE_novK (a : Array K) :
    Kc5.mapE (E := E) (novK a) = E2ECompleteness.Pcs.Novel.nov 0 23 fun j => ofK (a.getD j 0) := by
  unfold novK E2ECompleteness.Pcs.Novel.nov E2ECompleteness.Pcs.Novel.basisAt
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, apply_ite,
    Polynomial.map_one, map_digitPoly]
  rfl

/-- **`coefficients 23 0` over `K` interpolates.** -/
private theorem novK_coefficients_eval (v : Array K) (hv : v.size = 2 ^ 23) {p : ℕ} (hp : p < 2 ^ 23) :
    (novK (coefficients 23 0 v)).eval (point p) = v.getD p 0 := by
  apply Kc5Deployed.ofK_injective
  have h := E2ECompleteness.Pcs.H.nov_coefficients_K (m := 23) (by norm_num) 0 v hv hp
  rw [zero_add] at h
  rw [← h, ← mapE_novK]
  exact (Kc5.mapE_eval (K := K) (E := E) _ _).symm

/-- **`coefficients 23 0` over `E` interpolates.** -/
private theorem novE_coefficients_eval (v : Array E) (hv : v.size = 2 ^ 23) {p : ℕ} (hp : p < 2 ^ 23) :
    (novE (coefficients 23 0 v)).eval (ofK (point p)) = v.getD p 0 := by
  have h := E2ECompleteness.Pcs.H.nov_coefficients (m := 23) (by norm_num) 0 v hv hp
  rw [zero_add] at h
  exact h

/-! ## The index and the first message at `B(p)` -/

private theorem sigmaU5_eval_point {p : ℕ} (hp : p < 2 ^ 23) : sigmaU5.eval (point p) = hc5.sigmaVals.1.getD p 0 := by
  have e : sigmaU5 = novK (coefficients 23 0 hc5.sigmaVals.1) := by
    show novK (coefficients (hc5.cellVars - 1) 0 hc5.sigmaVals.1) = _
    rw [hc5_cellVars]
  rw [e, novK_coefficients_eval _ sigmaVals_fst_size hp]

private theorem sigmaV5_eval_point {p : ℕ} (hp : p < 2 ^ 23) : sigmaV5.eval (point p) = hc5.sigmaVals.2.getD p 0 := by
  have e : sigmaV5 = novK (coefficients 23 0 hc5.sigmaVals.2) := by
    show novK (coefficients (hc5.cellVars - 1) 0 hc5.sigmaVals.2) = _
    rw [hc5_cellVars]
  rw [e, novK_coefficients_eval _ sigmaVals_snd_size hp]

private theorem lt_two_pow_23 {p : ℕ} (hp : p < 2 ^ 23) : p < 8388608 := lt_of_lt_of_eq hp (by norm_num)

/-- `coefficients k 0` of values `f j` (`k = 23`) at `B(p)`, over `K`. -/
private theorem novK_ofFn_eval (k : ℕ) (hk : k = 23) (f : ℕ → K) {p : ℕ} (hp : p < 2 ^ 23) :
    (novK (coefficients k 0 (Array.ofFn (n := 2 ^ k) fun j ↦ f j.val))).eval (point p) = f p := by
  subst hk
  rw [novK_coefficients_eval _ Array.size_ofFn hp]
  simp [Array.getD, lt_two_pow_23 hp]

/-- `coefficients k 0` of values `f j` (`k = 23`) at `B(p)`, over `E`. -/
private theorem novE_ofFn_eval (k : ℕ) (hk : k = 23) (f : ℕ → E) {p : ℕ} (hp : p < 2 ^ 23) :
    (novE (coefficients k 0 (Array.ofFn (n := 2 ^ k) fun j ↦ f j.val))).eval (ofK (point p)) = f p := by
  subst hk
  rw [novE_coefficients_eval _ Array.size_ofFn hp]
  simp [Array.getD, lt_two_pow_23 hp]

private theorem h23 : hc5.cellVars - 1 = 23 := by rw [hc5_cellVars]

/-- `h`'s value at position `j` (`hCoeffs`). -/
private noncomputable def hVal (c : HalfCircuit) (cells : Array K) (α : E) (j : ℕ) : E :=
  (pairD α (point j) (c.sigmaVals.1.getD j 0) *
      ofK (cells.getD (cellAt (j ^^^ 1) 1) 0 *
        (point j + (point (2 ^ (c.cellVars - 1)) + 1) + c.sigmaVals.2.getD j 0)) +
    pairD α (point j + (point (2 ^ (c.cellVars - 1)) + 1)) (c.sigmaVals.2.getD j 0) *
      ofK (cells.getD (cellAt j 0) 0 * (point j + c.sigmaVals.1.getD j 0))) *
    (pairD α (point j) (c.sigmaVals.1.getD j 0) *
      pairD α (point j + (point (2 ^ (c.cellVars - 1)) + 1)) (c.sigmaVals.2.getD j 0))⁻¹

private theorem hCoeffs_eq (c : HalfCircuit) (cells : Array K) (α : E) :
    hCoeffs c cells α =
      coefficients (c.cellVars - 1) 0 (Array.ofFn (n := 2 ^ (c.cellVars - 1)) fun j ↦ hVal c cells α j.val) :=
  rfl

private theorem columnCoeffs_fst (c : HalfCircuit) (cells : Array K) :
    (columnCoeffs c cells).1 =
      coefficients (c.cellVars - 1) 0 (Array.ofFn (n := 2 ^ (c.cellVars - 1)) fun j ↦ cells.getD (cellAt j.val 0) 0) :=
  rfl

private theorem columnCoeffs_snd (c : HalfCircuit) (cells : Array K) :
    (columnCoeffs c cells).2 =
      coefficients (c.cellVars - 1) 0
        (Array.ofFn (n := 2 ^ (c.cellVars - 1)) fun j ↦ cells.getD (cellAt j.val 1) 0) :=
  rfl

/-- `B(p) + 1 = B(p ⊕ 1)`. -/
private theorem point_add_one_xor (p : ℕ) : point p + 1 = point (p ^^^ 1) := by
  have h2 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rcases Nat.even_or_odd p with he | ho
  · rw [Nat.xor_one_of_even he]
    obtain ⟨H, rfl⟩ := he
    rw [← two_mul, Kc5Circuit.point_two_mul_add_one]
  · rw [Nat.xor_one_of_odd ho]
    obtain ⟨H, rfl⟩ := ho
    have : 2 * H + 1 - 1 = 2 * H := by omega
    rw [this, Kc5Circuit.point_two_mul_add_one, add_assoc, h2, add_zero]

section Honest

variable (w : Secret) (coins : V5zCore.Coins5)

private theorem gOf_u_eq : (gOf w coins).u = novK (columnCoeffs hc5 (honestCells w coins)).1 := by
  unfold gOf honestUV
  dsimp only

private theorem gOf_v_eq : (gOf w coins).v = novK (columnCoeffs hc5 (honestCells w coins)).2 := by
  unfold gOf honestUV
  dsimp only

private theorem gOf_u_eval_point {p : ℕ} (hp : p < 2 ^ 23) :
    (gOf w coins).u.eval (point p) = (honestCells w coins).getD (cellAt p 0) 0 := by
  rw [gOf_u_eq, columnCoeffs_fst]
  exact novK_ofFn_eval (hc5.cellVars - 1) h23 (fun j ↦ (honestCells w coins).getD (cellAt j 0) 0) hp

private theorem gOf_v_eval_point {p : ℕ} (hp : p < 2 ^ 23) :
    (gOf w coins).v.eval (point p) = (honestCells w coins).getD (cellAt p 1) 0 := by
  rw [gOf_v_eq, columnCoeffs_snd]
  exact novK_ofFn_eval (hc5.cellVars - 1) h23 (fun j ↦ (honestCells w coins).getD (cellAt j 1) 0) hp

/-- `ṽ(B(p) + 1)`: the cell `cellAt (p ⊕ 1) 1`. -/
private theorem gOf_vplus_eval_point (w : Secret) (coins : V5zCore.Coins5) {p : ℕ} (hp : p < 2 ^ 23) :
    (gOf w coins).v.eval (point p + 1) = (honestCells w coins).getD (cellAt (p ^^^ 1) 1) 0 := by
  rw [point_add_one_xor]
  exact gOf_v_eval_point w coins (Nat.xor_lt_two_pow (n := 23) hp (by norm_num))

private theorem point_top : point (2 ^ 23) = Kc5Circuit.gammaH := by
  have h := Kc5Circuit.point_add_top (m := 0) (by norm_num)
  rw [zero_add] at h
  rw [h, Kc5Circuit.gammaH]
  have h0 : point 0 = 0 := by
    rw [Kc5Circuit.point_eq_sum_of_lt (M := 0) (by unfold basisSize; norm_num) (by norm_num)]
    simp
  rw [h0, zero_add]

private theorem honestH_eq (α : E) : honestH w coins α = hCoeffs hc5 (honestCells w coins) α := rfl

/-- **`h` at `B(p)`**: the prover's value there. -/
theorem honestH_eval_point (α : E) {p : ℕ} (hp : p < 2 ^ 23) :
    (novE (honestH w coins α)).eval (ofK (point p)) =
      (pairD α (point p) (sigmaU5.eval (point p)) *
          ofK ((gOf w coins).v.eval (point p + 1) * (point p + (Kc5Circuit.gammaH + 1) + sigmaV5.eval (point p))) +
        pairD α (point p + (Kc5Circuit.gammaH + 1)) (sigmaV5.eval (point p)) *
          ofK ((gOf w coins).u.eval (point p) * (point p + sigmaU5.eval (point p)))) *
        (pairD α (point p) (sigmaU5.eval (point p)) *
          pairD α (point p + (Kc5Circuit.gammaH + 1)) (sigmaV5.eval (point p)))⁻¹ := by
  rw [sigmaU5_eval_point hp, sigmaV5_eval_point hp, gOf_u_eval_point w coins hp, gOf_vplus_eval_point w coins hp,
    ← point_top, honestH_eq, hCoeffs_eq, novE_ofFn_eval (hc5.cellVars - 1) h23 _ hp, hVal, h23]

end Honest

/-! ## The labels -/

private theorem ofK_eq_algebraMap (x : K) : (ofK x : E) = algebraMap K E x := rfl

private theorem gamma_P5 : P5.γ = Kc5Circuit.gammaH := rfl

/-- The deployed instance's labels are in `labelsE`. -/
private theorem ofK_label_mem (c : Cell P5.R') : (ofK (P5.ℓ c) : E) ∈ labelsE := by
  have hc : Kc5Deployed.idx c < 2 ^ 24 := by have := Kc5Deployed.idx_lt c; norm_num at this ⊢; omega
  have e : P5.ℓ c = point (Kc5Circuit.labelIndex (Kc5Deployed.idx c)) := by
    rw [← Kc5Circuit.halfLabel_eq hc]
    exact Kc5Deployed.label_eq_halfLabel c
  rw [e]
  exact mem_image_of_mem _ (mem_range.mpr (Kc5Circuit.labelIndex_lt hc))

/-- Off the labels, `α + ℓ c ≠ 0` for every cell. -/
private theorem ne_label {α : E} (hα : α ∉ labelsE) (c : Cell P5.R') : α + algebraMap K E (P5.ℓ c) ≠ 0 := by
  intro h
  have e := CharTwo.add_eq_zero.mp h
  exact hα (e ▸ ofK_label_mem c)

/-! ## The positions of `T'` -/

private theorem exists_pos {y : K} (hy : y ∈ P5.T') : ∃ r j, Kc5.pos P5 r j = y := by
  unfold V5zCore.Kc5.Params.T' at hy
  rcases mem_union.mp hy with h | h
  · exact ⟨⟨y, h⟩, 0, by simp [Kc5.pos]⟩
  · obtain ⟨r, hr, rfl⟩ := mem_image.mp h
    exact ⟨⟨r, hr⟩, 1, by simp [Kc5.pos]⟩

private theorem exists_point {y : K} (hy : y ∈ P5.T') : ∃ p < 2 ^ 23, point p = y := by
  rw [Kc5Deployed.deployedParams5_T'] at hy
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
  exact ⟨p, mem_range.mp hp, rfl⟩

/-! ## The identity on `T'` -/

section Identity

variable (w : Secret) (coins : V5zCore.Coins5)

private theorem eDu_point (α : E) (I : Kc5.Index P5) (hU : I.sigmaU = sigmaU5) (p : ℕ) :
    (Kc5.DuPoly I α).eval (algebraMap K E (point p)) = pairD α (point p) (sigmaU5.eval (point p)) := by
  rw [Kc5.DuPoly, hU, pairD, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Kc5.mapE_eval]
  rfl

private theorem eDv_point (α : E) (I : Kc5.Index P5) (hV : I.sigmaV = sigmaV5) (p : ℕ) :
    (Kc5.DvPoly I α).eval (algebraMap K E (point p)) =
      pairD α (point p + (Kc5Circuit.gammaH + 1)) (sigmaV5.eval (point p)) := by
  rw [Kc5.DvPoly, hV, pairD]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Kc5.mapE_eval,
    ofK_eq_algebraMap, map_add, map_one, gamma_P5, Polynomial.eval_one]
  ring

private theorem eU_point (I : Kc5.Index P5) (hU : I.sigmaU = sigmaU5) (g : Kc5.WMsg K) (p : ℕ) :
    (Kc5.mapE (g.u * Kc5.SuPoly I)).eval (algebraMap K E (point p)) =
      ofK (g.u.eval (point p) * (point p + sigmaU5.eval (point p))) := by
  rw [Kc5.mapE_eval, Kc5.SuPoly, hU, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X]
  rfl

private theorem eV_point (I : Kc5.Index P5) (hV : I.sigmaV = sigmaV5) (g : Kc5.WMsg K) (p : ℕ) :
    (Kc5.mapE (g.v.comp (X + 1) * Kc5.SvPoly I)).eval (algebraMap K E (point p)) =
      ofK (g.v.eval (point p + 1) * (point p + (Kc5Circuit.gammaH + 1) + sigmaV5.eval (point p))) := by
  rw [Kc5.mapE_eval, Kc5.SvPoly, hV, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, gamma_P5, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  rfl

private theorem alg_cancel (A B X Y : E) (hAB : A * B ≠ 0) :
    (A * Y + B * X) * (A * B)⁻¹ * (A * B) = X * B + Y * A := by
  rw [inv_mul_cancel_right₀ hAB]
  ring

/-- **On `T'`, `h D_u D_v = ũ S_u D_v + ṽ S_v D_u`**, off the labels. -/
theorem h_identity (α : E) (hα : α ∉ labelsE) (I : Kc5.Index P5) (hU : I.sigmaU = sigmaU5)
    (hV : I.sigmaV = sigmaV5) (y : K) (hy : y ∈ P5.T') :
    (novE (honestH w coins α)).eval (algebraMap K E y) *
        ((Kc5.DuPoly I α).eval (algebraMap K E y) * (Kc5.DvPoly I α).eval (algebraMap K E y)) =
      (Kc5.mapE ((gOf w coins).u * Kc5.SuPoly I) * Kc5.DvPoly I α +
        Kc5.mapE ((gOf w coins).v.comp (X + 1) * Kc5.SvPoly I) * Kc5.DuPoly I α).eval (algebraMap K E y) := by
  obtain ⟨r, j, rfl⟩ := exists_pos hy
  have hDu : (Kc5.DuPoly I α).eval (algebraMap K E (Kc5.pos P5 r j)) ≠ 0 := by
    rw [Kc5.Du_eval_pos]; exact Kc5.Dc_ne_zero P5 (ne_label hα) _
  have hDv : (Kc5.DvPoly I α).eval (algebraMap K E (Kc5.pos P5 r j)) ≠ 0 := by
    rw [Kc5.Dv_eval_pos]; exact Kc5.Dc_ne_zero P5 (ne_label hα) _
  obtain ⟨p, hp, hpy⟩ := exists_point (Kc5.pos_mem P5 r j)
  rw [← hpy] at hDu hDv ⊢
  rw [eDu_point α I hU] at hDu
  rw [eDv_point α I hV] at hDv
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, eDu_point α I hU, eDv_point α I hV,
    eU_point I hU, eV_point I hV, ← ofK_eq_algebraMap (point p), honestH_eval_point w coins α hp]
  exact alg_cancel _ _ _ _ (mul_ne_zero hDu hDv)

/-- **`Kc5.Half`'s identity on `T'`** (no errors, `Y³ = 0`) for the honest `h`. -/
theorem identityOnT'_honest (α : E) (hα : α ∉ labelsE) (I : Kc5.Index P5) (hU : I.sigmaU = sigmaU5)
    (hV : I.sigmaV = sigmaV5) :
    Kc5.IdentityOnT' P5 (Kc5.cells P5 (gOf w coins)) (fun _ ↦ 0) (fun _ ↦ 0) α 0
      (fun y ↦ (novE (honestH w coins α)).eval (algebraMap K E y)) := by
  intro r j
  have h := h_identity w coins α hα I hU hV _ (Kc5.pos_mem P5 r j)
  have e1 : (Kc5.mapE ((gOf w coins).u * Kc5.SuPoly I)).eval (algebraMap K E (Kc5.pos P5 r j)) =
      algebraMap K E (Kc5.cells P5 (gOf w coins) (Kc5.uCell P5 r j)) * Kc5.Sc P5 (Kc5.uCell P5 r j) := by
    rw [Kc5.mapE_eval, Polynomial.eval_mul, map_mul, Kc5.Su_eval_pos, Kc5.cells_uCell]
  have e2 : (Kc5.mapE ((gOf w coins).v.comp (X + 1) * Kc5.SvPoly I)).eval (algebraMap K E (Kc5.pos P5 r j)) =
      algebraMap K E (Kc5.cells P5 (gOf w coins) (Kc5.vCell P5 r j)) * Kc5.Sc P5 (Kc5.vCell P5 r j) := by
    rw [Kc5.mapE_eval, Polynomial.eval_mul, map_mul, Kc5.Sv_eval_pos, Kc5.cells_vCell, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, e1, e2, Kc5.Du_eval_pos, Kc5.Dv_eval_pos] at h
  simp only [zero_mul, add_zero]
  exact h

end Identity

/-! ## The top coefficient: `Σ_{T'} h = 0` -/

/-- **The top coefficient of `2^23` coefficients is the sum of their polynomial over the cube.** -/
private theorem top_eq_sum23 (a : Array E) :
    a.getD (2 ^ 23 - 1) 0 =
      ∑ x : Fin 23 → Bool, (E2ECompleteness.Pcs.Novel.nov 0 23 fun j ↦ a.getD j 0).eval
        (E2ECompleteness.Pcs.H.BE.point x) := by
  rw [← E2ECompleteness.Pcs.H.tablePoly_idx 23,
    QuotientSecurity.sum_tablePoly E2ECompleteness.Pcs.H.BE (by norm_num), QuotientSecurity.mle_ones,
    E2ECompleteness.Pcs.H.idx_ones]

/-- The cube's points are `T'`'s. -/
private theorem sum_cube_eq_sum_T' (q : E[X]) :
    ∑ x : Fin 23 → Bool, q.eval (E2ECompleteness.Pcs.H.BE.point x) = ∑ y ∈ P5.T', q.eval (algebraMap K E y) := by
  rw [Kc5Deployed.deployedParams5_T', Kc5Circuit.halfT,
    sum_image fun a ha b hb h ↦ Kc5Circuit.point_injOn (lt_trans (mem_range.mp ha) (by norm_num))
      (lt_trans (mem_range.mp hb) (by norm_num)) h]
  refine Finset.sum_bij' (fun x _ ↦ Completeness.idx x) (fun p _ ↦ Completeness.bitsOf 23 p)
    (fun x _ ↦ mem_range.mpr (Completeness.idx_lt x)) (fun _ _ ↦ mem_univ _)
    (fun x _ ↦ Completeness.bitsOf_idx x) (fun p hp ↦ Completeness.idx_bitsOf 23 p (mem_range.mp hp))
    (fun x _ ↦ ?_)
  rw [← ofK_eq_algebraMap, E2ECompleteness.Pcs.H.ofK_point (m := 23) (by norm_num) (Completeness.idx_lt x),
    Completeness.bitsOf_idx]

/-- The copy part vanishes when the values are constant on `σ`'s cycles. -/
private theorem copySum_eq_zero {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [CharP F 2] (a : ι → F)
    (σ : Equiv.Perm ι) (v : ι → F) (hv : ∀ c, v (σ c) = v c) (α : F) : Kc5.copySum a σ v α = 0 := by
  unfold Kc5.copySum
  simp only [mul_add, sum_add_distrib]
  have e : ∑ c, v c * (α + a (σ c))⁻¹ = ∑ c, v c * (α + a c)⁻¹ := by
    rw [← Equiv.sum_comp σ (fun c ↦ v c * (α + a c)⁻¹)]
    simp only [hv]
  rw [e]
  exact CharTwo.add_self_eq_zero _

/-- **`h`'s top coefficient is zero** off the labels, for cells satisfying `P5`. -/
theorem honestH_top (w : Secret) (coins : V5zCore.Coins5) (stmt : Statement)
    (hsat : P5.Sat (Kc5Deployed.stmtOf stmt) (Kc5.cells P5 (gOf w coins))) (I : Kc5.Index P5)
    (hU : I.sigmaU = sigmaU5) (hV : I.sigmaV = sigmaV5) (α : E) (hα : α ∉ labelsE) :
    (honestH w coins α).getD (2 ^ 23 - 1) 0 = 0 := by
  rw [top_eq_sum23, sum_cube_eq_sum_T']
  have hs := Kc5.sum_eq_A_add_Y3B P5 (Kc5.cells P5 (gOf w coins)) (fun _ ↦ 0) (fun _ ↦ 0) α 0
    (fun y ↦ (novE (honestH w coins α)).eval (algebraMap K E y)) (ne_label hα)
    (identityOnT'_honest w coins α hα I hU hV)
  rw [zero_mul, add_zero, copySum_eq_zero (fun c ↦ algebraMap K E (P5.ℓ c)) P5.wiring.σ
    (fun c ↦ algebraMap K E (Kc5.cells P5 (gOf w coins) c)) (fun c ↦ congrArg (algebraMap K E) (hsat.2.1 c)) α] at hs
  exact hs

/-! ## `HIface` -/

theorem honestH_size (w : Secret) (coins : V5zCore.Coins5) (α : E) : (honestH w coins α).size = 2 ^ 23 := by
  rw [honestH_eq, hCoeffs_eq, Bridge.Ntt.coefficients_size, Array.size_ofFn, h23]

/-- **`HIface`** from the honest cells' relation and the deployed index. -/
theorem hIface_of (hC : CellsIface) (hI : IndexIface) : HIface := by
  intro stmt w hrel coins α hα
  obtain ⟨I, hU, hV⟩ := hI
  have hs := hC stmt w hrel coins
  have ht := honestH_top w coins stmt hs I hU hV α hα
  refine ⟨honestH_size w coins α, ht, fun I' hU' hV' y hy ↦ ?_⟩
  have hid := h_identity w coins α hα I' hU' hV' y hy
  exact hid

end PcsQuotient5.C5

/-- info: 'PcsQuotient5.C5.hIface_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.hIface_of

/-- info: 'PcsQuotient5.C5.h_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.h_identity

/-- info: 'PcsQuotient5.C5.honestH_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.honestH_top

/-- info: 'PcsQuotient5.C5.honestH_eval_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.C5.honestH_eval_point
