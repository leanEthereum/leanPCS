-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.Completeness.Quotient.Coset
public import Membership.Completeness.Iface

/-!
# `h` of the honest prover

`hCoefficients deployedIndex u v α` is the coefficients (novel basis over `T' = span(β₀ … β₂₂)`) of the values
`(D_u ṽ⁺ S_v + D_v ũ S_u) / (D_u D_v)` at `y = B(j)`, `j < 2^23` (`hVal`). Off the labels:

* **`h_identity`**: on `T'`, `h D_u D_v = ũ S_u D_v + ṽ⁺ S_v D_u` (`ũ, ṽ` the first message, `σ_u, σ_v` the index);
* **`hTop_eq_zero`**: `h`'s top coefficient is `Σ_{T'} h` (`top_eq_sum`), which is the copy part `A(α)`
  (`Membership.F1.sum_eq_A_add_Y3B` with no error terms), zero for cells satisfying the deployed instance.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial QuotientSecurity

attribute [local irreducible] Spec.Membership.membership

namespace Membership.Completeness.Honest

open Base.Novel

open LeanVM.Parameters Spec.Membership
open Membership.Completeness.Novel Base.Novel
open Membership.Claims (params)
open Base.Ntt (cubeIdx)
open Membership.F1 (Cell)

/-! ## The deployed index -/

theorem deployedIndex_circuit : deployedIndex.circuit = membership logRows := rfl

theorem deployedIndex_sigma : deployedIndex.sigma = paddedSigma (membership logRows) := rfl

theorem deployedIndex_logRows : deployedIndex.circuit.logRows = 22 := by
  rw [deployedIndex_circuit, Membership.Claims.membership_logRows]

/-- The deployed index has `24` variables. -/
theorem deployedIndex_vars : deployedIndex.vars = 24 := by
  have := deployedIndex_logRows
  unfold Index.vars
  omega

/-- `σ_u`'s and `σ_v`'s values on `T'`. -/
noncomputable abbrev sVals : Array K × Array K := sigmaValues 22 (paddedSigma (membership logRows))

/-- The deployed index as F1's. -/
noncomputable abbrev I0 : Membership.F1.Index (params Membership.F0.wiring) :=
  Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma

/-- The deployed half domain. -/
noncomputable abbrev P0 : Membership.F1.Params K := params Membership.F0.wiring

/-- The instance's `σ_u` is the novel-basis polynomial of the deployed `sigmaU`. -/
theorem I0_sigmaU : I0.sigmaU = nov 0 23 (fun j => deployedIndex.sigmaU.getD j 0) := by
  show tablePoly (fun b : Fin 23 → Bool ↦ deployedIndex.sigmaU.getD (cubeIdx b) 0) = _
  exact tablePoly_getD _

/-- The instance's `σ_v` is the novel-basis polynomial of the deployed `sigmaV`. -/
theorem I0_sigmaV : I0.sigmaV = nov 0 23 (fun j => deployedIndex.sigmaV.getD j 0) := by
  show tablePoly (fun b : Fin 23 → Bool ↦ deployedIndex.sigmaV.getD (cubeIdx b) 0) = _
  exact tablePoly_getD _

theorem sigmaU_eval_point {p : ℕ} (hp : p < 2 ^ 23) : I0.sigmaU.eval (point p) = sVals.1.getD p 0 := by
  rw [I0_sigmaU, Membership.Claims.deployedIndex_sigmaU]
  exact coefficients_eval_K sVals.1 (Membership.Claims.sigmaValues_fst_size _) hp

theorem sigmaV_eval_point {p : ℕ} (hp : p < 2 ^ 23) : I0.sigmaV.eval (point p) = sVals.2.getD p 0 := by
  rw [I0_sigmaV, Membership.Claims.deployedIndex_sigmaV]
  exact coefficients_eval_K sVals.2 (Membership.Claims.sigmaValues_snd_size _) hp

/-- The message's `u` is the novel-basis polynomial of the coefficients of the column `u`. -/
theorem msg₁_u (u v : Array K) : (msg₁ u v).u = nov 0 23 (fun j => (coefficients 23 0 u).getD j 0) := by
  show tablePoly (fun b : Fin 23 → Bool ↦ (coefficients 23 0 u).getD (cubeIdx b) 0) = _
  exact tablePoly_getD _

/-- The message's `v` is the novel-basis polynomial of the coefficients of the column `v`. -/
theorem msg₁_v (u v : Array K) : (msg₁ u v).v = nov 0 23 (fun j => (coefficients 23 0 v).getD j 0) := by
  show tablePoly (fun b : Fin 23 → Bool ↦ (coefficients 23 0 v).getD (cubeIdx b) 0) = _
  exact tablePoly_getD _

theorem msg₁_u_eval (u v : Array K) (hu : u.size = 2 ^ 23) {p : ℕ} (hp : p < 2 ^ 23) :
    (msg₁ u v).u.eval (point p) = u.getD p 0 := by
  rw [msg₁_u]; exact coefficients_eval_K u hu hp

theorem msg₁_v_eval (u v : Array K) (hv : v.size = 2 ^ 23) {p : ℕ} (hp : p < 2 ^ 23) :
    (msg₁ u v).v.eval (point p) = v.getD p 0 := by
  rw [msg₁_v]; exact coefficients_eval_K v hv hp

/-- The message's `u` has degree below `2^23`. -/
theorem natDegree_msg₁_u (u v : Array K) : (msg₁ u v).u.natDegree < 2 ^ 23 := by
  rw [msg₁_u]; exact natDegree_nov_lt 23 _

/-- The message's `v` has degree below `2^23`. -/
theorem natDegree_msg₁_v (u v : Array K) : (msg₁ u v).v.natDegree < 2 ^ 23 := by
  rw [msg₁_v]; exact natDegree_nov_lt 23 _

/-! ## `h`'s values -/

/-- `h`'s value at position `j` (`hCoefficients`), `np` positions, `σ`'s values `su`, `sv`. -/
noncomputable def hVal (np : ℕ) (su sv u v : Array K) (α : E) (j : ℕ) : E :=
  (pairD α (point j) (su.getD j 0) * ofK (v.getD (j ^^^ 1) 0 * (point j + gamma1 np + sv.getD j 0)) +
      pairD α (point j + gamma1 np) (sv.getD j 0) * ofK (u.getD j 0 * (point j + su.getD j 0))) *
    (pairD α (point j) (su.getD j 0) * pairD α (point j + gamma1 np) (sv.getD j 0))⁻¹

theorem hCoefficients_eq (index : Index) (u v : Array K) (α : E) :
    hCoefficients index u v α = coefficients (index.vars - 1) 0 (Array.ofFn (n := 2 ^ (index.vars - 1)) fun j ↦
      hVal (2 ^ (index.vars - 1)) (sigmaValues index.circuit.logRows index.sigma).1
        (sigmaValues index.circuit.logRows index.sigma).2 u v α j.val) := rfl

/-- `h`'s coefficients. -/
noncomputable abbrev hC (u v : Array K) (α : E) : Array E := hCoefficients deployedIndex u v α

/-- `h` as a polynomial. -/
noncomputable abbrev hPoly (u v : Array K) (α : E) : E[X] := nov 0 23 fun j => (hC u v α).getD j 0

/-- `hC` has `2^23` coefficients. -/
theorem hC_size (u v : Array K) (α : E) : (hC u v α).size = 2 ^ 23 := by
  rw [hC, hCoefficients_eq, Base.Ntt.coefficients_size, Array.size_ofFn, deployedIndex_vars]

/-- **`h` at `B(p)`**: the prover's value there. -/
theorem hPoly_eval (u v : Array K) (α : E) {p : ℕ} (hp : p < 2 ^ 23) :
    (hPoly u v α).eval (ofK (point p)) = hVal (2 ^ 23) sVals.1 sVals.2 u v α p := by
  have h := ofFn_coefficients_E (deployedIndex.vars - 1) (by rw [deployedIndex_vars])
    (hVal (2 ^ (deployedIndex.vars - 1)) (sigmaValues deployedIndex.circuit.logRows deployedIndex.sigma).1
      (sigmaValues deployedIndex.circuit.logRows deployedIndex.sigma).2 u v α) hp
  rw [← hCoefficients_eq, deployedIndex_vars, deployedIndex_logRows, deployedIndex_sigma] at h
  exact h

/-! ## The labels -/

theorem ne_label {α : E} (hα : α ∉ alphaBad) (c : Cell P0.R') : α + algebraMap K E (P0.ℓ c) ≠ 0 := by
  intro h
  have e : α = algebraMap K E (P0.ℓ c) := CharTwo.add_eq_zero.mp h
  have hc : Membership.F0.idx c < 2 ^ 24 := by have := Membership.F0.idx_lt c; norm_num at this ⊢; omega
  refine hα (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨labelIndex (Membership.F0.idx c) (2 ^ 24),
    Finset.mem_range.mpr (Membership.F0.labelIndex_lt hc), ?_⟩))
  have hl : P0.ℓ c = cellLabel (Membership.F0.idx c) (2 ^ 24) := Membership.Claims.params_ℓ c
  rw [e, hl]
  rfl

/-! ## The identity on `T'` -/

/-- `gamma1 (2^23)` is `γ + 1`. -/
theorem gamma1_eq' : gamma1 (2 ^ 23) = P0.γ + 1 := Membership.Claims.gamma1_eq _

theorem point_add_one (p : ℕ) : point p + 1 = point (p ^^^ 1) := (point_xor_one p).symm

theorem Du_point (α : E) (p : ℕ) (hp : p < 2 ^ 23) :
    (Membership.F1.DuPoly I0 α).eval (algebraMap K E (point p)) = pairD α (point p) (sVals.1.getD p 0) := by
  rw [← sigmaU_eval_point hp]
  simp only [Membership.F1.DuPoly, pairD, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Membership.F1.mapE, map_eval_ofK, algebraMap_apply_eq_ofK]

theorem Dv_point (α : E) (p : ℕ) (hp : p < 2 ^ 23) :
    (Membership.F1.DvPoly I0 α).eval (algebraMap K E (point p)) =
      pairD α (point p + gamma1 (2 ^ 23)) (sVals.2.getD p 0) := by
  rw [← sigmaV_eval_point hp, gamma1_eq']
  simp only [Membership.F1.DvPoly, pairD, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Membership.F1.mapE, map_eval_ofK, algebraMap_apply_eq_ofK, ofK_add]
  ring

theorem U_point (u v : Array K) (hu : u.size = 2 ^ 23) (p : ℕ) (hp : p < 2 ^ 23) :
    (Membership.F1.mapE ((msg₁ u v).u * Membership.F1.SuPoly I0) : E[X]).eval (algebraMap K E (point p)) =
      ofK (u.getD p 0 * (point p + sVals.1.getD p 0)) := by
  rw [← msg₁_u_eval u v hu hp, ← sigmaU_eval_point hp]
  simp only [Membership.F1.mapE, Membership.F1.SuPoly, algebraMap_apply_eq_ofK, map_eval_ofK, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X]

theorem V_point (u v : Array K) (hv : v.size = 2 ^ 23) (p : ℕ) (hp : p < 2 ^ 23) :
    (Membership.F1.mapE ((msg₁ u v).v.comp (X + 1) * Membership.F1.SvPoly I0) : E[X]).eval
        (algebraMap K E (point p)) =
      ofK (v.getD (p ^^^ 1) 0 * (point p + gamma1 (2 ^ 23) + sVals.2.getD p 0)) := by
  rw [← msg₁_v_eval u v hv (xor_one_lt hp (by norm_num)), ← point_add_one, ← sigmaV_eval_point hp, gamma1_eq']
  simp only [Membership.F1.mapE, Membership.F1.SvPoly, algebraMap_apply_eq_ofK, map_eval_ofK, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_one]

/-- **On `T'`, `h D_u D_v = ũ S_u D_v + ṽ⁺ S_v D_u`**, off the labels. -/
theorem h_identity (u v : Array K) (hu : u.size = 2 ^ 23) (hv : v.size = 2 ^ 23) {α : E} (hα : α ∉ alphaBad)
    (r : P0.R') (j : Fin 2) :
    (hPoly u v α).eval (algebraMap K E (Membership.F1.pos P0 r j)) *
        ((Membership.F1.DuPoly I0 α).eval (algebraMap K E (Membership.F1.pos P0 r j)) *
          (Membership.F1.DvPoly I0 α).eval (algebraMap K E (Membership.F1.pos P0 r j))) =
      (Membership.F1.mapE ((msg₁ u v).u * Membership.F1.SuPoly I0) * Membership.F1.DvPoly I0 α +
        Membership.F1.mapE ((msg₁ u v).v.comp (X + 1) * Membership.F1.SvPoly I0) *
          Membership.F1.DuPoly I0 α).eval (algebraMap K E (Membership.F1.pos P0 r j)) := by
  have hDu : (Membership.F1.DuPoly I0 α).eval (algebraMap K E (Membership.F1.pos P0 r j)) ≠ 0 := by
    rw [Membership.F1.Du_eval_pos]; exact Membership.F1.Dc_ne_zero P0 (ne_label hα) _
  have hDv : (Membership.F1.DvPoly I0 α).eval (algebraMap K E (Membership.F1.pos P0 r j)) ≠ 0 := by
    rw [Membership.F1.Dv_eval_pos]; exact Membership.F1.Dc_ne_zero P0 (ne_label hα) _
  have hp := Membership.Claims.pos_lt r j
  rw [Membership.Claims.pos_eq r j] at hDu hDv ⊢
  rw [Du_point α _ hp] at hDu
  rw [Dv_point α _ hp] at hDv
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Du_point α _ hp, Dv_point α _ hp,
    U_point u v hu _ hp, V_point u v hv _ hp, ← ofK_eq, hPoly_eval u v α hp, hVal, inv_mul_cancel_right₀
      (mul_ne_zero hDu hDv)]
  ring

/-- **The identity on `T'`** in `Membership.F1.Half`'s form, no error terms, `Y³ = 0`. -/
theorem identityOnT'_h (u v : Array K) (hu : u.size = 2 ^ 23) (hv : v.size = 2 ^ 23) {α : E}
    (hα : α ∉ alphaBad) :
    Membership.F1.IdentityOnT' P0 (Membership.F1.cells P0 (msg₁ u v)) (fun _ ↦ 0) (fun _ ↦ 0) α 0
      (fun y ↦ (hPoly u v α).eval (algebraMap K E y)) := by
  intro r j
  have h := h_identity u v hu hv hα r j
  have e1 : (Membership.F1.mapE ((msg₁ u v).u * Membership.F1.SuPoly I0) : E[X]).eval
      (algebraMap K E (Membership.F1.pos P0 r j)) =
      algebraMap K E (Membership.F1.cells P0 (msg₁ u v) (Membership.F1.uCell P0 r j)) *
        Membership.F1.Sc P0 (Membership.F1.uCell P0 r j) := by
    rw [Membership.F1.mapE, Base.Ntt.mapE_eval, Polynomial.eval_mul, map_mul, Membership.F1.Su_eval_pos,
      Membership.F1.cells_uCell]
  have e2 : (Membership.F1.mapE ((msg₁ u v).v.comp (X + 1) * Membership.F1.SvPoly I0) : E[X]).eval
      (algebraMap K E (Membership.F1.pos P0 r j)) =
      algebraMap K E (Membership.F1.cells P0 (msg₁ u v) (Membership.F1.vCell P0 r j)) *
        Membership.F1.Sc P0 (Membership.F1.vCell P0 r j) := by
    rw [Membership.F1.mapE, Base.Ntt.mapE_eval, Polynomial.eval_mul, map_mul, Membership.F1.Sv_eval_pos,
      Membership.F1.cells_vCell, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, e1, e2, Membership.F1.Du_eval_pos,
    Membership.F1.Dv_eval_pos] at h
  simp only [zero_mul, add_zero]
  exact h

/-! ## The top coefficient: `Σ_{T'} h = 0` -/

/-- The copy part vanishes when the values are constant on `σ`'s cycles. -/
theorem copySum_eq_zero {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F] [CharP F 2] (a : ι → F)
    (σ : Equiv.Perm ι) (v : ι → F) (hv : ∀ c, v (σ c) = v c) (α : F) : Membership.F1.copySum a σ v α = 0 := by
  unfold Membership.F1.copySum
  simp only [mul_add, sum_add_distrib]
  have e : ∑ c, v c * (α + a (σ c))⁻¹ = ∑ c, v c * (α + a c)⁻¹ := by
    rw [← Equiv.sum_comp σ (fun c ↦ v c * (α + a c)⁻¹)]
    simp only [hv]
  rw [e]
  exact CharTwo.add_self_eq_zero _

/-- **`h`'s top coefficient is zero** off the labels, for cells satisfying the deployed instance. -/
theorem hC_top (st : Statement) (u v : Array K) (hu : u.size = 2 ^ 23) (hv : v.size = 2 ^ 23)
    (hsat : P0.Sat (Membership.F0.stmtOf st) (Membership.F1.cells P0 (msg₁ u v))) {α : E} (hα : α ∉ alphaBad) :
    (hC u v α).getD (2 ^ 23 - 1) 0 = 0 := by
  rw [top_eq_sum (m := 23) (by decide), ← sum_T'_eq_cube Membership.F0.wiring]
  have hs := Membership.F1.sum_eq_A_add_Y3B P0 (Membership.F1.cells P0 (msg₁ u v)) (fun _ ↦ 0) (fun _ ↦ 0) α 0
    (fun y ↦ (hPoly u v α).eval (algebraMap K E y)) (ne_label hα) (identityOnT'_h u v hu hv hα)
  rw [zero_mul, add_zero, copySum_eq_zero (fun c ↦ algebraMap K E (P0.ℓ c)) P0.wiring.σ
    (fun c ↦ algebraMap K E (Membership.F1.cells P0 (msg₁ u v) c)) (fun c ↦ congrArg (algebraMap K E) (hsat.2.1 c))
    α] at hs
  exact hs

end Membership.Completeness.Honest

/-! ## Axioms -/

/-- info: 'Membership.Completeness.Honest.h_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Honest.h_identity

/-- info: 'Membership.Completeness.Honest.hC_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Completeness.Honest.hC_top

end
