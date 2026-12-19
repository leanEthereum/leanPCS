-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M), after this repository's `formal/EndToEnd/PcsBridge/Kc3Accepts.lean` (`accepts_of_claims`).
import PcsBridge5.Pins

/-!
# v5z's claims hold of tables only if `Kc5`'s verifier accepts their polynomials

**`accepts_of_claims5`**: if `claimsAt5 22` returns claims and `W` (`26` variables), the index (`wiringCol5`) and `T`
(`28`) satisfy them, then `Kc5.Accepts5 Y³ I` holds of `readW5 W`, `readT5 T` at the challenges and the proof's
values, for the index `I` whose `σ_u, σ_v` are the index column's (`tablePoly suTab`, `tablePoly svTab`), `Y³ = y3`.
**`y3_not_mem_range`**: `Y³ = Y + 1 ∉ K`.
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open Finset Polynomial

namespace PcsBridge5

open LeanVM.Parameters LeanVM.Protocol QuotientSecurity PcsQuotient.Domain PcsQuotient5
open Kc5Deployed (deployedParams5)
open PcsQuotient (ey)

/-- **`Y³ = Y + 1` is not in `K`**: its limb `1` is `1`. -/
theorem y3_not_mem_range : y3 ∉ Set.range (algebraMap K E) := by
  rintro ⟨a, ha⟩
  have h := congrArg (fun z : E => z.limb 1) ha
  rw [show algebraMap K E a = ofK a from rfl, limb_ofK, y3, limb_add,
    show (1 : E) = ofK 1 from (map_one (algebraMap K E)).symm, limb_ofK, ey, limb_ofLimbs] at h
  have e1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  simp only [e1, one_ne_zero, ite_false, Matrix.cons_val_one, add_zero] at h
  exact one_ne_zero h.symm

/-- The challenge of claims that exist is not degenerate. -/
theorem nondeg_of_claims {stmt : PcsQuotient.Statement} {α s t r nU nV : E} {vals : Fin 3 → E}
    {cl : PcsQuotient.Claims} (h : claimsAt5 22 stmt α s t r vals nU nV = some cl) :
    degenerate5 23 α s t nU nV = false := by
  cases hdg : degenerate5 23 α s t nU nV
  · rfl
  · exfalso
    unfold claimsAt5 at h
    simp only [show PcsQuotient.cellVars 22 - 1 = 23 from rfl, hdg, ite_true] at h
    simp at h

/-- **The claims `claimsAt5` returns**, at `2^22` rows. -/
theorem claimsAt5_spec {stmt : PcsQuotient.Statement} {α s t r nU nV : E} {vals : Fin 3 → E}
    {cl : PcsQuotient.Claims} (h : claimsAt5 22 stmt α s t r vals nU nV = some cl) :
    cl = { witness := ⟨MaskHA.embedPoint ([conicC05 t s] ++ ((coords5 s 23).drop 1).take 22 ++ [t]),
            normRest5 s 23 * wRead5 (conicC05 t s) t s (expand5 vals)⟩
           wiring := ⟨coords5 s 23 ++ [r], normAll5 s 23 * ((1 + r) * nU + r * nV)⟩
           copy := ⟨MaskKer.point 24 (coords5 s 23) limbCoordinates.1.1 limbCoordinates.1.2
               (sq^[23] s * s * (1 + sq^[23] s * s)⁻¹)
               ((α + s) * (α + nU) * ((α + s + gamma5 23) * (α + nV)) *
                 (sq^[23] s * s + (α + s) * (α + nU) * ((α + s + gamma5 23) * (α + nV)))⁻¹),
             limbCoordinates.2 * normAll5 s 23 * (1 + sq^[23] s * s)⁻¹ * s *
               restAt5 y3 α s (gamma5 23) nU nV (sq^[23] s * pinnedAt5 stmt s (vals 0))
                 (rowsNextAt5 s 23) vals *
               (sq^[23] s * s + (α + s) * (α + nU) * ((α + s + gamma5 23) * (α + nV)))⁻¹⟩ } := by
  have hd := nondeg_of_claims h
  rw [claimsAt5_eq 22 stmt α s t r vals nU nV hd] at h
  simp only [show PcsQuotient.cellVars 22 = 24 from rfl, wAt5_eq (le_refl 23), Option.some.injEq] at h
  exact h.symm

/-- **The claims' points have their commitments' numbers of variables**: `26` (`W`), `24` (the index), `28`
(`T`). -/
theorem claimsAt5_lengths {stmt : PcsQuotient.Statement} {α s t r nU nV : E} {vals : Fin 3 → E}
    {cl : PcsQuotient.Claims} (h : claimsAt5 22 stmt α s t r vals nU nV = some cl) :
    cl.witness.point.length = 26 ∧ cl.wiring.point.length = 24 ∧ cl.copy.point.length = 28 := by
  rw [claimsAt5_spec h]
  refine ⟨?_, by simp [length_coords5], by simp [MaskKer.point, MaskKer.kernelBits, length_coords5]⟩
  simp only [MaskHA.embedPoint, MaskHA.inLane, PcsQuotient.laneFold]
  simp [length_coords5]

theorem one_add_div_self {a : E} (ha : 1 + a ≠ 0) : 1 + a * (1 + a)⁻¹ = (1 + a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ ha, mul_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem one_add_div_add {a b : E} (hab : a + b ≠ 0) : 1 + b * (a + b)⁻¹ = a * (a + b)⁻¹ := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  field_simp
  linear_combination b * two

/-- `γ + 1`, the copy slot's shifted offset, as the verifier has it. -/
theorem gamma5_eq : algebraMap K E (deployedParams5.γ + 1) = gamma5 23 := by
  rw [gamma_eq]; rfl

theorem copy_final (a0 a1 b0 b1 z s du dv R : E)
    (key : z * s * (a0 + z * s * a1) + du * dv * (b0 + z * s * b1) = s * R) :
    s * z * (a0 + z * s * a1) + du * dv * (b0 + z * s * b1) + s * R = 0 := by
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination key + s * R * two

/-- **The claims hold of tables only if `Kc5`'s verifier accepts their polynomials.** -/
theorem accepts_of_claims5 (I : Kc5.Index deployedParams5) (hIu : I.sigmaU = tablePoly suTab)
    (hIv : I.sigmaV = tablePoly svTab) {stmt : PcsQuotient.Statement} {α s t r nU nV : E}
    {vals : Fin 3 → E} {cl : PcsQuotient.Claims} (h : claimsAt5 22 stmt α s t r vals nU nV = some cl)
    (qW : Column 26) (qT : Column 28)
    (hW : WhirBridge.Pcs.colEval qW cl.witness.point = cl.witness.value)
    (hσ : WhirBridge.Pcs.colEval wiringCol5 cl.wiring.point = cl.wiring.value)
    (hT : WhirBridge.Pcs.colEval qT cl.copy.point = cl.copy.value) :
    Kc5.Accepts5 y3 I (Kc5Deployed.stmtOf stmt) (readW5 qW).1 (readT5 qT).1 α s vals nU nV t r := by
  have ND := nonDeg_of (nondeg_of_claims h)
  rw [claimsAt5_spec h] at hW hσ hT
  dsimp only at hW hσ hT
  have hcs1 : claimScale 1 22 s ≠ 0 := claimScale_ne_zero fun k => ND.one_add _ (by omega)
  have hcs0 : claimScale 0 23 s ≠ 0 := claimScale_ne_zero fun k => ND.one_add _ (by simp)
  rw [colEval_witness _ _ _ _ ND.one_add, normRest5_eq, wRead5_eq, expand5_eq, conicC05_eq, div_eq_inv_mul] at hW
  rw [colEval_wiring _ _ ND.one_add, normAll5_eq, div_eq_inv_mul] at hσ
  rw [colEval_copy _ _ _ _ ND.one_add, normAll5_eq] at hT
  refine ⟨⟨ND.conic, mul_left_cancel₀ (inv_ne_zero hcs1) hW⟩, ?_, ?_⟩
  · rw [hIu, hIv]
    exact mul_left_cancel₀ (inv_ne_zero hcs0) hσ
  -- the copy claim
  have hY : (1 : E) + ey ≠ 0 := PcsBridge.Kc3.one_add_ey_ne_zero
  have hY2 : (1 : E) + ey * ey ≠ 0 := by rw [← pow_two]; exact PcsBridge.Kc3.one_add_ey_sq_ne_zero
  have hε : limbCoordinates.2 ≠ 0 := by
    simp only [limbCoordinates]; exact inv_ne_zero (mul_ne_zero hY hY2)
  rw [one_add_div_self ND.zeta, one_add_div_add ND.copy] at hT
  have key : sq^[23] s * s * ((limbPoly5 qT false false).eval s + sq^[23] s * s * (limbPoly5 qT true false).eval s) +
      (α + s) * (α + nU) * ((α + s + gamma5 23) * (α + nV)) *
        ((limbPoly5 qT false true).eval s + sq^[23] s * s * (limbPoly5 qT true true).eval s) =
      s * restAt5 y3 α s (gamma5 23) nU nV (sq^[23] s * pinnedAt5 stmt s (vals 0))
        (rowsNextAt5 s 23) vals := by
    have hf : (1 + sq^[23] s * s)⁻¹ *
        (sq^[23] s * s + (α + s) * (α + nU) * ((α + s + gamma5 23) * (α + nV)))⁻¹ *
        limbCoordinates.2 * (claimScale 0 23 s)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero ND.zeta) (inv_ne_zero ND.copy)) hε) (inv_ne_zero hcs0)
    refine mul_right_cancel₀ hf ?_
    rw [div_eq_mul_inv] at hT
    linear_combination hT
  unfold Kc5.copyCheck
  dsimp only
  rw [gamma5_eq, kap_eq stmt s (vals 0) ND.pins, vRows1_eval]
  simp only [Kc5.qPoly, Kc5.xhPoly, Kc5.zeta, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, vT'_eval,
    readT5_A₀, readT5_A₁, readT5_B₀, readT5_B₁]
  exact copy_final _ _ _ _ _ _ _ _ _ key

end PcsBridge5
