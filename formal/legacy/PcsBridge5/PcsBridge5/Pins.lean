-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M); `pinnedAt5_eq` and `ofK_pinWeights5` follow `formal/EndToEnd/PcsBridge/Kc3Accepts.lean`'s
-- `pinned_eq`, `ofK_pinWeights` for v5z's pins.
import PcsBridge5.Constants

/-!
# The pins' term at `s`

**`kap_eq`**: `(Z'/Z_{P'})(s) (x + v(s)) = Z'(s) · pinnedAt5 stmt s x`, `v` the pinned values' interpolant
(`Kc5.pinPoly` of the statement's values) and `pinnedAt5` the verifier's barycentric `(x + v(s))/Z_{P'}(s)`, at an
`s` off the pins.
-/

set_option linter.unusedSectionVars false
set_option maxRecDepth 20000

open Finset Polynomial

namespace PcsBridge5

open LeanVM.Parameters LeanVM.Protocol QuotientSecurity PcsQuotient.Domain PcsQuotient5
open Kc5Deployed (deployedParams5)
open PcsQuotient (anchorValues)

/-- The pins' points in `E`. -/
noncomputable def vE (k : Fin V5zCore.Kc5.pinCount) : E := ofK (pinPoints5.getD k 0)

theorem vE_eq (k : Fin V5zCore.Kc5.pinCount) : vE k = algebraMap K E (Kc5.pinPos deployedParams5 k) := by
  rw [vE, pinPos_eq]; rfl

theorem vE_injective : Function.Injective vE := fun a b h => by
  rw [vE_eq, vE_eq] at h
  exact Kc5.pinPos_injective _ ((algebraMap K E).injective h)

theorem pinPoints5_getD {k : ℕ} (hk : k < 11) : pinPoints5.getD k 0 = point (2 * k + 1) := by
  unfold pinPoints5
  rw [PcsBridge.Kc3.getD_map_range _ (by exact hk)]

/-- The statement's pin weights, in `E`. -/
theorem ofK_pinWeights5 {k : ℕ} (hk : k < 11) :
    ofK (pinWeights5.getD k 0) = (∏ j ∈ (range 11).erase k, (ofK (pinPoints5.getD k 0) + ofK (pinPoints5.getD j 0)))⁻¹ := by
  unfold pinWeights5
  rw [PcsBridge.Kc3.getD_map_range _ (by exact hk), PcsBridge.Kc3.ofK_inv]
  congr 1
  rw [show PcsQuotient.publicRows = 11 from rfl,
    PcsBridge.Kc3.foldl_congr_mem _
      (fun acc j => acc * (if j = k then 1 else pinPoints5.getD k 0 + pinPoints5.getD j 0)) _
      (fun j _ acc => by split_ifs <;> simp), PcsBridge.Kc3.foldl_mul_range, one_mul, PcsBridge.Kc3.ofK_prod,
    ← Finset.prod_erase _ (a := k) (by simp)]
  refine prod_congr rfl fun j hj => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hj), Compose.Reduce.ofK_add]

/-- **The verifier's `pinnedAt5`** is `x / Z_{P'}(s)` plus the barycentric sum. -/
theorem pinnedAt5_eq (stmt : PcsQuotient.Statement) (s x : E) :
    pinnedAt5 stmt s x = x * (nodE s)⁻¹ +
      ∑ k : Fin V5zCore.Kc5.pinCount, ofK (pinWeights5.getD k 0 * anchorValues stmt.words k) * (s + vE k)⁻¹ := by
  have hstep : ∀ k ∈ List.range 11, ∀ acc : E,
      (if k < PcsQuotient.publicWords then
          acc + ofK (stmt.words.getD k 0) * ofK (pinWeights5.getD k 0) * (s + ofK (pinPoints5.getD k 0))⁻¹
        else if anchorValues [] k = 0 then acc
        else acc + ofK (pinWeights5.getD k 0 * anchorValues [] k) * (s + ofK (pinPoints5.getD k 0))⁻¹) =
      acc + ofK (pinWeights5.getD k 0 * anchorValues stmt.words k) * (s + ofK (pinPoints5.getD k 0))⁻¹ := by
    intro k _ acc
    split_ifs with h8 h0
    · simp only [anchorValues, h8, ite_true, Compose.Reduce.ofK_mul]
      ring
    · have e : anchorValues stmt.words k = anchorValues [] k := by simp [anchorValues, h8]
      rw [e, h0, mul_zero, Compose.Reduce.ofK_zero, zero_mul, add_zero]
    · have e : anchorValues stmt.words k = anchorValues [] k := by simp [anchorValues, h8]
      rw [e]
  have hprod : (List.range 11).foldl (fun acc k => acc * (s + ofK (pinPoints5.getD k 0))⁻¹) 1 = (nodE s)⁻¹ := by
    rw [PcsBridge.Kc3.foldl_mul_range, one_mul, nodE, ← prod_inv_distrib,
      ← Fin.prod_univ_eq_prod_range (fun k => (s + ofK (pinPoints5.getD k 0))⁻¹) 11]
  unfold pinnedAt5
  rw [show PcsQuotient.publicRows = 11 from rfl, PcsBridge.Kc3.foldl_congr_mem _ _ _ hstep, hprod,
    PcsBridge.Kc3.foldl_add_range, ← Fin.sum_univ_eq_sum_range
      (fun k => ofK (pinWeights5.getD k 0 * anchorValues stmt.words k) * (s + ofK (pinPoints5.getD k 0))⁻¹) 11]
  rfl

theorem nodE_ne_zero {s : E} (hp : ∀ k < 11, s + ofK (pinPoints5.getD k 0) ≠ 0) : nodE s ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ => hp k (by have := k.isLt; unfold V5zCore.Kc5.pinCount at this; exact this)

set_option maxRecDepth 20000 in
/-- **The pins' term**: `(Z'/Z_{P'})(s)(x + v(s)) = Z'(s) · pinnedAt5`. -/
theorem kap_eq (stmt : PcsQuotient.Statement) (s x : E) (hp : ∀ k < 11, s + ofK (pinPoints5.getD k 0) ≠ 0) :
    (Kc5.mapE (Kc5.cofPins deployedParams5) : E[X]).eval s *
        (x + (Kc5.mapE (Kc5.pinPoly deployedParams5 (Kc5Deployed.stmtOf stmt)) : E[X]).eval s) =
      sq^[23] s * pinnedAt5 stmt s x := by
  set f : E[X] := Kc5.mapE (Kc5.pinPoly deployedParams5 (Kc5Deployed.stmtOf stmt)) with hf
  have hN := nodE_ne_zero hp
  have hne : ∀ i ∈ (univ : Finset (Fin V5zCore.Kc5.pinCount)), s ≠ vE i := fun i _ h => by
    have := hp i (by have := i.isLt; unfold V5zCore.Kc5.pinCount at this; exact this)
    rw [show ofK (pinPoints5.getD i 0) = vE i from rfl, ← h, CharTwo.add_self_eq_zero] at this
    exact this rfl
  have hdeg : f.degree < (univ : Finset (Fin V5zCore.Kc5.pinCount)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    have : f.natDegree ≤ 10 := natDegree_map_le.trans (Kc5.natDegree_pinPoly_le deployedParams5 _)
    exact_mod_cast (show f.natDegree < V5zCore.Kc5.pinCount by unfold V5zCore.Kc5.pinCount; omega)
  have hval : ∀ i, f.eval (vE i) = ofK (Kc5Deployed.stmtOf stmt i) := fun i => by
    rw [hf, vE_eq, Kc5.mapE, eval_map, eval₂_at_apply, Kc5.pinPoly_eval_pin]; rfl
  have hfs : f.eval s = nodE s * ∑ i, Lagrange.nodalWeight univ vE i * (s - vE i)⁻¹ * ofK (Kc5Deployed.stmtOf stmt i) := by
    rw [Lagrange.eq_interpolate (vE_injective.injOn) hdeg, Lagrange.eval_interpolate_not_at_node _ hne,
      Lagrange.eval_nodal]
    simp only [hval]
    rw [show ∏ i ∈ (univ : Finset (Fin V5zCore.Kc5.pinCount)), (s - vE i) = nodE s from by
      unfold nodE vE; exact prod_congr rfl fun k _ => CharTwo.sub_eq_add _ _]
  have hcof : (Kc5.mapE (Kc5.cofPins deployedParams5) : E[X]).eval s = sq^[23] s * (nodE s)⁻¹ := by
    rw [← cofPins_mul_nodE s, mul_assoc, mul_inv_cancel₀ hN, mul_one]
  have hw : ∀ i : Fin V5zCore.Kc5.pinCount, Lagrange.nodalWeight univ vE i =
      ofK (pinWeights5.getD i 0) := fun i => by
    have hi : (i : ℕ) < 11 := by have := i.isLt; unfold V5zCore.Kc5.pinCount at this; exact this
    rw [ofK_pinWeights5 hi, Lagrange.nodalWeight, prod_inv_distrib]
    refine congrArg (·⁻¹) ?_
    refine Finset.prod_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      have hj11 : (j : ℕ) < 11 := by have := j.isLt; unfold V5zCore.Kc5.pinCount at this; exact this
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h), Finset.mem_range.mpr hj11⟩
    · intro a _ b _ h
      exact Fin.ext h
    · intro j hj
      have hj11 : j < 11 := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
      have hjc : j < V5zCore.Kc5.pinCount := by unfold V5zCore.Kc5.pinCount; exact hj11
      exact ⟨⟨j, hjc⟩, Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hj) (congrArg Fin.val h),
        mem_univ _⟩, rfl⟩
    · intro j _
      rw [CharTwo.sub_eq_add]
      rfl
  rw [hcof, hfs, pinnedAt5_eq]
  have hsum : ∑ i, Lagrange.nodalWeight univ vE i * (s - vE i)⁻¹ * ofK (Kc5Deployed.stmtOf stmt i) =
      ∑ k : Fin V5zCore.Kc5.pinCount, ofK (pinWeights5.getD k 0 * anchorValues stmt.words k) * (s + vE k)⁻¹ :=
    sum_congr rfl fun i _ => by
      rw [hw, CharTwo.sub_eq_add, Compose.Reduce.ofK_mul]
      simp only [Kc5Deployed.stmtOf]
      ring
  rw [hsum]
  field_simp

end PcsBridge5
