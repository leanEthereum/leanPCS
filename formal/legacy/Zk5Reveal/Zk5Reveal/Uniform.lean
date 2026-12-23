-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here, for Lean v4.36.0: Mathlib removed `PMF.uniformOfFintype` (it is now a deprecated alias of the measure
-- `MeasureTheory.Measure.uniformOfFinset`, which needs a `MeasurableSpace`). `PMF.uniformFintype` is the mass function
-- it was: every point of a finite nonempty type has mass `1 / |α|`. Its two lemmas are the ones this development used.
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open scoped ENNReal

namespace PMF

/-- The uniform mass function on a finite nonempty type. -/
noncomputable def uniformFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

theorem uniformFintype_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformFintype α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

theorem toOuterMeasure_uniformFintype_apply {α : Type*} [Fintype α] [Nonempty α] (s : Set α)
    [Fintype s] :
    (uniformFintype α).toOuterMeasure s = Fintype.card s / Fintype.card α := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator_apply, uniformFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 2
  rw [← Fintype.card_subtype]

end PMF
