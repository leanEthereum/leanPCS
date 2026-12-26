-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The uniform mass function on a finite type

Mathlib `v4.36.0` keeps the uniform distribution on a finite type only as a measure
(`MeasureTheory.Measure.uniformOfFinset`). `uniformPmf α` is the mass function: every point of a finite nonempty
type has mass `1 / |α|`; `toOuterMeasure_uniformPmf_apply` gives the mass of a set.
-/

@[expose] public section

open scoped ENNReal

namespace Membership.Zk.Compose

/-- The uniform mass function on a finite nonempty type. -/
noncomputable def uniformPmf (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

/-- `uniformPmf` gives each point mass `1 / |α|`. -/
theorem uniformPmf_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformPmf α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

/-- The uniform mass of a set is its size over `|α|`. -/
theorem toOuterMeasure_uniformPmf_apply {α : Type*} [Fintype α] [Nonempty α] (s : Set α) [Fintype s] :
    (uniformPmf α).toOuterMeasure s = Fintype.card s / Fintype.card α := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator_apply, uniformPmf_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 2
  rw [← Fintype.card_subtype]

end Membership.Zk.Compose

end
