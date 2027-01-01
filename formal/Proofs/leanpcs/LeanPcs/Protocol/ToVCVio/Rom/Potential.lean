/-
  LeanPcs.Protocol.ToVCVio.Rom.Potential

  The size-indexed potential bound for computations run against a lazily sampled random oracle.
  Candidate for VCVio.
-/

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.EvalDist.ProbabilityNotation
import ToCslib.Probability.UniformOn
public import LeanVM.Protocol.ToVCVio.Rom.Potential

/-!
# The potential bound, size-indexed form

`IsLazySampler` and `IsLazyBudgetedPotential` are those of `LeanVM.Protocol.ToVCVio.Rom.Potential`.
For a state size that a recording raises by one, an increment `δ k` at a state of size `k` bounds
the expected payoff of the final state by `Φ s₀ + δ (size s₀) + ⋯ + δ (size s₀ + Q - 1)`
(`lintegral_run_le_of_stepAt`).
-/

namespace LeanPcs.Protocol
open LeanVM.Protocol

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Rom
open LeanVM.Protocol.Rom

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}
  [∀ t, SampleableType (spec.Range t)] [∀ t, Fintype (spec.Range t)]

section Lazy

variable {σ : Type}

variable {lookup : σ → (t : spec.Domain) → Option (spec.Range t)}
  {record : σ → (t : spec.Domain) → spec.Range t → σ}

/-! ## The expectation bound -/

/-- **The expected payoff, size-indexed form.** For a state size that a recording raises by one,
if at a state of size `k` a fresh uniform answer raises `Φ` by at most `δ k` in expectation, a
payoff that the potential of the final state bounds on every reachable outcome has expectation at
most `Φ s₀ + δ (size s₀) + ⋯ + δ (size s₀ + Q - 1)`. -/
theorem lintegral_run_le_of_stepAt {impl : QueryImpl spec (StateT σ ProbComp)}
    (himpl : IsLazySampler lookup record impl) {α : Type}
    [MeasurableSpace (α × σ)] [DiscreteMeasurableSpace (α × σ)]
    {Φ : σ → ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (size : σ → ℕ)
    (hsize : ∀ s t u, lookup s t = none → size (record s t u) = size s + 1)
    (hfresh : ∀ (s : σ) (t : spec.Domain), lookup s t = none →
      (∑ u, Φ (record s t u)) / Fintype.card (spec.Range t) ≤ Φ s + δ (size s))
    (oa : OracleComp spec α) (Q : ℕ) (hQ : IsTotalQueryBound oa Q)
    (s₀ : σ) (g : α × σ → ℝ≥0∞)
    (hg : ∀ z ∈ support ((simulateQ impl oa).run s₀), g z ≤ Φ z.2) :
    ∫⁻ z, g z ∂𝒟[(simulateQ impl oa).run s₀] ≤
      Φ s₀ + ∑ i ∈ Finset.range Q, δ (size s₀ + i) := by
  refine lintegral_run_le_of_budgeted himpl
    (Φ := fun n s ↦ Φ s + ∑ i ∈ Finset.range n, δ (size s + i))
    ⟨fun n s t hs ↦ ?_, fun n s ↦ ?_⟩ oa Q hQ s₀ _ fun z hz ↦ ?_
  · have e : ∀ u, ∑ i ∈ Finset.range n, δ (size (record s t u) + i) =
        ∑ i ∈ Finset.range n, δ (size s + (i + 1)) := fun u ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [hsize s t u hs, Nat.add_right_comm, Nat.add_assoc]
    simp only [e]
    rw [sum_add_const_div_card, Finset.sum_range_succ', Nat.add_zero, add_comm _ (δ (size s)),
      ← add_assoc]
    gcongr
    exact hfresh s t hs
  · rw [Finset.sum_range_succ, ← add_assoc]
    exact le_self_add
  · simpa using hg z hz

/-! ## Probability bounds -/

/-! ## Sequencing and transport -/

end Lazy

/-! ## VCVio's random oracle -/

section Cache

variable [DecidableEq ι]

/-! ## The adversary-then-verifier experiment -/

end Cache

end Rom

end
end LeanPcs.Protocol
