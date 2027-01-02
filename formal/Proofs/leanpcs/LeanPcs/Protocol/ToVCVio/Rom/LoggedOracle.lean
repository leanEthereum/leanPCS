/-
  LeanPcs.Protocol.ToVCVio.Rom.LoggedOracle

  The logged experiment's bounds for a potential that rises by a size-indexed step. Candidate for
  VCVio.
-/

module

public import LeanPcs.Protocol.ToVCVio.Rom.Potential
public import LeanVM.Protocol.ToVCVio.Rom.LoggedOracle

/-!
# The logged experiment, size-indexed form

`Rom.loggedRO` and `logExperiment` are those of `LeanVM.Protocol.ToVCVio.Rom.LoggedOracle`.
`logExperiment_map` reads the adversary's output through a function. For `Φ` on logs that a fresh
answer raises by at most `δ k` in expectation at a log of length `k` (`LogStepAt Φ δ`), a payoff of
the experiment's outcome that `Φ` of the final log bounds has expectation at most
`Φ [] + δ 0 + ⋯ + δ (Q_A + Q_V - 1)` (`lintegral_logExperiment_le_of_stepAt`).
-/

namespace LeanPcs.Protocol
open LeanVM.Protocol

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Rom
open LeanVM.Protocol.Rom

variable {D₁ R₁ D₂ R₂ : Type}

variable [DecidableEq D₁] [DecidableEq D₂]

variable [SampleableType R₁] [SampleableType R₂]

variable [Fintype R₁] [Fintype R₂]

omit [Fintype R₁] [Fintype R₂] in
/-- The logged experiment of an adversary whose output is read through `f`. -/
theorem logExperiment_map {α β : Type} (f : α → β) (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : β → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) :
    logExperiment (f <$> A) V =
      (fun z ↦ ((f z.1.1, z.1.2), z.2)) <$> logExperiment A fun a ↦ V (f a) := by
  have e : (f <$> A >>= fun b ↦ (b, ·) <$> V b) =
      (fun r : α × Bool ↦ (f r.1, r.2)) <$> (A >>= fun a ↦ (a, ·) <$> V (f a)) := by
    simp only [bind_map_left, map_bind, Functor.map_map]
  rw [logExperiment, e, simulateQ_map, StateT.run_map]
  rfl

/-- **The expected payoff of the logged experiment, length-indexed form.** If `Φ` on logs rises by
at most `δ k` in expectation per fresh answer at a log of length `k`, a payoff of the adversary's
output, the verdict and the final log that `Φ` of the final log bounds on every reachable outcome
has expectation at most `Φ [] + δ 0 + ⋯ + δ (Q_A + Q_V - 1)`, for an adversary with at most `Q_A`
queries and a verifier with at most `Q_V`. -/
theorem lintegral_logExperiment_le_of_stepAt {α : Type}
    [MeasurableSpace ((α × Bool) × List (LogEntry D₁ R₁ D₂ R₂))]
    [DiscreteMeasurableSpace ((α × Bool) × List (LogEntry D₁ R₁ D₂ R₂))]
    {Φ : List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (hΦ : LogStepAt Φ δ)
    (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) (Q_A Q_V : ℕ)
    (hA : IsTotalQueryBound A Q_A) (hV : ∀ a, IsTotalQueryBound (V a) Q_V)
    (g : (α × Bool) × List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞)
    (hg : ∀ z ∈ support (logExperiment A V), g z ≤ Φ z.2) :
    ∫⁻ z, g z ∂𝒟[logExperiment A V] ≤ Φ [] + ∑ i ∈ Finset.range (Q_A + Q_V), δ i := by
  have h := lintegral_run_le_of_stepAt loggedRO_isLazySampler
    List.length (fun ℓ t u _ ↦ length_logRecord ℓ t u) (Φ := Φ) (δ := δ) (fun ℓ t ht ↦ ?_)
    (A >>= fun a ↦ (a, ·) <$> V a) (Q_A + Q_V)
    (isTotalQueryBound_bind hA fun a ↦ (isQueryBound_map_iff (V a) _ Q_V _ _).mpr (hV a)) [] g hg
  · simpa only [logExperiment, List.length_nil, zero_add] using h
  · rcases t with x | s
    · exact hΦ.1 ℓ x ((lookL_eq_none_iff ℓ x).mp ht)
    · exact hΦ.2 ℓ s ((lookR_eq_none_iff ℓ s).mp ht)

end Rom

end
end LeanPcs.Protocol
