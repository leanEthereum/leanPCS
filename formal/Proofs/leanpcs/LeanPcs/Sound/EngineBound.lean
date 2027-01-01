module

public import LeanPcs.Sound.Engine

/-!
# The random-oracle engine's bound for leanPCS

`lintegral_engine_le`: at a rate exponent, for an adversary of at most `QA` queries to the two
random oracles that outputs an opening, the probability that the verifier accepts while the final
log fails (`Fail pcsRefs`) or is not good for the opening (`GoodLog`) is at most
`N · pcsEps + N (N + 1) / 2^319`, `N = QA + verifierCallBound`, `pcsEps = 2^-160`.

It is the random-oracle engine's theorem (`romSound_logGen_lintegral`,
`LeanPcs.Protocol.Compile.Rom.SoundG`) at the seedings `pcsSeeds`, the program of every shape with
its certificate (`pcsAnyProgram`, `pcsAnyCert`), the stock completion and the event
`Fail pcsRefs ℓ ∨ ¬ GoodLog R x ℓ`.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace LeanPcs

open Spec.LeanPcs LeanPcs.Protocol LeanVM.Protocol
open LeanPcs.Protocol.Rpm
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanPcs.Protocol.Compile.Rom LeanPcs.Protocol.Rom
  LeanVM.Protocol.Rom

/-- The cost of a query in the round-by-round analysis is below one. -/
theorem pcsEps_lt_one : pcsEps < 1 :=
  pow_lt_one' (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two) (by decide)

/-- **The engine's bound for leanPCS.** At a rate exponent, for an adversary of at most `QA`
queries to the two random oracles whose output `f` reads as a statement and a proof: the
probability that the verifier accepts while the final log fails (`Fail pcsRefs`) or is not good
for the opening (`GoodLog`) is at most `N · pcsEps + N (N + 1) / 2^319`,
`N = QA + verifierCallBound`. -/
theorem lintegral_engine_le (R : ℕ) {α : Type} (A : OracleComp PcsCalls α)
    (f : α → PcsStatement × Proof) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    [MeasurableSpace ((α × Bool) × LeanPcs.Protocol.Compile.Rom.Log 5)]
    [DiscreteMeasurableSpace ((α × Bool) × LeanPcs.Protocol.Compile.Rom.Log 5)] :
    ∫⁻ z, Rom.ind (z.1.2 = true ∧ (Fail pcsRefs z.2 ∨ ¬ GoodLog R (f z.1.1).1 z.2))
        ∂𝒟[logExperiment A fun a ↦ pcsV (PcsStatement.input R (f a))] ≤
      ((QA + verifierCallBound : ℕ) : ℝ≥0∞) * pcsEps +
        (((QA + verifierCallBound) * (QA + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 319 := by
  let _ : MeasurableSpace (((PcsStatement × Proof) × Bool) × LeanPcs.Protocol.Compile.Rom.Log 5) := ⊤
  have h := romSound_logGen_lintegral (pcsAnyProgram R) (pcsAnyCert R) (pcsSeeds R)
    Completion.stock (Completion.fits_stock _) (rootOkGen_pcs R)
    pcsEps pcsEps_lt_one (pcsAnyCert_bound R) (f <$> A) QA
    ((isTotalQueryBound_map_iff _ _ _).mpr hA)
    (fun z ↦ pcsV (PcsStatement.input R z)) verifierCallBound (fun z ↦ pcsV_queries _)
    (fun z ℓ _ hv ↦ acceptsGen_pcs R (x := z.1) (π := z.2) ((pcsV_look ℓ _).symm.trans hv))
    (fun z ℓ ↦ Fail pcsRefs ℓ ∨ ¬ GoodLog R z.1 ℓ)
    (fun z ℓ hf hv hb ↦ doomedGen_pcs R (x := z.1) (π := z.2)
      ((pcsV_look ℓ _).symm.trans hv) (hb.resolve_left hf))
  rw [show failBound (pcsSeeds R).toHashRefs _ = failBound pcsRefs _ from rfl,
    failBound_pcsRefs, logExperiment_map, lintegral_evalDist_map_of_discrete] at h
  exact h

end LeanPcs

end
