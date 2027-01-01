module

public import VerifierCircuit.Proof.ComposeCorrect

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open Spec.Verifier.Whir

private theorem window_folds : ∀ logN < 31, ∀ rate < 5,
    ∀ levels ∈ (ladder logN rate).toList, (levels.map (·.fold)).sum < logN := by
  decide +kernel

/-- The folds of a ladder leave at least one variable for the final sumcheck. -/
theorem ladder_folds_lt {logN rate : Nat} {levels : List Level} (h : ladder logN rate = some levels) :
    (levels.map (·.fold)).sum < logN := by
  have admissible : Spec.Verifier.Whir.Admissible logN rate := by
    unfold ladder at h; split at h
    · assumption
    · cases h
  unfold Spec.Verifier.Whir.Admissible maxLogStack at admissible
  exact window_folds logN (by omega) rate (by omega) levels (by simp [h])

end VerifierCircuit.Proof.Pins
