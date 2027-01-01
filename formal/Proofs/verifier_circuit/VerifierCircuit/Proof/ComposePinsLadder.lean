module

public import VerifierCircuit.Proof.ComposeCorrect

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters.Whir

private theorem window_folds : ∀ logN < 33, ∀ rate < 5,
    ∀ levels ∈ (ladder logN rate).toList, (levels.map (·.fold)).sum < logN := by
  decide +kernel

/-- The folds of a ladder leave at least one variable for the final sumcheck. -/
theorem ladder_folds_lt {logN rate : Nat} {levels : List Level} (h : ladder logN rate = some levels) :
    (levels.map (·.fold)).sum < logN := by
  have admissible : LeanVM.Parameters.Whir.Admissible logN rate := by
    unfold ladder at h; split at h
    · assumption
    · cases h
  unfold LeanVM.Parameters.Whir.Admissible maxLogStack at admissible
  exact window_folds logN (by omega) rate (by omega) levels (by simp [h])

end VerifierCircuit.Proof.Pins
