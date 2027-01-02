module

public import VerifierCircuit.Proof.WhirLevelU
public import VerifierCircuit.Proof.WhirRun

/-! # The stock opening split at the first sample of the queries and at the openings of the last level -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)

/-- The query positions after their first sample. -/
theorem sampleQueries_first (height : Nat) {count : Nat} (positive : 0 < count) :
    sampleQueries height count = VerifierProgram.sampleChallenge >>= sampleQueriesFrom height count := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt positive
  simp only [sampleQueries, sampleQueriesAux, Nat.zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte]
  rfl

/-- The last level of the stock opening is its part up to the openings, then the part after them. -/
theorem whirLevels_last (logN laneFolds : Nat) (evaluateBasis : List E → E) (index : Nat) (level : Whir.Level)
    (s : WhirState) :
    whirLevels logN laneFolds evaluateBasis index [level] s =
      stockLastHead logN index level s >>= stockLastTail logN laneFolds index level.fold evaluateBasis := by
  rw [whirLevels]
  simp only [stockLastHead, VerifierProgram.bind_assoc']
  rfl

end VerifierCircuit.Proof
