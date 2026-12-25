module

public import Spec.Verifier.Lib
public import Security.Rpm
public import Spec.Prover.Run
public import Spec.Prover.Witness
public import Spec.Prover.Ntt
public import Spec.Prover.Script
public import Spec.Prover.Mle
public import Spec.Prover.Whir
public import LeanPcs.Common.RandomPermutation
public import VCVio.EvalDist.ProbabilityNotation

/-!
# A transcript's permutation queries, in VCVio

The statement's experiments are over its own model (`Security.Rpm.Comp`, probabilities in `Rat`); the proofs
work in VCVio's, over the oracles of `LeanPcs.Common.RandomPermutation` with bounds in `ℝ≥0∞`.
`permutationQueriesVcv` reads the permutation queries of a VCVio transcript, with their answers.
-/

@[expose] public section

namespace LeanPcs

open Spec.Field Spec.Keccak Spec.LeanIsa Spec.Verifier
open Spec.Verifier.Compile LeanPcs.Common
open OracleComp OracleSpec
open LeanPcs.Common (RandomPermutationOracles OracleQueryLog PermutationQuery PermutationEdges queryPermutation)
open scoped ENNReal

/-- The permutation queries of a transcript and their answers, oldest first: its coins left out. -/
def permutationQueriesVcv (transcript : OracleQueryLog) : List
    (PermutationQuery KeccakState × KeccakState) :=
  transcript.filterMap fun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr q, y⟩ => some (q, y)

end LeanPcs

end
