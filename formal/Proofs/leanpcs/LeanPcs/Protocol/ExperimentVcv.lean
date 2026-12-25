module

public import Spec.Verifier.Lib
public import Security.Probability
public import Spec.Prover.Run
public import Spec.Prover.Witness
public import Spec.Prover.Ntt
public import Spec.Prover.Script
public import Spec.Prover.Mle
public import Spec.Prover.Whir
public import LeanPcs.Common.RandomPermutation
public import VCVio.EvalDist.ProbabilityNotation

/-!
# leanVM's experiments in VCVio

The statement's experiments (`Security/LeanVmSoundness.lean`, `LeanVmCompleteness.lean`, `CostMachine.lean`)
are over its own model (`Rpm.Comp`, probabilities in `Rat`). The proofs work in VCVio's, over the
oracles of `Common/RandomPermutation.lean` with bounds in `ℝ≥0∞`: here are the same experiments
there, each named with the suffix `Vcv`. `LeanPcs/Protocol/ExperimentRpm.lean` proves the statement's
forms from them.
-/

@[expose] public section

namespace LeanPcs

open Spec.Field LeanPcs.Semantics LeanPcs.Arithmetization LeanPcs.Protocol
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.Protocol.KeccakHash
open OracleComp OracleSpec
open Common
  (RandomPermutationOracles OracleQueryLog PermutationQuery PermutationEdges queryPermutation)
open scoped ENNReal

/-! ### The experiment -/

/-! ### The extractor -/

/-- The permutation queries of a transcript and their answers, oldest first: its coins left out. -/
def permutationQueriesVcv (transcript : OracleQueryLog) : List
    (PermutationQuery KeccakState × KeccakState) :=
  transcript.filterMap fun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr q, y⟩ => some (q, y)

/-! ### Knowledge soundness -/

/-! ### Completeness -/

end LeanPcs

end
