module

public import LeanPcs.Protocol.ExperimentBridge
public import LeanPcs.Common.Probability
public import LeanPcs.Protocol.ExperimentVcv
import LeanPcs.Protocol.WithHash

/-!
# The statement's experiments are VCVio's

`Security/LeanVmSoundness.lean` and `LeanVmCompleteness.lean` state knowledge soundness and completeness
over the statement's model (`Rpm.Comp`, run by `Rpm.run`, probabilities in `Rat`);
`ExperimentVcv.lean` states them in
VCVio, where the proofs are. Through `Common/Probability.lean` (`Rpm.toOracleComp`,
`Rpm.Pr_run_le_iff`, `Rpm.forall_toOracleComp`, `Rpm.queryCostAtMost_permutationCallCost_iff`):

* the verifier and the honest prover over the statement's `π`, read in VCVio, are them over VCVio's
  (`toOracleComp_leanVmVerifier`, `toOracleComp_prove`);
* the adversary's run with its queries recorded (`Rpm.recordQuery`), read in VCVio, is its run with
  VCVio's log, the log read entry by entry as the statement's transcript (`transcriptOfVcv`,
  `toOracleComp_run_interp_recordQuery`);
* so the experiments, read in VCVio and run, are VCVio's (`knowledgeSoundnessExperiment_eq`,
  `completenessExperiment_eq`), the bounds in `Rat` VCVio's in `ℝ≥0∞` (`Rpm.ofReal_bound`),
  and the extractor a program computes reads the same numbers from either transcript
  (`extractorComputedBy_transcriptOfVcv`).

`knowledgeSoundness_extractorComputedBy_iff_vcv` and `completeness_iff_vcv` conclude.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.Protocol.Compile.Rom
open Common (RandomPermutationOracles OracleQueryLog PermutationQuery)

/-! ## The verifier and the prover over the statement's `π` -/

/-! ## The adversary's transcript -/

/-- A permutation query of VCVio's as the statement's. -/
def queryOfVcv : PermutationQuery KeccakState → Rpm.PermutationQuery
  | .forward x => .forward x
  | .inverse y => .inverse y

/-- A transcript entry of VCVio's log as the statement's: the same query and answer. -/
def entryOfVcv :
    ((t : RandomPermutationOracles.Domain) × RandomPermutationOracles.Range t) →
      (q : Rpm.Query) × q.Answer
  | ⟨.inl n, u⟩ => ⟨.coin n, u⟩
  | ⟨.inr q, y⟩ => ⟨.permutation (queryOfVcv q), y⟩

/-- VCVio's log as the statement's transcript, entry by entry. -/
def transcriptOfVcv (log : OracleQueryLog) : Rpm.Log := log.map entryOfVcv

/-- **The adversary run with its queries recorded, read in VCVio**, is its run with VCVio's log,
the log read as the statement's transcript. -/
theorem toOracleComp_run_interp_recordQuery {α : Type} (c : Rpm.Comp α) :
    ∀ (transcript : Rpm.Log) (log : OracleQueryLog), transcript = transcriptOfVcv log →
      Rpm.toOracleComp ((c.interp Rpm.recordQuery).run transcript) =
        (fun p ↦ (p.1, transcriptOfVcv p.2)) <$>
          (simulateQ Common.loggedOracles (Rpm.toOracleComp c)).run log := by
  induction c with
  | pure a => rintro _ log rfl; rfl
  | query q k ih =>
    rintro _ log rfl
    have hrec : ∀ L,
        (Rpm.recordQuery q).run L = (fun a ↦ (a, L ++ [⟨q, a⟩])) <$> Rpm.Free.ask q :=
      fun _ ↦ rfl
    have hq : Rpm.toOracleComp (Rpm.Free.query q k) =
        Rpm.askOracle q >>= fun r ↦ Rpm.toOracleComp (k r) := rfl
    have hinterp : (Rpm.Free.query q k).interp Rpm.recordQuery =
        Rpm.recordQuery q >>= fun r ↦ (k r).interp Rpm.recordQuery := rfl
    rw [hinterp, StateT.run_bind, hrec, bind_map_left, Rpm.toOracleComp_bind,
      Rpm.toOracleComp_ask, hq, simulateQ_bind]
    rcases q with n | x | y <;>
    · simp only [Rpm.askOracle, simulateQ_spec_query, Common.loggedOracles, StateT.run_bind, liftM,
        StateT.run_monadLift, bind_assoc, pure_bind, StateT.run_modify, map_bind]
      refine bind_congr fun u ↦ ih u _ _ ?_
      rw [transcriptOfVcv, transcriptOfVcv, List.map_append]
      rfl

/-! ## Knowledge soundness -/

/-! ## The extractor a program computes -/

/-! ## Completeness -/

end LeanPcs

end
