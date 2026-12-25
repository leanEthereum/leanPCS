module

public import LeanPcs.Protocol.ExperimentBridge
public import LeanPcs.Common.Probability
public import LeanPcs.Protocol.ExperimentVcv
import LeanPcs.Protocol.WithHash

/-!
# The statement's transcripts are VCVio's logs

The statement's model (`Security.Rpm.Comp`, run by `Security.Rpm.run`, probabilities in `Rat`) read in VCVio, where
the proofs are (`LeanPcs.Common.Probability`: `Security.Rpm.toOracleComp`): the adversary's run with its
queries recorded (`Security.Rpm.recordQuery`), read in VCVio, is its run with VCVio's log, the log read
entry by entry as the statement's transcript (`transcriptOfVcv`,
`toOracleComp_run_interp_recordQuery`).
-/

@[expose] public section

open Security

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open Spec.Field Spec.Keccak Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Common LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier LeanPcs.Protocol.Compile.Rom
open LeanPcs.Common (RandomPermutationOracles OracleQueryLog PermutationQuery)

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

end LeanPcs

end
