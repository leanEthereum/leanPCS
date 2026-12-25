module

public import LeanPcs.Zk.Step.RunIdealDefs
public import LeanPcs.Zk.Step.RunIdealQueries
public import LeanPcs.Zk.Step.RunIdealChoice

/-!
# The run against the ideal opening: the steps

The steps from which `run_le_ideal` is proved (`RunIdeal.lean`), one for each move of the run and
one for the masks. Each is a statement about one step of the environment (`gameEnv plainBase`)
from any state with the properties it names, so they do not depend on one another.

| step | statement | what it says |
| --- | --- | --- |
| S0 | `choice_step` | the distinguisher's choice leaves states of bounded size with `SimInv` |
| S1 | `plant_step` | the planted point is at most as likely as a uniform point |
| S2 | `announce_step` | the point is computed again alike, and the opening starts |
| S3 | `sample_step` | the batching challenge is not zero, and what a fresh start needs |
| S4 | `hit_le` | no edge holds the first round message, the masks drawn |
| S5 | `opening_step` | from a fresh start the challenges of level `0` are the ideal ones |
| S5q | `zkQueries_length` | the ideal law of the positions gives at most `2^9 - 3` |

`SimInv` is kept by every computation (S3's part in S0, S1, S2 and `sample_step`); its general
form is `simInv_kept`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open LeanPcs.WhirProver (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The invariant of the simulator -/

/-! ## S0: the distinguisher's choice -/

/-! ## S1: a planted tree -/

/-! ## S2: the announcement -/

/-! ## S3: the batching challenge -/

/-! ## S4: no edge holds the first round message -/

/-! ## S5: the opening -/

end LeanPcs.Zk

end
