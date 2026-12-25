module

public import LeanPcs.Zk.Step.RunIdealOpening
public import LeanPcs.Zk.Step.RunIdealDriver

/-!
# The opening from a fresh start: the step

`opening_step_proved`, step S5 of the run against the ideal opening (`RunIdealSteps.lean`'s
`opening_step`), from its three steps: the run in the environment is the driver's run in the
oracles (`opening_run_le`), the driver's run is the ideal driver's but for `openErr` and
`grindError` (`opening_le_idealDriver`), and the ideal driver's challenges of level `0` are the
ideal ones (`idealDriver_coins_le_proved`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open LeanPcs.WhirProver (prodRound)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

end LeanPcs.Zk

end
