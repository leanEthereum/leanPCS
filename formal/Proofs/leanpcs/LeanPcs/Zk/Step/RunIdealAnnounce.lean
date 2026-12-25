module

public import LeanPcs.Zk.Step.RunIdealHit
public import LeanPcs.Zk.Step.LazyOracle

/-!
# The run against the ideal opening: the announcement

The step S2 of `run_le_ideal` (`announce_step_proved`): from states that hold the out-of-domain
point of the planted root, `announce` computes that point again and starts the opening from a seed
that the simulator holds, but for a coincidence of a fresh answer.

* `chains_runS`, `sized3_runS`: a computation of cost at most `Q` adds at most `Q` rooted states,
  so it takes states of size `N`, the rooted states counted, to states of size `N + Q`.
* `HeldAt`, `prEvent_not_heldAt_le`: the forward calls that the simulator answers at the inputs of
  a list stay, but for an inverse answer that is one of the inputs, one input among all the states
  at each call.
* `runS_oodPoint_of_pointAt`: from states that hold the out-of-domain point of a root, the point
  is computed again alike, and nothing changes.
* `seedAt_claimSeed`, `mem_support_runS_openStep`: the seed of a claim is the answer to a
  seed-like edge.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

namespace Announce

/-! ## The rooted states -/

/-! ## The forward calls at the inputs of a list -/

/-! ## The point computed again -/

/-! ## The seed -/

end Announce

open Announce

/-! ## The announcement -/

end LeanPcs.Zk

end
