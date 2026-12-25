module

public import LeanPcs.Zk.Step.M1Quiet

/-!
# The bad event `M1` in the run of the strategy

`prEvent_m1_le_quiet`: `M1` in the logged Merkle-lazy world on the honest table has at most the
probability of `M1On` in `leafWorld`: the distinguisher's choice, then on an admitted layout the
masks, the game's strategy in the environment over `quietBase` and the end, with the leaves of
all the masks (`leafTail`). There the masks are a secret the environment never reads.

* `leafGame`: the Merkle-lazy game that also returns the leaves of all the masks. It plants only
  such leaves (`plants_leafGame`), and its run on `quietBase` is `leafWorld`
  (`inRom_leafGame`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- The state of the logged random oracles: the cache and the log. -/
abbrev QState : Type := RomCache × List LazyEvent

/-! ## The run on `quietBase` -/

/-- The first state of the run: the simulator's, no answer and no event. -/
noncomputable def quietStart : RomSim × QState :=
  (Common.SimState.init Common.KState320.zero, (∅, []))

end LeanPcs.Zk

end
