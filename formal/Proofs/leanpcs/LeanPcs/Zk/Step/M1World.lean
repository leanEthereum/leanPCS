module

public import LeanPcs.Zk.Step.M1Quiet

/-!
# The state of the logged random oracles

`QState`: the cache and the log; `quietStart`: the first state of the run. The bad event `M1` in the run of
the strategy (`prEvent_m1_le_quiet`, `leafWorld`) is `LeanPcs.Zk.Masked.Step.M1World`'s.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol
  Common LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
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
