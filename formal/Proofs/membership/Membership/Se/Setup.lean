-- New here: the setup in the simulator's world, its state rebuilt from its log, run again with the same answers.
module

public import Membership.Se.Extend
public import Membership.Zk.Compose.End.Ideal

/-!
# The setup in the simulator's world

The setup (`Security.Membership.setup`: the index committed by leanPCS over `π`, its calls recorded) makes forward
calls of `π` only. Run in membership's simulator's world from its first state:

* its state is rebuilt from the setup's log (`replayLog`: `stepW` at each call);
* run again from its end state, the setup asks the same calls, every one already answered: the same value and log,
  the state unchanged, no coin flipped (**`allLeaves_setup`**).
-/

@[expose] public section

set_option warningAsError false -- WIP

namespace Membership.Se

open OracleComp OracleSpec LeanPcs.Zk.Masked Membership.Zk.Compose

/-- A logged query's step of the simulator's state: a call of `π`, `π⁻¹` stepped by its answer, a coin nothing. -/
def logStep (w : MemWorld) : ((q : Rpm.Query) × q.Answer) → MemWorld
  | ⟨.coin _, _⟩ => w
  | ⟨.permutation q, a⟩ => stepW w (toLanes q) (LeanPcs.state320Equiv a)

/-- **The simulator's state rebuilt from a log**, from `w`. -/
def replayLog (w : MemWorld) (log : Rpm.Log) : MemWorld := log.foldl logStep w

/-- **The setup in the simulator's world**: its end state is rebuilt from its log; run again from there, it returns
the same value and log and leaves the state as it is; and `F` is queried at inputs with an edge only. -/
theorem allLeaves_setup :
    ((Security.Membership.setup.interp simulator.handle).run MemWorld.start).AllLeaves fun z ↦
      (Security.Membership.setup.interp simulator.handle).run z.2 = pure z ∧
        z.2 = replayLog MemWorld.start z.1.2 ∧ FInv z.2 := by
  sorry

end Membership.Se

end
