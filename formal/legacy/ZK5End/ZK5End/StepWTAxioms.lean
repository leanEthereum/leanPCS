-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW`/`StepT`): the bridge from `PlainZkTable.Emulate`'s oracle to the simulator's, and the
-- axiom checks of the steps' reductions.
import ZK5End.StepWTW2
import PlainZkTable.Emulate

/-! # `StepW`, `StepT`: the bridge to `Emulate`, and the axioms -/

namespace V5z.StepWT

/-- **`Emulate`'s oracle is the simulator's** (`progOracle`). -/
theorem progImpl_eq : V5zCore.PlainZkTable.Emulate.progImpl = progOracle := by
  funext q
  cases q <;> rfl

end V5z.StepWT

/-- info: 'V5z.StepWT.stepT_of_adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.stepT_of_adaptive

/-- info: 'V5z.StepWT.stepW_of_adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.stepW_of_adaptive

/-- info: 'V5z.StepWT.stepWFirst_of_adaptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.stepWFirst_of_adaptive

/-- info: 'V5z.StepWT.realExperiment5_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.realExperiment5_eq

/-- info: 'V5z.StepWT.progImpl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.progImpl_eq
