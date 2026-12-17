-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW`/`StepT`): the axiom checks of the reductions' costs and bad openings.
import ZK5End.StepWTCost

/-! # `CostT`, `CostW2` (and `FlagT`, `FlagW2`): the axioms -/

/-- info: 'V5z.StepWT.costT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.costT

/-- info: 'V5z.StepWT.costW2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.costW2

/-- info: 'V5z.StepWT.QrTW_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.QrTW_lt

/-- info: 'V5z.StepWT.stepT_of_adaptiveSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.stepT_of_adaptiveSim

/-- info: 'V5z.StepWT.stepT_of_adaptOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.stepT_of_adaptOne

/-- info: 'V5z.StepWT.stepW_of_adaptiveSim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.stepW_of_adaptiveSim
