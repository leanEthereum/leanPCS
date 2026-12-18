-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `StepW`/`StepT`): the axiom checks of the reductions' costs and bad openings.
import ZK5End.StepWTCost
import ZK5End.StepWTFlagT
import ZK5End.StepWTFlagW
import ZK5End.StepWTEnd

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

/-- info: 'V5z.StepWT.prEvent_flagRunT_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prEvent_flagRunT_le

/-- info: 'V5z.StepWT.flagT_le_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.flagT_le_phi

/-- info: 'V5z.StepWT.flagT_of_goodT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.flagT_of_goodT

/-- info: 'V5z.StepWT.flagT_goodT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.flagT_goodT

/-- info: 'V5z.StepWT.prEvent_flagRunW_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.prEvent_flagRunW_le

/-- info: 'V5z.StepWT.flagW2_le_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.flagW2_le_mid

/-- info: 'V5z.StepWT.mid_le_phiW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.mid_le_phiW

/-- info: 'V5z.StepWT.flagW2_of_goodW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.flagW2_of_goodW

/-- info: 'V5z.StepWT.flagW2_goodW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.flagW2_goodW

/-- info: 'V5z.StepWT.δT_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.δT_le

/-- info: 'V5z.StepWT.QrWT_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.QrWT_lt

/-- info: 'V5z.StepWT.stepT_goodT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.stepT_goodT

/-- info: 'V5z.StepWT.stepT_of_adaptOne_goodT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.stepT_of_adaptOne_goodT

/-- info: 'V5z.StepWT.stepW_goodW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.stepW_goodW
