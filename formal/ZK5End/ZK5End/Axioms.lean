-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-P).
import ZK5End.End
import ZK5End.StepRevealMass
import ZK5End.ValuesClose
import ZK5End.RowCount

/-! # The axioms of `ZK5End`: no `sorryAx`, no axiom of its own -/

/-- info: 'V5z.zeroKnowledge_plain_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.zeroKnowledge_plain_of_steps

/-- info: 'V5z.zeroKnowledge_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.zeroKnowledge_plain

/-- info: 'V5z.stepReveal_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.stepReveal_of

/-- info: 'V5z.revealMass5_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.revealMass5_of

/-- info: 'V5z.zeroKnowledge_plain_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.zeroKnowledge_plain_parts

/-- info: 'V5z.hybrid_prove_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.hybrid_prove_eq

/-- info: 'V5z.Values.valuesClose_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Values.valuesClose_of

/-- info: 'V5z.Values.valuesClose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Values.valuesClose

/-- info: 'V5z.Values.zeroKnowledge_plain_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Values.zeroKnowledge_plain_values

/-- info: 'Kc5Circuit.usedR_eq_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kc5Circuit.usedR_eq_count

/-- info: 'V5z.Values.valuesClose_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Values.valuesClose_closed

/-- info: 'V5z.Values.zeroKnowledge_plain_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Values.zeroKnowledge_plain_closed
