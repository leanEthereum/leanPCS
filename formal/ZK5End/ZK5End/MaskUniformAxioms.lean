-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-P).
import ZK5End.MaskUniformEnd

/-! # The axioms of `ZK5End.MaskUniform`: no `sorryAx`, no axiom of its own -/

/-- info: 'V5z.MaskUniform.ansW_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MaskUniform.ansW_surjective

/-- info: 'V5z.MaskUniform.ansT_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MaskUniform.ansT_surjective

/-- info: 'V5z.MaskUniform.maskWUniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MaskUniform.maskWUniform

/-- info: 'V5z.MaskUniform.maskTUniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MaskUniform.maskTUniform

/-- info: 'V5z.MaskUniform.prEvent_not_GW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MaskUniform.prEvent_not_GW

/-- info: 'V5z.MaskUniform.prEvent_not_GT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MaskUniform.prEvent_not_GT

/-- info: 'V5z.MaskUniform.revealMass5_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MaskUniform.revealMass5_good

/-- info: 'V5z.MaskUniform.zeroKnowledge_plain_masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MaskUniform.zeroKnowledge_plain_masks

/-- info: 'V5z.MaskUniform.phaseGood5_masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MaskUniform.phaseGood5_masks

/-- info: 'V5z.MaskUniform.zeroKnowledge_plain_masks_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MaskUniform.zeroKnowledge_plain_masks_phase

/-- info: 'V5z.MaskUniform.zeroKnowledge_plain_reveal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.MaskUniform.zeroKnowledge_plain_reveal
