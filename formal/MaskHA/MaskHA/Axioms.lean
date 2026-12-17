-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-C).
import MaskHA.Construction
import MaskHA.Interp

/-! # The axioms of `MaskHA`: no `sorryAx`, no axiom of its own -/

/-- info: 'MaskHA.steer_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskHA.steer_pairing

/-- info: 'MaskHA.exists_lanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskHA.exists_lanes

/-- info: 'MaskHA.cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskHA.cancels

/-- info: 'MaskHA.wLayout_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskHA.wLayout_cancels

/-- info: 'MaskHA.blockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskHA.blockFree

/-- info: 'MaskHA.masksInvisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskHA.masksInvisible

/-- info: 'MaskHA.wLayout_masksInvisible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskHA.wLayout_masksInvisible

/-- info: 'MaskHA.interp_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskHA.interp_of_card

/-- info: 'MaskHA.qset_insert_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskHA.qset_insert_interp
