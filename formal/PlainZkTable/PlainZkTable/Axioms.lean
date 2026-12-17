-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I).
import PlainZkTable.Numbers

/-! # The axioms of `PlainZkTable`: no `sorryAx`, no axiom of its own -/

/-- info: 'V5zCore.PlainZkTable.openingZK_of_game' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.openingZK_of_game

/-- info: 'V5zCore.PlainZkTable.expect_leafErr_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.expect_leafErr_le

/-- info: 'V5zCore.PlainZkTable.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.theorem1

/-- info: 'V5zCore.PlainZkTable.theorem5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.theorem5

/-- info: 'V5zCore.PlainZkTable.two_merkleTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.two_merkleTerm_le
