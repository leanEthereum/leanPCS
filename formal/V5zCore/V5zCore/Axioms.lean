-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP0).
import V5zCore.Field
import V5zCore.View
import V5zCore.Layout
import V5zCore.Hiding
import V5zCore.Kc5
import V5zCore.Protocol5

/-! # The axioms of `V5zCore`: no `sorryAx`, no axiom of its own -/

/-- info: 'V5zCore.finrank_KE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.finrank_KE

/-- info: 'V5zCore.padRows_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.padRows_eq

/-- info: 'V5zCore.view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.view

/-- info: 'V5zCore.Theorem1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.Theorem1

/-- info: 'V5zCore.Theorem5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.Theorem5

/-- info: 'V5zCore.Layout.BadBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.Layout.BadBound

/-- info: 'V5zCore.Kc5.Wiring.ErrorsZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.Kc5.Wiring.ErrorsZero

/-- info: 'V5zCore.Kc5.Params.P5z' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.Kc5.Params.P5z

/-- info: 'V5zCore.Coins5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.Coins5
