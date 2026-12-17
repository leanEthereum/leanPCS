-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-F).
import Coupling.Basic
import Coupling.Block
import Coupling.Adaptive
import Coupling.Indist
import Coupling.CloseF

/-! # The axioms of `Coupling`: no `sorryAx`, no axiom of its own -/

/-- info: 'V5zCore.Layout.viewIndist_of_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.Layout.viewIndist_of_cancels

/-- info: 'V5zCore.Layout.prEvent_view_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.Layout.prEvent_view_eq

/-- info: 'V5zCore.Layout.card_firstBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.Layout.card_firstBlock

/-- info: 'V5zCore.Layout.prEvent_firstBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.Layout.prEvent_firstBlock

/-- info: 'V5z.Coupling.prEvent_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Coupling.prEvent_eq

/-- info: 'V5z.Coupling.close_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Coupling.close_bind

/-- info: 'V5z.Coupling.prEvent_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Coupling.prEvent_block

/-- info: 'V5z.Coupling.Adaptive.prEvent_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Coupling.Adaptive.prEvent_eq

/-- info: 'V5z.Coupling.Adaptive.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Coupling.Adaptive.close

/-- info: 'V5z.Coupling.Adaptive.prEvent_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Coupling.Adaptive.prEvent_block

/-- info: 'V5z.Coupling.Adaptive.closeF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Coupling.Adaptive.closeF
