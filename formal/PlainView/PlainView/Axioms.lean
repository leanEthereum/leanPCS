-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-B).
import PlainView.Linear
import PlainView.Lines

/-! # The axioms of `PlainView`: no `sorryAx`, no axiom of its own -/

/-- info: 'V5zCore.PlainView.vanish_of_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainView.vanish_of_lines

/-- info: 'V5zCore.PlainView.vanish_of_lines_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainView.vanish_of_lines_list

/-- info: 'V5zCore.PlainView.eval_eq_multilinearEval_stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainView.eval_eq_multilinearEval_stack

/-- info: 'V5zCore.PlainView.vanish_of_lines'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainView.vanish_of_lines'

/-- info: 'V5zCore.PlainView.viewLin_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainView.viewLin_apply

/-- info: 'V5zCore.PlainView.view_axpy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainView.view_axpy

/-- info: 'V5zCore.PlainView.leaf_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainView.leaf_apply
