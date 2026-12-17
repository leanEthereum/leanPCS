-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-A).
import ZkAlg.Bridge

/-! # The axioms of `ZkAlg`: no `sorryAx`, no axiom of its own -/

/-- info: 'ZkAlg.frob_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkAlg.frob_eq_self_iff

/-- info: 'ZkAlg.exists_unique_trK_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkAlg.exists_unique_trK_repr

/-- info: 'ZkAlg.exists_trace_dual_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkAlg.exists_trace_dual_basis

/-- info: 'ZkAlg.combo_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkAlg.combo_surjective

/-- info: 'ZkAlg.span_rel_eq_annih' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkAlg.span_rel_eq_annih

/-- info: 'ZkAlg.linearIndependent_cubeEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkAlg.linearIndependent_cubeEq

/-- info: 'ZkAlg.mleK_pi_surjective_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkAlg.mleK_pi_surjective_of_separated

/-- info: 'ZkAlg.mleK_surjective_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkAlg.mleK_surjective_of_two

/-- info: 'ZkAlg.exists_GQ_values_of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkAlg.exists_GQ_values_of_separated

/-- info: 'ZkAlg.novel_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkAlg.novel_top

/-- info: 'ZkAlg.Table.eval_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZkAlg.Table.eval_append
