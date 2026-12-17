-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H).
import MerkleHide.KeccakMain

/-! # The axioms of `MerkleHide`: no `sorryAx`, no axiom of its own -/

/-- info: 'MerkleHide.close_simulateQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MerkleHide.close_simulateQ

/-- info: 'MerkleHide.avg_expCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MerkleHide.avg_expCost

/-- info: 'MerkleHide.step_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MerkleHide.step_close

/-- info: 'MerkleHide.avg_hybCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MerkleHide.avg_hybCost

/-- info: 'MerkleHide.ideal_close_hyb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MerkleHide.ideal_close_hyb

/-- info: 'MerkleHide.real_close_hyb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MerkleHide.real_close_hyb

/-- info: 'MerkleHide.real_close_hyb_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MerkleHide.real_close_hyb_symm

/-- info: 'MerkleHide.real_close_hyb_keccak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MerkleHide.real_close_hyb_keccak
