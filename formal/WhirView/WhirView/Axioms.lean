-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-G).
import WhirView.Tree
import WhirView.Factor
import WhirView.Path
import WhirView.PureLift

/-! # The axiom checks of `WhirView` -/

/--
info: 'WhirView.runFrom_corrRun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms WhirView.runFrom_corrRun

/--
info: 'WhirView.proveClaimWith_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms WhirView.proveClaimWith_congr

/--
info: 'WhirView.proveClaimWith_congr_view' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms WhirView.proveClaimWith_congr_view

/--
info: 'WhirView.queriesAt_openTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms WhirView.queriesAt_openTrace

/--
info: 'WhirView.proveClaimWith_hybrid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms WhirView.proveClaimWith_hybrid

/--
info: 'WhirView.proveClaimWith_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms WhirView.proveClaimWith_factor

/--
info: 'WhirView.proveClaimWith_hybrid_path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms WhirView.proveClaimWith_hybrid_path

/--
info: 'WhirView.openAlpha_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms WhirView.openAlpha_length

/--
info: 'WhirView.openQ_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms WhirView.openQ_length

/--
info: 'WhirView.proveClaimWith_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms WhirView.proveClaimWith_pure

/--
info: 'WhirView.commitmentWith_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms WhirView.commitmentWith_pure
