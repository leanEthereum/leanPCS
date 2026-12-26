-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import Membership
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `Membership`

Every declaration of `Membership`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). This module imports every module of the package and is a root of the
`Membership` library, so `lake build Membership` runs the audit. The end theorems README "What is proved" lists
have their axioms pinned below as well, so that their exact set stays visible.
-/

#audit_axioms Membership

/-- info: 'Membership.Contract.contractIsVerifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.contractIsVerifier

/-- info: 'Membership.Contract.modelIsDeployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Contract.modelIsDeployed

/-- info: 'Membership.Soundness.knowledgeSoundness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Soundness.knowledgeSoundness_holds

/-- info: 'Membership.Se.simExtractable_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Se.simExtractable_holds

/-- info: 'Membership.Completeness.completeness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Completeness.completeness_holds

/-- info: 'Membership.Zk.Compose.zeroKnowledge_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Zk.Compose.zeroKnowledge_holds

/-- info: 'Membership.Zk.Compose.zeroKnowledgePre_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Zk.Compose.zeroKnowledgePre_holds

/-- info: 'Membership.Tree.msgCollision_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Tree.msgCollision_le

/-- info: 'Membership.Tree.treeCollision_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Tree.treeCollision_le

/-- info: 'Membership.Tree.leafCollision_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Tree.leafCollision_le

/-- info: 'Membership.Tree.yCollision_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Tree.yCollision_le

/-- info: 'Membership.Tree.consumer_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Tree.consumer_binds

/-- info: 'Membership.Tree.msgWith_keccakPerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Membership.Tree.msgWith_keccakPerm
