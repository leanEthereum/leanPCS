-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import EipFormal
import EipFormal.Xmss
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `EipFormal`, `Spec`, `Security` and `Fast`

Every declaration of `EipFormal`, and of the modules of the packages no proof package audits that `EipFormal`
imports (`Spec`, `Security` and `Fast`), depends on `propext`,
`Classical.choice` and `Quot.sound` alone (`#audit_axioms`, `LeanPcs.AxiomAudit`). This module is a root of the
`EipFormal` library, so `lake build EipFormal` runs the audit. The end theorems' axioms are pinned below.
Each proof package audits its own modules
(`LeanPcs.Axioms`, `Base.Axioms`, …, `Chain.Axioms`).
-/

#audit_axioms EipFormal LeanPCS.Spec LeanPCS.Security LeanPCS.Fast

/-- info: 'EipFormal.circuitCorrect_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.circuitCorrect_of

/-- info: 'EipFormal.leanPcs_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.leanPcs_holds

/-- info: 'EipFormal.membership_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.membership_holds

/-- info: 'EipFormal.stock_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.stock_holds

/-- info: 'EipFormal.middle_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.middle_holds

/-- info: 'EipFormal.chain_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.chain_holds

/-- info: 'EipFormal.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.theorems_hold

/-- info: 'EipFormal.genericClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.genericClosed

/-- info: 'EipFormal.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.closed

/-- info: 'EipFormal.Xmss.guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.Xmss.guard

/-- info: 'EipFormal.Xmss.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EipFormal.Xmss.theorems_hold
