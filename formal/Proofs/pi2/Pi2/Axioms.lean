-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import Pi2
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `Pi2`

Every declaration of `Pi2`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). This module imports every module of the package and is a root of the
`Pi2` library, so `lake build Pi2` runs the audit. The end theorems README "What is proved" lists
have their axioms pinned below as well, so that their exact set stays visible.
-/

#audit_axioms Pi2

/-- info: 'Pi2.Sound.checks_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Sound.checks_of

/-- info: 'Pi2.Contract.pi2ContractIsVerifier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Contract.pi2ContractIsVerifier

/-- info: 'Pi2.Contract.pi2ModelIsDeployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Contract.pi2ModelIsDeployed
