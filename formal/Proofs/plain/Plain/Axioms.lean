-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import Plain
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `Plain`

Every declaration of `Plain`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). This module imports every module of the package and is a root of the
`Plain` library, so `lake build Plain` runs the audit. The end theorems have their axioms pinned below.
-/

#audit_axioms Plain

/-- info: 'Plain.Soundness.knowledgeSoundness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Plain.Soundness.knowledgeSoundness_holds

/-- info: 'Plain.Soundness.knowledgeSoundness_of_wiring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Plain.Soundness.knowledgeSoundness_of_wiring

/-- info: 'Plain.Claims.accepts_of_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Plain.Claims.accepts_of_claims

/-- info: 'Plain.Soundness.knowledgeSoundness_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Plain.Soundness.knowledgeSoundness_of_checks
