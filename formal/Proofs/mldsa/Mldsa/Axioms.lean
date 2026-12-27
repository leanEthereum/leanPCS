-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import Mldsa
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `Mldsa`

Every declaration of `Mldsa`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). This module imports every module of the package and is a root of the
`Mldsa` library, so `lake build Mldsa` runs the audit. The end theorems have their axioms pinned below.
-/

#audit_axioms Mldsa

/-- info: 'Mldsa.Run.spec_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mldsa.Run.spec_run

/-- info: 'Mldsa.Soundness.relation_of_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mldsa.Soundness.relation_of_sat

/-- info: 'Mldsa.Soundness.knowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mldsa.Soundness.knowledgeSoundness

/-- info: 'Mldsa.Soundness.knowledgeSoundness_pk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mldsa.Soundness.knowledgeSoundness_pk

/-- info: 'Mldsa.Soundness.knowledgeSoundness_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mldsa.Soundness.knowledgeSoundness_bytes

/-- info: 'Mldsa.Soundness.modelIsDeployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Mldsa.Soundness.modelIsDeployed
