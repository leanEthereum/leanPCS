-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import Recursion
import Base.AxiomAudit

/-!
# The axiom audit of `Recursion`

Every declaration of `Recursion`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `Base.AxiomAudit`). This module imports every module of the package and is a root of the
`Recursion` library, so `lake build Recursion` runs the audit. The end theorems README "What is proved" lists
have their axioms pinned below as well, so that their exact set stays visible.
-/

#audit_axioms Recursion

/-- info: 'Recursion.Recorded.recordedKnowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Recorded.recordedKnowledgeSoundness

/-- info: 'Recursion.knowledgeSoundness_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.knowledgeSoundness_of_checks

/-- info: 'Recursion.Complete.completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Complete.completeness

/-- info: 'Recursion.Complete.completeness_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Complete.completeness_block
