module

import Chain
import Chain.Checks
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `Chain`

Every declaration of `Chain`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). The end theorems have their axioms pinned below as well.
-/

#audit_axioms Chain

/-- info: 'Chain.Hypotheses.outerReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.Hypotheses.outerReduction

/-- info: 'Chain.Hypotheses.completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.Hypotheses.completeness

/-- info: 'Chain.outerComplete_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.outerComplete_of

/-- info: 'Chain.Target.pi2Sound_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.Target.pi2Sound_of_checks

/-- info: 'Chain.completeness_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.completeness_of

/-- info: 'Chain.outerReduction_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.outerReduction_of


/-- info: 'Chain.Target.pi2Sound_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.Target.pi2Sound_of_checks
