-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import Pi1
-- Loaded only through private imports of `Pi1`'s modules: imported here so that the audit sees them.
import Pi1.Complete.Core.Batch.Good.Sizes
import Pi1.Complete.Core.Batch.Inner.End
import Pi1.Complete.Core.Batch.Inner.Slot
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `Pi1`

Every declaration of `Pi1`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). This module imports every module of the package and is a root of the
`Pi1` library, so `lake build Pi1` runs the audit. The end theorems README "What is proved" lists
have their axioms pinned below as well, so that their exact set stays visible.
-/

#audit_axioms Pi1

/-- info: 'Pi1.Sound.knowledgeSoundness_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Sound.knowledgeSoundness_holds

/-- info: 'Pi1.Complete.completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.completeness
