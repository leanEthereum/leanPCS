module

import Stock
import Stock.Reference
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `Stock`

Every declaration of `Stock`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). The end theorems have their axioms pinned below as well.
-/

#audit_axioms Stock

/-- info: 'Stock.stockKnowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Stock.stockKnowledgeSoundness

/-- info: 'Stock.stockCompleteness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Stock.stockCompleteness

/-- info: 'Stock.Reference.knowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Stock.Reference.knowledge

/-- info: 'Stock.Reference.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Stock.Reference.complete

/-- info: 'Stock.Reference.size_of_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Stock.Reference.size_of_layout
