-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import Pi2
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `Pi2`

Every declaration of `Pi2`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). This module imports every module of the package and is a root of the
`Pi2` library, so `lake build Pi2` runs the audit.
-/

#audit_axioms Pi2

