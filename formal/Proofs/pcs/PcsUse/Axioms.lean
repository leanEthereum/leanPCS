-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import PcsUse
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `PcsUse`

Every declaration of `PcsUse`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). This module imports every module of the package and is a root of the
`PcsUse` library, so `lake build PcsUse` runs the audit.
-/

#audit_axioms PcsUse
