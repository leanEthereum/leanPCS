-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import Base
import Base.Evm.Eval
import Base.Evm.Look
import Base.Evm.Ops
import Base.Evm.Words
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `Base`

Every declaration of `Base`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). This module imports every module of the package (the root `Base` does not
import `Base.Evm`) and is a root of the `Base` library, so `lake build Base` runs the audit.
-/

#audit_axioms Base
