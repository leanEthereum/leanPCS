-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import KeccakVmProofs
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `KeccakVmProofs`

Every declaration of `KeccakVmProofs`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). This module imports every module of the package and is a root of the
`KeccakVmProofs` library, so `lake build KeccakVmProofs` runs the audit.
-/

#audit_axioms KeccakVmProofs
