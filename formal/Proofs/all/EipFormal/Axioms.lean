-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

import EipFormal
import Base.AxiomAudit

/-!
# The axiom audit of `EipFormal`, `Spec`, `Security` and the vendored proofs

Every declaration of `EipFormal`, and of the modules of the packages no proof package audits that `EipFormal`
imports (`Spec`, `Security`, and the vendored `Fast`, `Common` and `LeanVM`), depends on `propext`,
`Classical.choice` and `Quot.sound` alone (`#audit_axioms`, `Base.AxiomAudit`). This module is a root of the
`EipFormal` library, so `lake build EipFormal` runs the audit. The end theorem's own axioms are pinned in
`EipFormal.lean`; each proof package audits its own modules (`Base.Axioms`, …, `Recursion.Axioms`).
-/

#audit_axioms EipFormal Spec Security Fast Common LeanVM
