import VerifierCircuit
import LeanPcs.AxiomAudit

/-!
# The axiom audit of `VerifierCircuit`

Every declaration of `VerifierCircuit`'s modules depends on `propext`, `Classical.choice` and `Quot.sound` alone
(`#audit_axioms`, `LeanPcs.AxiomAudit`). The end theorem has its axioms pinned below as well.
-/

#audit_axioms VerifierCircuit

/-- info: 'VerifierCircuit.Proof.ComposeU.circuitCorrect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VerifierCircuit.Proof.ComposeU.circuitCorrect

/-- info: 'VerifierCircuit.Proof.circuitCorrectU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VerifierCircuit.Proof.circuitCorrectU

/-- info: 'VerifierCircuit.Proof.ComposeU.buildReplays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VerifierCircuit.Proof.ComposeU.buildReplays

/-- info: 'VerifierCircuit.Proof.readAnnouncedU_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VerifierCircuit.Proof.readAnnouncedU_records
