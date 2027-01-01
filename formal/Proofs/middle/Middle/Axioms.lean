module

public import Middle.Proof.Complete
public import Middle.Proof.Gate
public import Middle.Proof.Shuffle
public import Middle.Proof.Identities
public import Middle.Proof.Stack
public import Middle.Proof.Subspace
public import Middle.Proof.Tags
public import Middle.Proof.Bus
public import Middle.Proof.Combine
public import Middle.Proof.Tail
public import Middle.Proof.Copy
public import Middle.Proof.BusEq
public import Middle.Proof.Witness
public import Middle.Proof.End
public import Middle.Proof.SetupFits
public import Middle.Proof.Knowledge
import Middle
import LeanPcs.AxiomAudit

/-! The proved theorems rest on Lean's own axioms only. -/

#audit_axioms Middle

/-- info: 'Middle.Proof.keccakSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.keccakSound

/-- info: 'Middle.Proof.keccakComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.keccakComplete

/-- info: 'Middle.Proof.residualSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.residualSound

/-- info: 'Middle.Proof.foldSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.foldSound

/-- info: 'Middle.Proof.cubicRoundSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.cubicRoundSound

/-- info: 'Middle.Proof.coverSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.coverSound

/-- info: 'Middle.Proof.slotRoundSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.slotRoundSound

/-- info: 'Middle.Proof.transitionSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.transitionSound

/-- info: 'Middle.Proof.frobeniusForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.frobeniusForm

/-- info: 'Middle.Proof.foldsEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.foldsEnd

/-- info: 'Middle.Proof.terminalEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.terminalEq

/-- info: 'Middle.Proof.packedSound_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.packedSound_of_residual

/-- info: 'Middle.Proof.gateSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.gateSound

/-- info: 'Middle.Proof.shuffleSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.shuffleSound

/-- info: 'Middle.Proof.poleSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.poleSound

/-- info: 'Middle.Proof.identitiesSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.identitiesSound

/-- info: 'Middle.Proof.rhoSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.rhoSound

/-- info: 'Middle.Proof.sum_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.sum_read

/-- info: 'Middle.Proof.rowValue_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.rowValue_read

/-- info: 'Middle.Proof.rowValue_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.rowValue_extend

/-- info: 'Middle.Proof.sum_div_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.sum_div_add_eq

/-- info: 'Middle.Proof.sum_eval_eq_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.sum_eval_eq_coeff

/-- info: 'Middle.Proof.tag_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.tag_add

/-- info: 'Middle.Proof.prod_tag_eq_digitP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.prod_tag_eq_digitP

/-- info: 'Middle.Proof.derivative_prod_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.derivative_prod_tag

/-- info: 'Middle.Proof.weightsEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.weightsEq

/-- info: 'Middle.Proof.formValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.formValue_eq

/-- info: 'Middle.Proof.tailSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.tailSound

/-- info: 'Middle.Proof.combineEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.combineEq

/-- info: 'Middle.Proof.copySound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.copySound

/-- info: 'Middle.Proof.busEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.busEq

/-- info: 'Middle.Proof.witnessSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.witnessSound

/-- info: 'Middle.Proof.middleSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.middleSound

/-- info: 'Middle.Proof.setupFitsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.setupFitsOf

/-- info: 'Middle.Proof.Knowledge.knowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Knowledge.knowledgeSoundness

/-- info: 'Middle.Proof.Knowledge.recordedKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Knowledge.recordedKnowledgeSoundness

/-- info: 'Middle.Proof.FiatShamir.knowledgeSoundness_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.FiatShamir.knowledgeSoundness_of

/-- info: 'Middle.Proof.Knowledge.link_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Knowledge.link_of

/-- info: 'Middle.Proof.Knowledge.verify_obsEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Knowledge.verify_obsEq

/-- info: 'Middle.Proof.Knowledge.bus_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Knowledge.bus_points

/-- info: 'Middle.Proof.Knowledge.bus_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Knowledge.bus_same

/-- info: 'Middle.Proof.Knowledge.combine_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Knowledge.combine_same

/-- info: 'Middle.Proof.Knowledge.recorded_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Knowledge.recorded_of_refines

/-- info: 'Middle.Proof.Record.record_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Record.record_eq

/-- info: 'Middle.Proof.badBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.badBound

/-- info: 'Middle.Proof.Honest.check_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.check_honest

/-- info: 'Middle.Proof.completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.completeness

/-- info: 'Middle.Proof.Honest.frontFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.frontFacts

/-- info: 'Middle.Proof.Honest.blockIdentity_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.blockIdentity_honest

/-- info: 'Middle.Proof.Honest.shuffleIdentity_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.shuffleIdentity_honest

/-- info: 'Middle.Proof.completeness_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.completeness_of_core

/-- info: 'Middle.Proof.Honest.good_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.good_honest

/-- info: 'Middle.Proof.Honest.coreFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.coreFacts

/-- info: 'Middle.Proof.middleAccepts_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.middleAccepts_honest

/-- info: 'Middle.Proof.Honest.ports_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.ports_honest

/-- info: 'Middle.Proof.calls_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.calls_length

/-- info: 'Middle.Proof.isMiddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.isMiddle

/-- info: 'Middle.Proof.Honest.runW_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.runW_written

/-- info: 'Middle.Proof.Honest.setup_c2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.setup_c2

/-- info: 'Middle.Proof.Honest.runRoundsW_writeRounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.runRoundsW_writeRounds

/-- info: 'Middle.Proof.Honest.tables_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.tables_honest

/-- info: 'Middle.Proof.tailComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.tailComplete

/-- info: 'Middle.Proof.Game.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Game.forward

/-- info: 'Middle.Proof.Game.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Game.cost

/-- info: 'Middle.Proof.Honest.honestProve_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.honestProve_eq

/-- info: 'Middle.Proof.Honest.provesWith_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.provesWith_of

/-- info: 'Middle.Proof.Honest.streamWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.streamWith_eq

/-- info: 'Middle.Proof.Honest.trace_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.trace_getD

/-- info: 'Middle.Proof.Honest.c1Words_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.c1Words_getD

/-- info: 'Middle.Proof.Honest.ports_eq' does not depend on any axioms -/
#guard_msgs in #print axioms Middle.Proof.Honest.ports_eq

/-- info: 'Middle.Proof.Honest.secondStack_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.secondStack_getD

/-- info: 'Middle.Proof.Honest.linearTables_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.linearTables_eq

/-- info: 'Middle.Proof.Honest.productTables_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.productTables_eq

/-- info: 'Middle.Proof.Honest.rawTable_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.rawTable_eq

/-- info: 'Middle.Proof.Honest.terms_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Middle.Proof.Honest.terms_eq
