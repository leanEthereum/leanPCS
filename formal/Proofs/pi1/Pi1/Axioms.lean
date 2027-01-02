module

public import Pi1.Proof.Complete
public import Pi1.Proof.Gate
public import Pi1.Proof.Shuffle
public import Pi1.Proof.Identities
public import Pi1.Proof.Stack
public import Pi1.Proof.Subspace
public import Pi1.Proof.Tags
public import Pi1.Proof.Bus
public import Pi1.Proof.Combine
public import Pi1.Proof.Tail
public import Pi1.Proof.Copy
public import Pi1.Proof.BusEq
public import Pi1.Proof.Witness
public import Pi1.Proof.End
public import Pi1.Proof.SetupFits
public import Pi1.Proof.Knowledge
import Pi1
import LeanPcs.AxiomAudit

/-! The proved theorems rest on Lean's own axioms only. -/

#audit_axioms Pi1

/-- info: 'Pi1.Proof.keccakSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.keccakSound

/-- info: 'Pi1.Proof.keccakComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.keccakComplete

/-- info: 'Pi1.Proof.residualSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.residualSound

/-- info: 'Pi1.Proof.foldSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.foldSound

/-- info: 'Pi1.Proof.cubicRoundSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.cubicRoundSound

/-- info: 'Pi1.Proof.coverSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.coverSound

/-- info: 'Pi1.Proof.slotRoundSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.slotRoundSound

/-- info: 'Pi1.Proof.transitionSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.transitionSound

/-- info: 'Pi1.Proof.frobeniusForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.frobeniusForm

/-- info: 'Pi1.Proof.foldsEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.foldsEnd

/-- info: 'Pi1.Proof.terminalEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.terminalEq

/-- info: 'Pi1.Proof.packedSound_of_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.packedSound_of_residual

/-- info: 'Pi1.Proof.gateSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.gateSound

/-- info: 'Pi1.Proof.shuffleSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.shuffleSound

/-- info: 'Pi1.Proof.poleSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.poleSound

/-- info: 'Pi1.Proof.identitiesSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.identitiesSound

/-- info: 'Pi1.Proof.rhoSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.rhoSound

/-- info: 'Pi1.Proof.sum_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.sum_read

/-- info: 'Pi1.Proof.rowValue_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.rowValue_read

/-- info: 'Pi1.Proof.rowValue_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.rowValue_extend

/-- info: 'Pi1.Proof.sum_div_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.sum_div_add_eq

/-- info: 'Pi1.Proof.sum_eval_eq_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.sum_eval_eq_coeff

/-- info: 'Pi1.Proof.tag_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.tag_add

/-- info: 'Pi1.Proof.prod_tag_eq_digitP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.prod_tag_eq_digitP

/-- info: 'Pi1.Proof.derivative_prod_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.derivative_prod_tag

/-- info: 'Pi1.Proof.weightsEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.weightsEq

/-- info: 'Pi1.Proof.formValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.formValue_eq

/-- info: 'Pi1.Proof.tailSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.tailSound

/-- info: 'Pi1.Proof.combineEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.combineEq

/-- info: 'Pi1.Proof.copySound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.copySound

/-- info: 'Pi1.Proof.busEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.busEq

/-- info: 'Pi1.Proof.witnessSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.witnessSound

/-- info: 'Pi1.Proof.pi1Sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.pi1Sound

/-- info: 'Pi1.Proof.setupFitsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.setupFitsOf

/-- info: 'Pi1.Proof.Knowledge.knowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Knowledge.knowledgeSoundness

/-- info: 'Pi1.Proof.Knowledge.recordedKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Knowledge.recordedKnowledgeSoundness

/-- info: 'Pi1.Proof.FiatShamir.knowledgeSoundness_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.FiatShamir.knowledgeSoundness_of

/-- info: 'Pi1.Proof.Knowledge.link_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Knowledge.link_of

/-- info: 'Pi1.Proof.Knowledge.verify_obsEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Knowledge.verify_obsEq

/-- info: 'Pi1.Proof.Knowledge.bus_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Knowledge.bus_points

/-- info: 'Pi1.Proof.Knowledge.bus_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Knowledge.bus_same

/-- info: 'Pi1.Proof.Knowledge.combine_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Knowledge.combine_same

/-- info: 'Pi1.Proof.Knowledge.recorded_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Knowledge.recorded_of_refines

/-- info: 'Pi1.Proof.Record.record_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Record.record_eq

/-- info: 'Pi1.Proof.badBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.badBound

/-- info: 'Pi1.Proof.Honest.check_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.check_honest

/-- info: 'Pi1.Proof.completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.completeness

/-- info: 'Pi1.Proof.Honest.frontFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.frontFacts

/-- info: 'Pi1.Proof.Honest.blockIdentity_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.blockIdentity_honest

/-- info: 'Pi1.Proof.Honest.shuffleIdentity_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.shuffleIdentity_honest

/-- info: 'Pi1.Proof.completeness_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.completeness_of_core

/-- info: 'Pi1.Proof.Honest.good_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.good_honest

/-- info: 'Pi1.Proof.Honest.coreFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.coreFacts

/-- info: 'Pi1.Proof.pi1Accepts_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.pi1Accepts_honest

/-- info: 'Pi1.Proof.Honest.ports_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.ports_honest

/-- info: 'Pi1.Proof.calls_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.calls_length

/-- info: 'Pi1.Proof.isPi1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.isPi1

/-- info: 'Pi1.Proof.Honest.runW_written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.runW_written

/-- info: 'Pi1.Proof.Honest.setup_c2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.setup_c2

/-- info: 'Pi1.Proof.Honest.runRoundsW_writeRounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.runRoundsW_writeRounds

/-- info: 'Pi1.Proof.Honest.tables_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.tables_honest

/-- info: 'Pi1.Proof.tailComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.tailComplete

/-- info: 'Pi1.Proof.Game.forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Game.forward

/-- info: 'Pi1.Proof.Game.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Game.cost

/-- info: 'Pi1.Proof.Honest.honestProve_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.honestProve_eq

/-- info: 'Pi1.Proof.Honest.provesWith_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.provesWith_of

/-- info: 'Pi1.Proof.Honest.streamWith_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.streamWith_eq

/-- info: 'Pi1.Proof.Honest.trace_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.trace_getD

/-- info: 'Pi1.Proof.Honest.c1Words_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.c1Words_getD

/-- info: 'Pi1.Proof.Honest.ports_eq' does not depend on any axioms -/
#guard_msgs in #print axioms Pi1.Proof.Honest.ports_eq

/-- info: 'Pi1.Proof.Honest.secondStack_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.secondStack_getD

/-- info: 'Pi1.Proof.Honest.linearTables_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.linearTables_eq

/-- info: 'Pi1.Proof.Honest.productTables_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.productTables_eq

/-- info: 'Pi1.Proof.Honest.rawTable_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.rawTable_eq

/-- info: 'Pi1.Proof.Honest.terms_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Proof.Honest.terms_eq
