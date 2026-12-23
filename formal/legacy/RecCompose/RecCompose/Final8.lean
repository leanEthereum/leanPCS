-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCompose.End8
import RecCompose.Final

/-!
# The end theorem for π2v8 from the named inputs left (`Final.lean` ported)

`recKnowledgeSoundnessReduction_final8`: `RecKnowledgeSoundnessReduction8 D pi2Bound7` at a deployment `D.Real`, from π2v8's
Fiat–Shamir layer `Pi2FsLayer8` at the concrete experiment `pi2Exp8 D` (a hypothesis, not yet proved), the compiled circuit
`C`, its facts `Fa`, the tables' layer `T`, the circuit's corollary `hcirc` and the evaluated `GraphsAgreeK4`.
`Final.lean`'s `hroots` and setup columns are inside `Pi2Tables8`.
-/

namespace RecCompose

open RecStatement LeanVM.Parameters LeanVM.Protocol
open scoped ENNReal

/-- **End to end for π2v8, as an explicit reduction**: `RecKnowledgeSoundnessReduction8 D pi2Bound7`. -/
theorem recKnowledgeSoundnessReduction_final8 (D : RecDeployment) (hD : D.Real)
    {hold : RecSetupRoots → Inputs E → Stk → Stk → Prop} {r : ℕ} (C : Pi2Circuits D) (Fa : Pi2Facts8 D C r)
    (T : Pi2Tables8 D C Fa hold) (hfs : Pi2FsLayer8 r (pi2Exp8 D) (Pi2Acc8 Fa hold))
    (hcirc : Pi2CircuitAccepts8 C Fa) (hg : RecGraphKeccak.GraphsAgreeK4) :
    RecKnowledgeSoundnessReduction8 D pi2Bound7 :=
  recKnowledgeSoundnessReduction_end8 D hD.2.2.1 hg (pi2Layers8_of C Fa T hfs hcirc)

end RecCompose

/-- info: 'RecCompose.recKnowledgeSoundnessReduction_final8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundnessReduction_final8
