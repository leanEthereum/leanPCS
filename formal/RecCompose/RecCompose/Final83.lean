-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCompose.End8
import RecCompose.Final
import RecStatement.Real8

/-!
# `Final8.lean` at `D.Real8` (D8t, `r = 3`)

`recKnowledgeSoundnessReduction_final83`: `Final8.lean`'s theorem with `RecDeployment.Real8` in place of `D.Real` (only
`hD.2.2.1`, π1's shape, is used: the same projection).
-/

namespace RecCompose

open RecStatement LeanVM.Parameters LeanVM.Protocol
open scoped ENNReal

theorem recKnowledgeSoundnessReduction_final83 (D : RecDeployment) (hD : D.Real8)
    {hold : RecSetupRoots → Inputs E → Stk → Stk → Prop} {r : ℕ} (C : Pi2Circuits D) (Fa : Pi2Facts8 D C r)
    (T : Pi2Tables8 D C Fa hold) (hfs : Pi2FsLayer8 r (pi2Exp8 D) (Pi2Acc8 Fa hold))
    (hcirc : Pi2CircuitAccepts8 C Fa) (hg : RecGraphKeccak.GraphsAgreeK4) :
    RecKnowledgeSoundnessReduction8 D pi2Bound7 :=
  recKnowledgeSoundnessReduction_end8 D hD.2.2.1 hg (pi2Layers8_of C Fa T hfs hcirc)

end RecCompose

/-- info: 'RecCompose.recKnowledgeSoundnessReduction_final83' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundnessReduction_final83
