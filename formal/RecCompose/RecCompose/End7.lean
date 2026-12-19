-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCompose.End
import RecCompose.Layers7
import RecCompose.Couplings7
import RecCompose.CallsPure7

/-!
# The end theorem of soundness for π2v7, from π2v7's layers (`End.lean` ported)

**`recKnowledgeSoundnessReduction_end7`**: `RecKnowledgeSoundnessReduction7 D ε2` from `Pi2Layers7 D ε2`
(`recKnowledgeSoundness2_of_layers7`), the couplings of `Couplings7.lean` (`declaredGood7`; `pi1OpeningsAgree`,
`pi1RunShape`, `pi1RunOpenings` and `pi1GraphIsVerifierK4` are `End.lean`'s, they do not read the contract) and the
evaluated `GraphsAgreeK4`. The Prop-premise corollaries are not ported.
-/

namespace RecCompose

open RecStatement LeanVM.Parameters LeanVM.Protocol
open scoped ENNReal

/-- **The end-to-end reduction of π2v7**, against the Keccak VM's `KvHolds`, at a deployment of the reference shape. -/
theorem recKnowledgeSoundnessReduction_end7 (D : RecDeployment) (hD : D.pi1.shape = RecGraphKeccak.Pi1.keccak128)
    (hg : RecGraphKeccak.GraphsAgreeK4) {ε2 : ℕ → ℝ≥0∞} (L : Pi2Layers7 D ε2) :
    RecKnowledgeSoundnessReduction7 D ε2 :=
  recKnowledgeSoundnessReduction_of_part1_7 (recKnowledgeSoundness2_of_layers7 L) (experimentsAgree7 D)
    (hazardCoupling7 D) (collisionCoupling7 D)
    (pi1Coupling7 D (declaredGood7 D) (pi1OpeningsAgree D hD pi1RunShape pi1RunOpenings hg))
    RecGraphKeccak.Sim.pi1GraphIsVerifierK4

end RecCompose

/-- info: 'RecCompose.recKnowledgeSoundnessReduction_end7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundnessReduction_end7
