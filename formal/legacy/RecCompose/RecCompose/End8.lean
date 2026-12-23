-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCompose.End
import RecCompose.Layers8
import RecCompose.Couplings8
import RecCompose.CallsPure8

/-!
# The end theorem of soundness for π2v8, from π2v8's layers (`End.lean` ported)

**`recKnowledgeSoundnessReduction_end8`**: `RecKnowledgeSoundnessReduction8 D ε2` from `Pi2Layers8 D ε2`
(`recKnowledgeSoundness2_of_layers8`), the couplings of `Couplings8.lean` (`declaredGood8`; `pi1OpeningsAgree`,
`pi1RunShape`, `pi1RunOpenings` and `pi1GraphIsVerifierK4` are `End.lean`'s, they do not read the contract) and the
evaluated `GraphsAgreeK4`. The Prop-premise corollaries are not ported.
-/

namespace RecCompose

open RecStatement LeanVM.Parameters LeanVM.Protocol
open scoped ENNReal

/-- **The end-to-end reduction of π2v8**, against the Keccak VM's `KvHolds`, at a deployment of the reference shape. -/
theorem recKnowledgeSoundnessReduction_end8 (D : RecDeployment) (hD : D.pi1.shape = RecGraphKeccak.Pi1.keccak128)
    (hg : RecGraphKeccak.GraphsAgreeK4) {ε2 : ℕ → ℝ≥0∞} (L : Pi2Layers8 D ε2) :
    RecKnowledgeSoundnessReduction8 D ε2 :=
  recKnowledgeSoundnessReduction_of_part1_8 (recKnowledgeSoundness2_of_layers8 L) (experimentsAgree8 D)
    (hazardCoupling8 D) (collisionCoupling8 D)
    (pi1Coupling8 D (declaredGood8 D) (pi1OpeningsAgree D hD pi1RunShape pi1RunOpenings hg))
    RecGraphKeccak.Sim.pi1GraphIsVerifierK4

end RecCompose

/-- info: 'RecCompose.recKnowledgeSoundnessReduction_end8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundnessReduction_end8
