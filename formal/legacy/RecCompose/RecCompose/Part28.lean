-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecCompose.Part2
import RecStatement.Reduction8
import RecStatement.Security8

/-!
# `Part2.lean` for π2v8: the couplings' statements and `recKnowledgeSoundnessReduction_of_part1_8`

What changes against `Part2.lean`: the experiments are `recSoundnessExperiment8` (π2v8's, `RecOutcome2`) and
`recSoundnessExperiment8End` (end to end); `ExperimentsAgree8`, `HazardCoupling8`, `CollisionCoupling8`, `Pi1Coupling8`
are `Part2.lean`'s statements over them. The events (`HazardEvent`, `CollisionEvent`, `Pi1Event`) and `breaks_cases`
are about outcomes and are `Part2.lean`'s. The reduction `recKnowledgeSoundnessReduction_of_part1_8` is from
`RecKnowledgeSoundness28 D ε2`. The Prop-premise corollary is not ported.
-/

namespace RecCompose

open RecStatement LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common
open scoped ENNReal

/-! ## The couplings (named; proved in `Couplings.lean`) -/

/-- **The end-to-end experiment is π2's, the calls dropped.** -/
def ExperimentsAgree8 (D : RecDeployment) : Prop :=
  ∀ A : RecAdversary, recSoundnessExperiment8End D A = toOutcome <$> recSoundnessExperiment8 D A

/-- **The hazard coupling**: the derived adversary makes `A`'s queries, and π2's hazard event is at most the hazard
experiment's for it. -/
def HazardCoupling8 (D : RecDeployment) : Prop :=
  ∀ (A : RecAdversary) (Q : ℕ), (∀ roots, QueryCostAtMost (A roots) permutationCallCost Q) →
    (∀ roots evals, QueryCostAtMost (hazardAdversary D A roots evals) permutationCallCost Q) ∧
    Pr{let z ← recSoundnessExperiment8 D A}[HazardEvent D z] ≤
      Pr{let z ← pi1HazardExperiment8 D (hazardAdversary D A)}[Pi1HazardAccepted z.1 z.2.1 z.2.2]

/-- **The collision coupling**: the derived adversary makes `A`'s queries, and π2's collision event is at most the
collision experiment's for it. -/
def CollisionCoupling8 (D : RecDeployment) : Prop :=
  ∀ (A : RecAdversary) (Q : ℕ), (∀ roots, QueryCostAtMost (A roots) permutationCallCost Q) →
    (∀ roots evals, QueryCostAtMost (collisionAdversary D A roots evals) permutationCallCost Q) ∧
    Pr{let z ← recSoundnessExperiment8 D A}[CollisionEvent D z] ≤
      Pr{let z ← collisionExperiment8 D (collisionAdversary D A)}[Keccak256Collision z.1 z.2]

/-- **π1-rec4's coupling**, the graph being π1-rec4's verifier off the hazard: the derived adversary makes `A`'s
queries, and π2's π1 event is at most the probability that it breaks π1-rec4 at Keccak-f[1600]. -/
def Pi1Coupling8 (D : RecDeployment) : Prop :=
  RecGraphKeccak.Pi1GraphIsVerifierK4 →
    ∀ (A : RecAdversary) (Q : ℕ), (∀ roots, QueryCostAtMost (A roots) permutationCallCost Q) →
      (∀ roots evals, QueryCostAtMost (pi1Adversary D A roots evals) permutationCallCost Q) ∧
      Pr{let z ← recSoundnessExperiment8 D A}[Pi1Event D z] ≤
        Pr{let z ← pi1KeccakSoundnessExperiment8 D (pi1Adversary D A)}[
          UniKeccak.KBreaksKnowledgeSoundness D.flock D.pi1 (UniKeccak.uniExtractorK D.flock D.pi1) z]

/-- **Part 1 ⇒ Part 2 (knowledge soundness), as a reduction**: from π2's part `RecKnowledgeSoundness28 D ε2`, the
couplings and graph = verifier off the hazard, the end-to-end reduction `RecKnowledgeSoundnessReduction8 D ε2`. -/
theorem recKnowledgeSoundnessReduction_of_part1_8 {D : RecDeployment} {ε2 : ℕ → ℝ≥0∞}
    (h2 : RecKnowledgeSoundness28 D ε2) (hE : ExperimentsAgree8 D) (hH : HazardCoupling8 D) (hC : CollisionCoupling8 D)
    (hP : Pi1Coupling8 D) (hgv : RecGraphKeccak.Pi1GraphIsVerifierK4) : RecKnowledgeSoundnessReduction8 D ε2 := by
  intro A Q hQ
  obtain ⟨hHq, hHle⟩ := hH A Q hQ
  obtain ⟨hCq, hCle⟩ := hC A Q hQ
  obtain ⟨hPq, hPle⟩ := hP hgv A Q hQ
  refine ⟨hPq, hHq, hCq, ?_⟩
  rw [hE A, prEvent_map]
  calc Pr{let z ← recSoundnessExperiment8 D A}[RecBreaksKnowledgeSoundness D (recExtractor D) (toOutcome z)]
      ≤ Pr{let z ← recSoundnessExperiment8 D A}[RecBreaksKnowledgeSoundness2 D (recExtractor2 D) z ∨
          (HazardEvent D z ∨ (CollisionEvent D z ∨ Pi1Event D z))] :=
        prEvent_mono _ _ _ fun z hz ↦ breaks_cases D z hz
    _ ≤ Pr{let z ← recSoundnessExperiment8 D A}[RecBreaksKnowledgeSoundness2 D (recExtractor2 D) z] +
          (Pr{let z ← recSoundnessExperiment8 D A}[HazardEvent D z] +
            (Pr{let z ← recSoundnessExperiment8 D A}[CollisionEvent D z] +
              Pr{let z ← recSoundnessExperiment8 D A}[Pi1Event D z])) :=
        (prEvent_or_le _ _ _).trans (add_le_add le_rfl ((prEvent_or_le _ _ _).trans
          (add_le_add le_rfl (prEvent_or_le _ _ _))))
    _ ≤ ε2 Q + (Pr{let z ← pi1HazardExperiment8 D (hazardAdversary D A)}[Pi1HazardAccepted z.1 z.2.1 z.2.2] +
          (Pr{let z ← collisionExperiment8 D (collisionAdversary D A)}[Keccak256Collision z.1 z.2] +
            Pr{let z ← pi1KeccakSoundnessExperiment8 D (pi1Adversary D A)}[
              UniKeccak.KBreaksKnowledgeSoundness D.flock D.pi1 (UniKeccak.uniExtractorK D.flock D.pi1) z])) :=
        add_le_add (h2 A Q hQ) (add_le_add hHle (add_le_add hCle hPle))
    _ = _ := by ring


end RecCompose

/-- info: 'RecCompose.recKnowledgeSoundnessReduction_of_part1_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RecCompose.recKnowledgeSoundnessReduction_of_part1_8
