-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import RecStatement.Reduction
import RecStatement.Security8

/-!
# π2v8's end-to-end reduction (`Reduction.lean` for the contract of π2v8)

What changes against `Reduction.lean`: the verdict is `contract8With`'s (`RecDeployment.verifier8With`), the end-to-end
experiment `recSoundnessExperiment8End` is `recSoundnessExperiment`'s with it, and `RecKnowledgeSoundnessReduction8` is
`RecKnowledgeSoundnessReduction` against it. The derived adversaries (`pi1Adversary`, `hazardAdversary`,
`collisionAdversary`) are `Reduction.lean`'s: they run `A` and π2's extractor and do not read the contract; their experiments are over
π2v8's setup (`pi1KeccakSoundnessExperiment8`, `pi1HazardExperiment8`, `collisionExperiment8`: π2v8's setup tree differs). The
completeness side is not ported.
-/

namespace RecStatement

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common
open scoped ENNReal

section With

variable {m : Type → Type} [Monad m] (F : LeanVM.Semantics.KeccakState → m LeanVM.Semantics.KeccakState)

/-- **The recursive verifier of π2v8** over `F`: the contract's verdict. -/
noncomputable def RecDeployment.verifier8With (D : RecDeployment) (roots : RecSetupRoots) (input : Vector UInt8 32)
    (proof : RecProof) : m Bool := do
  return (← D.contract8With F roots input proof).1

end With

/-- **The end-to-end knowledge-soundness experiment of π2v8**: `recSoundnessExperiment` with the verdict of π2v8's
contract. -/
noncomputable def recSoundnessExperiment8End (D : RecDeployment) (A : RecAdversary) : ProbComp RecOutcome :=
  runWithRandomPermutation do
    let trees ← D.setupTreesWith8 queryPermutation
    let (z, transcript) ← (simulateQ loggedOracles (A trees.roots)).run []
    let accepted ← D.verifier8With queryPermutation trees.roots z.1 z.2
    return ((z, accepted), trees.evaluations, transcript, trees.roots)

/-- **π1-rec4's experiment over π2v8's setup** (`pi1KeccakSoundnessExperiment` with `setupTreesWith8`). -/
noncomputable def pi1KeccakSoundnessExperiment8 (D : RecDeployment) (A : Pi1Adversary) :
    ProbComp UniKeccak.KOutcome :=
  runWithRandomPermutation do
    let trees ← D.setupTreesWith8 queryPermutation
    let (z, transcript) ← (simulateQ loggedOracles (A trees.roots trees.evaluations)).run []
    let accepted ← pi1KeccakVerifierWith queryPermutation D.pi1 trees.roots.pi1 z.1 z.2
    return ((z, accepted), trees.evaluations, transcript)

/-- **The merge hazard's experiment over π2v8's setup** (`pi1HazardExperiment` with `setupTreesWith8`). -/
noncomputable def pi1HazardExperiment8 (D : RecDeployment) (B : Pi1StreamAdversary) :
    ProbComp (List UInt8 × Vector UInt8 32 × Array UInt8) :=
  runWithRandomPermutation do
    let trees ← D.setupTreesWith8 queryPermutation
    let (z, _) ← (simulateQ loggedOracles (B trees.roots trees.evaluations)).run []
    return (D.pi1IvAt trees.roots.pi1, z)

/-- **The collision experiment over π2v8's setup** (`collisionExperiment` with `setupTreesWith8`). -/
noncomputable def collisionExperiment8 (D : RecDeployment) (B : CollisionAdversary) :
    ProbComp (List UInt8 × List UInt8) :=
  runWithRandomPermutation do
    let trees ← D.setupTreesWith8 queryPermutation
    let (z, _) ← (simulateQ loggedOracles (B trees.roots trees.evaluations)).run []
    return z

/-- **End-to-end knowledge soundness of π2v8, as a reduction**: `RecKnowledgeSoundnessReduction` against
`recSoundnessExperiment8End`, error `ε2 Q` for π2v8's part. -/
def RecKnowledgeSoundnessReduction8 (D : RecDeployment) (ε2 : ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : RecAdversary) (Q : ℕ), (∀ roots, QueryCostAtMost (A roots) permutationCallCost Q) →
    (∀ roots evals, QueryCostAtMost (pi1Adversary D A roots evals) permutationCallCost Q) ∧
    (∀ roots evals, QueryCostAtMost (hazardAdversary D A roots evals) permutationCallCost Q) ∧
    (∀ roots evals, QueryCostAtMost (collisionAdversary D A roots evals) permutationCallCost Q) ∧
    Pr{let z ← recSoundnessExperiment8End D A}[RecBreaksKnowledgeSoundness D (recExtractor D) z] ≤
      ε2 Q +
        Pr{let z ← pi1KeccakSoundnessExperiment8 D (pi1Adversary D A)}[
          UniKeccak.KBreaksKnowledgeSoundness D.flock D.pi1 (UniKeccak.uniExtractorK D.flock D.pi1) z] +
        Pr{let z ← pi1HazardExperiment8 D (hazardAdversary D A)}[Pi1HazardAccepted z.1 z.2.1 z.2.2] +
        Pr{let z ← collisionExperiment8 D (collisionAdversary D A)}[Keccak256Collision z.1 z.2]

end RecStatement
