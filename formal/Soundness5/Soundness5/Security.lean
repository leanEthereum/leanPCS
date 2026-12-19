-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/Statement/PcsQuotient/Security.lean` of this repository (`setupWith`, `verifier`,
-- `Adversary`, `Outcome`, `soundnessExperiment`, `BreaksKnowledgeSoundness`, `KnowledgeSoundness`) to v5c.
import Soundness5.Extractor
import PcsQuotient.Security

/-!
# v5c's knowledge soundness, stated (WP-M)

In the random-permutation model of `formal/Statement` (`PcsQuotient/Security.lean`), for v5c:

* **the setup** (`setupWith5`): the index's commitment, the WHIR commitment of the deployed half circuit's wiring
  table (`PcsBridge5.halfCircuit22.wiringTable5`, `σ_u`'s then `σ_v`'s coefficients, `24` variables), with its tree;
* **the verifier** (`verifier5`): `verifyWith5` at `2^22` rows;
* **the extractor** (`extractor5`, `Extractor.lean`): straight-line, from the statement, the setup's Keccak-256
  evaluations, the adversary's transcript and the proof;
* **`KnowledgeSoundness5 ε`**: every adversary of at most `Q` calls of `π`, `π⁻¹`, given the index commitment, makes
  the verifier accept while the extractor finds no witness with probability at most `ε Q`.
-/

namespace PcsQuotient5

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash PcsQuotient
open OracleComp OracleSpec Common
open scoped ENNReal

/-- **The setup** over `F`: the index commitment (the WHIR commitment of the deployed half circuit's wiring table,
`24` variables) with its Merkle tree. -/
def setupWith5 {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) :
    m (LeanVM.Prover.Tree × Commitment) :=
  commitmentWith F 24 PcsBridge5.halfCircuit22.wiringTable5

/-- **The verifier** over `F`, on the index committed as `index` (`verifyWith5` at `2^22` rows). -/
def verifier5 {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) (index : Commitment)
    (stmt : Statement) (proof : Proof5) : m Bool :=
  verifyWith5 F 22 index stmt proof

/-- An adversary in the random-permutation model: given the index commitment, a statement and a v5c proof. -/
abbrev Adversary5 : Type := Commitment → OracleComp RandomPermutationOracles (Statement × Proof5)

/-- An outcome of the experiment: the statement and the proof, the verdict, the setup's Keccak-256 evaluations,
the adversary's transcript. -/
abbrev Outcome5 : Type :=
  ((Statement × Proof5) × Bool) × List (List UInt8 × Digest) × OracleQueryLog

abbrev Outcome5.statement (z : Outcome5) : Statement := z.1.1.1
abbrev Outcome5.proof (z : Outcome5) : Proof5 := z.1.1.2
abbrev Outcome5.accepted (z : Outcome5) : Prop := z.1.2 = true
abbrev Outcome5.setupEvaluations (z : Outcome5) : List (List UInt8 × Digest) := z.2.1
abbrev Outcome5.transcript (z : Outcome5) : OracleQueryLog := z.2.2

/-- **The knowledge-soundness experiment**: the setup, the adversary given the commitment (its queries logged),
the verifier, over the lazily sampled permutation. -/
noncomputable def soundnessExperiment5 (A : Adversary5) : ProbComp Outcome5 :=
  runWithRandomPermutation do
    let (tree, index) ← setupWith5 queryPermutation
    let (z, transcript) ← (simulateQ loggedOracles (A index)).run []
    let accepted ← verifier5 queryPermutation index z.1 z.2
    return ((z, accepted), Tree.evaluations tree, transcript)

/-- **The adversary breaks knowledge soundness**: the verifier accepts and `extractor5` outputs no witness. -/
def BreaksKnowledgeSoundness5 (z : Outcome5) : Prop :=
  z.accepted ∧ ¬ ∃ w, extractor5 z.statement z.setupEvaluations z.transcript z.proof = some w ∧
    Relation z.statement w

/-- **v5c's knowledge soundness in the random-permutation model**, with error `ε Q` for `Q` calls of `π`, `π⁻¹`. -/
def KnowledgeSoundness5 (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : Adversary5) (Q : ℕ), (∀ index, QueryCostAtMost (A index) permutationCallCost Q) →
    Pr{let z ← soundnessExperiment5 A}[BreaksKnowledgeSoundness5 z] ≤ ε Q

end PcsQuotient5
