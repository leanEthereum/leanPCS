-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Security.Pi1

/-!
# π1-rec4's knowledge soundness: the statement the proof targets

`Security.Pi1.KnowledgeSoundness` gives its extractor the shape, the public input and the calls of the setup and the
adversary, not the stream. The proof targets **`KnowledgeSoundnessS`**: the same experiment and bound, for an extractor
that also reads the stream (`StreamExtractor`), and for public inputs of 32 bytes (`statement_words`'; the recursion's
frames carry 32). The extractor reads `C1`'s commitment off the stream (`c1Commitment`: its root is the stream's bytes
`24 … 64` after the six row counts, its out-of-domain answer the scalar after), extracts its words from the calls with
leanPCS's extractor at `C1`'s shape (`c1Shape`), and decodes a witness from them (`extractor`).

Why the stream and the length: without the stream the extractor must find `C1`'s root among every root the
adversary's calls name, and the verifier hashes the whole public input, so its calls grow with it.
-/

@[expose] public section

namespace Pi1.Sound

open Spec Security.Pi1

/-- **A straight-line extractor that reads the stream**: the Keccak VM's witness from the shape, the public input, the
stream and the calls of the setup and the adversary with their answers, oldest first. -/
abbrev StreamExtractor : Type := Spec.Pi1.Shape → Bytes → Bytes → Rpm.Log → Spec.KeccakVm.Witness

/-- **The adversary breaks knowledge soundness** on a public input of 32 bytes: π1 is accepted and the extracted
witness is not a valid execution of the program on it. -/
def BreaksS (extractor : StreamExtractor) (deployment : Deployment) (outcome : Outcome) : Prop :=
  outcome.accepted = true ∧ outcome.attempt.publicInput.length = 32 ∧
    ¬ Spec.KeccakVm.KvHolds deployment.program outcome.attempt.publicInput
      (extractor deployment.shape outcome.attempt.publicInput outcome.attempt.stream outcome.log)

/-- **Knowledge soundness of π1-rec4 for an extractor that reads the stream**, at each reference shape and every
program in scope: `Security.Pi1.KnowledgeSoundness`'s experiment and bound. -/
def KnowledgeSoundnessS (extractor : StreamExtractor) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → deployment.Valid →
  ∀ (adversary : Adversary) (Q : Nat), (∀ setup, (adversary setup).QueryCostAtMost Rpm.permutationCallCost Q) →
    Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment deployment adversary)) (BreaksS extractor deployment) ≤ ksBound Q

/-! ## The extractor -/

/-- **`C1`'s shape** at a shape: the stack of `c1_columns`, at leanPCS's rate. -/
def c1Shape (shape : Spec.Pi1.Shape) : LeanPcs.Shape :=
  ⟨(Spec.Pi1.StackLayout.new (Spec.Pi1.c1Columns shape)).vars, Spec.Frame.logInvRate⟩

/-- **`C1`'s commitment a stream names**: its root, the bytes `24 … 64` (after the six 4-byte row counts; `next_root`
reads them as two scalars, which `rootBytes` writes back), and its out-of-domain answer, the scalar at `64 … 88`. -/
def c1Commitment (stream : Bytes) : LeanPcs.Commitment :=
  ⟨LeanPcs.digestOfBytes ((stream.drop 24).take 40), Spec.Pi1.scalarOfBytes ((stream.drop 64).take 24)⟩

/-- **The π1 extractor**: `C1`'s words, extracted by `pcsExt` at the commitment the stream names from the calls of the
setup and the adversary, decoded by `decode` (with the shape and the stream's row counts); the default witness where
nothing is extracted. -/
noncomputable def extractor (pcsExt : LeanPcs.CommitmentExtractor)
    (decode : (shape : Spec.Pi1.Shape) → Bytes → Vector LeanVM.Parameters.K (2 ^ (c1Shape shape).n) →
      Spec.KeccakVm.Witness) : StreamExtractor :=
  fun shape _ stream log ↦
    match pcsExt (c1Shape shape) (c1Commitment stream) log with
    | some words => decode shape (stream.take 24) words
    | none => default

end Pi1.Sound

end
