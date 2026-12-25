-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Security.Pi1

/-!
# π1-rec4's knowledge soundness: the statement the proof targets

`Security.Pi1.KnowledgeSoundness`'s extractor reads the proof's stream, and its breaks are on public inputs of 32 bytes
(`statement_words`'; the recursion's frames carry 32). π1's extractor reads `C1`'s commitment off the stream
(`c1Commitment`: its root is the stream's bytes `24 … 64` after the six row counts, its out-of-domain answer the
scalar after), extracts its words from the calls with leanPCS's extractor at `C1`'s shape (`c1Shape`), and decodes a
witness from them (`extractor`).

Why the stream and the length: without the stream the extractor must find `C1`'s root among every root the
adversary's calls name, and the verifier hashes the whole public input, so its calls grow with it.
-/

@[expose] public section

namespace Pi1.Sound

open Spec Security.Pi1

/-! ## The extractor -/

/-- **`C1`'s shape** at a shape: the stack of `c1_columns`, at leanPCS's rate. -/
def c1Shape (shape : Spec.Pi1.Shape) : Spec.LeanPcs.Shape :=
  ⟨(Spec.Pi1.StackLayout.new (Spec.Pi1.c1Columns shape)).vars, Spec.Frame.logInvRate⟩

/-- **`C1`'s commitment a stream names**: its root, the bytes `24 … 64` (after the six 4-byte row counts; `next_root`
reads them as two scalars, which `rootBytes` writes back), and its out-of-domain answer, the scalar at `64 … 88`. -/
def c1Commitment (stream : Bytes) : Spec.LeanPcs.Commitment :=
  ⟨Spec.LeanPcs.digestOfBytes ((stream.drop 24).take 40), Spec.Pi1.scalarOfBytes ((stream.drop 64).take 24)⟩

/-- **The π1 extractor**: `C1`'s words, extracted by `pcsExt` at the commitment the stream names from the calls of the
setup and the adversary, decoded by `decode` (with the deployment and the stream's row counts); the default witness
where nothing is extracted. -/
noncomputable def extractor (pcsExt : Security.LeanPcs.CommitmentExtractor)
    (decode : (deployment : Deployment) → Bytes → Vector Spec.Field.K (2 ^ (c1Shape deployment.shape).n) →
      Spec.KeccakVm.Witness) : Extractor :=
  fun deployment _ stream log ↦
    match pcsExt (c1Shape deployment.shape) (c1Commitment stream) log with
    | some words => decode deployment (stream.take 24) words
    | none => default

end Pi1.Sound

end
