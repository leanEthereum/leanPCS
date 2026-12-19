-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/Statement/PcsQuotient/Extractor.lean` of this repository (`witnessRootOf`, `witnessWord`,
-- `extractFrom`, `transcriptExtractorFor`) to v5c's witness table (`2^26` words, the `h, a` layout).
import PcsBridge5.Cells
import PcsQuotient5.Verifier
import PcsQuotient.Extractor

/-!
# v5c's extractor (computable)

As `formal/Statement`'s (`PcsQuotient.transcriptExtractorFor`), at `W`'s size: the setup's and the transcript's
Keccak-256 evaluations replayed and indexed, `W`'s Merkle tree inverted under the root the proof names (`26`
variables: height `26 − 6 + 1 = 21`), its word decoded (mumbai's fast path, the unique decoder, the list decoder,
`μ = 26`); for each candidate stack, its cells (`PcsBridge5.cellsOfW5`: the data at `h = 1, a = 0`, `ũ, ṽ` on `T'`),
the input rows' `V` cells read as bits (`= 1`), spelled as a secret (`secretOfInputs`); the first that satisfies the
relation.
-/

namespace PcsQuotient5

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Extraction PcsQuotient

/-- `W`'s root a proof names: its first two scalars as a digest, if they are two halves. -/
def witnessRootOf5 (proof : Proof5) : Option Digest := rootOfHalves proof.reduction.witness.root

/-- **The input bits a stack spells**: the input rows' `V` cells (`4 r + 3`) of `W`'s cells, read `= 1`. -/
def inputBitsOfStack5 (c : HalfCircuit) {μ : ℕ} (stack : Vector K (2 ^ μ)) : List Bool :=
  let cells := PcsBridge5.cellsOfW5 stack.toArray
  c.circuit.inputs.toList.map fun r ↦ decide (cells.getD (4 * r + 3) 0 = 1)

/-- **The secret a stack spells.** -/
def secretOfStack5 (c : HalfCircuit) {μ : ℕ} (stack : Vector K (2 ^ μ)) : Secret :=
  secretOfInputs (inputBitsOfStack5 c stack)

/-- **`W`'s committed word**: under the root the proof names, the leaves the preimages invert (`26` variables). -/
def witnessWord5 (pre : Digest → ℕ → Option Bytes) (proof : Proof5) : Option (ℕ → List K) :=
  (witnessRootOf5 proof).map fun root ↦
    let height := 26 - laneFold + logInvRate
    leafAt (Replay.leavesUnder pre (2 ^ laneFold) height root) height (2 ^ laneFold)

/-- **The extractor on given preimages**: the first candidate stack whose secret satisfies the relation. -/
def extractFrom5 (c : HalfCircuit) (stmt : Statement) (pre : Digest → ℕ → Option Bytes) (proof : Proof5) :
    Option Secret := do
  let word ← witnessWord5 pre proof
  let witnessOf (stack : Vector K (2 ^ 26)) : Option Secret :=
    let w := secretOfStack5 c stack
    if Relation stmt w then some w else none
  (fastStacks 26 logInvRate word).findSome? witnessOf <|>
    (UniqueDecoding.uniqueStacks 26 logInvRate word).findSome? witnessOf <|>
    (decodeStacks 26 logInvRate word).findSome? witnessOf

/-- **v5c's extractor in the random-permutation model**: `extractFrom5` on the deployed half circuit, the preimages
of the setup's evaluations and the transcript's replayed ones. -/
def extractor5 (stmt : Statement) (setupEvals : List (Bytes × Digest)) (T : Common.OracleQueryLog)
    (proof : Proof5) : Option Secret :=
  let paths := setupEvals ++ Replay.transcriptEvaluations merkleLengths (LeanVM.permutationQueries T)
  let index := Replay.preimageIndex paths
  extractFrom5 PcsBridge5.halfCircuit22 stmt (Replay.preimageIn index) proof

end PcsQuotient5
