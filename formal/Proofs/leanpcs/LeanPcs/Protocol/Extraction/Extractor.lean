module

public import LeanPcs.Common.RandomPermutation
public import LeanPcs.Common.FieldLaws
public import Spec.Prover.Witness

/-!
# The knowledge extractor's pieces

The pieces of the straight-line extractor the agreement-set extractor (`Extraction/AS/Lite.lean`,
`LeanPcs.transcriptExtractor`, `Ram/End/Extractor.lean`) is built from and proved against. They read
the statement (the program, its bytecode and the public input), the proof and the Keccak-256
evaluations of the adversary's transcript, and nothing else; every definition is computable and
deterministic.

1. **The announced sizes and the stack's root** (`afterRoot`): read off the proof as the
   verifier's steps 1 and 2 read them (`crates/verifier/src/lib.rs`), with every hash and
   permutation answered by a constant (`runPure`): what they read does not depend on the sponge.
2. **A committed word** (`committedLeaves`, `leafAt`): the Merkle tree under a root inverted
   through the evaluations, top down: a node's children are the two digests its unique answered
   64-byte preimage holds, a leaf the words of its unique answered preimage; an unanswered node
   gives zero leaves.
3. **The subspace polynomials** (`subspacePoly`).
4. **Novel-basis coefficients from evaluations** (`novelInv`): the inverse additive NTT of
   Annex D (`doc/leanvm/body/d-novel-basis.tex`); `stackOf`, the stack of `2^μ` words of `64`
   lanes' low parts.
5. **The execution** (`candidateExecutionIn`): a stack's memory image run from the initial state
   for at most as many steps as the announced tables have rows (`stepCap`; a halting run never
   repeats a state and each of its steps takes a row of its own, so a valid execution a stack
   represents halts within the cap, proved), kept if it halts with the public input at its
   boundary.
6. **The transcript's evaluations** (`keccakEvaluationsOfTranscript`, `lookupEvaluation`): the
   byte strings whose whole padded sponge path the transcript holds as a chain of forward queries.

**Not the statement.** The end statement takes the extractor as a cost-machine program within a
size bound and a budget (`LeanPcs.extractorComputedBy`, `Security/CostMachine.lean`). The address
indices and the public boundary (`powIndex`, `gLogIn`, `boundaryOK`,
`Spec/Prover/Witness.lean`) are the statement's, for the honest prover.

**Credits.** `K`'s field laws are read through CompPoly's `BF64` (`Common.FieldLaws`;
github.com/Verified-zkEVM/CompPoly at
`572f997390aa4fc131ef30b1186fa1dcf292ca10`, Apache-2.0, Nicolas Schleicher). The inverse
novel-basis transform is the inverse additive NTT of Lin, Chung and Han (FOCS 2014), as in
Diamond and Posen, *Polylogarithmic proofs for multilinears over binary towers* (2024),
Algorithm 2, in the point order of CompPoly's `AdditiveNTT` (Chung Thai Nguyen and Quang Dao); no
code of it is copied.
-/

@[expose] public section

namespace LeanPcs.Extraction

open Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.Compile
open LeanPcs.Protocol.Verifier Spec.Whir LeanPcs.Protocol.KeccakHash
/-! ### 1. The announced sizes and the stack's root -/

/-! ### 2. The committed word -/

/-- The little-endian 64-bit word of the first eight bytes (the inverse of `wordBytes`). -/
def bytesWord (b : Bytes) : UInt64 :=
  UInt64.ofNat ((b.take 8).foldr (fun x acc ↦ x.toNat + 256 * acc) 0)

/-- The first `L` little-endian 64-bit words of a byte string. -/
def bytesLanes : ℕ → Bytes → List UInt64
  | 0, _ => []
  | L + 1, b => bytesWord b :: bytesLanes L (b.drop 8)

/-! ### 3. The subspace polynomials -/

/-! ### 4. Novel-basis coefficients from evaluations

The inverse additive NTT in the novel basis `X_j(a) = ∏_{i < 64, bit i of j} Ŵ_i(a)`, `Ŵ_i` the
normalized subspace polynomial `W_i(a) / W_i(x_{2^i})`, on the points `x_v`. Stage `i` pairs the
positions `p` and `p + 2^i` (bit `i` of `p` clear) with the twiddle
`t = Ŵ_i(x_{⌊p/2^(i+1)⌋·2^(i+1)})` and maps `(lo, hi)` to `(lo + t·(lo + hi), lo + hi)`. -/

end LeanPcs.Extraction

end
