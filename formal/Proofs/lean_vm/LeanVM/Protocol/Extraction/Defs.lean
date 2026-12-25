/-
  LeanVM.Protocol.Extraction.Defs

  The extractor's reference definitions, proof side: what the computable extractor of
  `LeanVM/Protocol/Extraction/Extractor.lean` is proved against (the committed word as a classical choice over
  openings, the halting run as a least number of steps) and the per-call forms of its pieces.
-/

module

public import LeanVM.Protocol.Extraction.Extractor
public import Common.FieldLaws
public import Spec.Verifier.Lib
public import LeanVM.Protocol.HashKit

/-!
# Reference definitions for the extractor

The knowledge extractor's pieces (`Extraction/Extractor.lean`) are computable. Their proofs
compare them with these definitions, which are not computable or not efficient, and are
not part of the statement:

* `committedWord`: leaf `v` of the word a Merkle root commits to under `answers`, in the tree of
  digests of any width, is the leaf of an opening at position `v` that `Merkle.openOne` accepts, if
  there is one (a classical choice), and zeros otherwise; `committedWordC` is the extractor's
  computed word as a function (`leafAt (committedLeaves …)`), equal to it without collisions
  (`MerkleProofs.committedWordC_eq`);
* `Tree`: the extractor's inversion of the Merkle tree (`committedLeaves`, `splitNode`) at any
  digest width, the extractor's own at four words (`MerkleProofs.committedLeaves_eq`);
* `haltingRun`: the run of a memory image for the least number of steps after which it is in the
  final state (`Nat.find`); `haltingRunC` is the extractor's capped search with fresh indices,
  equal to it when the cap is large enough (`Halting.haltingRunC_eq_haltingRun`);
* `candidateExecution`: a stack's execution with indices built per call.
-/

namespace LeanVM.Extraction

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Parameters.Whir

@[expose] public section

/-! ## The code and the candidates -/

/-! ## The committed word -/

/-! ## The tree at any width, inverted

The extractor's inversion of the Merkle tree (`committedLeaves`, `Extraction/Extractor.lean`) in
the tree of digests of `dw` words: a node's children are the two digests its unique answered
preimage of `16 dw` bytes holds. The answers are on the tree's messages. -/

namespace Tree

variable {dw : ℕ}

/-- The digest of the first `8 dw` bytes (the inverse of `Merkle.digestBytes`). -/
def bytesDigest (b : Bytes) : Digest dw := Vector.ofFn fun i : Fin dw ↦ (bytesLanes dw b).getD i.val 0

end Tree

/-! ## The halting run -/

end
end LeanVM.Extraction
