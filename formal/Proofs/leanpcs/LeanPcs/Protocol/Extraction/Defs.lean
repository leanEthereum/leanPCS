/-
  LeanPcs.Protocol.Extraction.Defs

  The digest a byte string encodes, at any digest width.
-/

module

public import LeanPcs.Protocol.Extraction.Extractor
public import LeanPcs.Common.FieldLaws
public import Spec.Verifier.Lib
public import LeanPcs.Protocol.HashKit

/-!
# Reading a digest from bytes

`Tree.bytesDigest`: the digest of `dw` words whose little-endian bytes begin a byte string, the
inverse of `Merkle.digestBytes` (`MerkleProofs.bytesDigest_digestBytes_append`).
-/

namespace LeanPcs.Protocol.Extraction

open Spec.Field Spec.LeanIsa LeanPcs.Protocol.Compile Spec.Verifier.Compile
open Spec.Verifier Spec.Verifier.Whir

@[expose] public section

/-! ## Digests of any width -/

namespace Tree

variable {dw : ℕ}

/-- The digest of the first `8 dw` bytes (the inverse of `Merkle.digestBytes`). -/
def bytesDigest (b : Bytes) : Digest dw := Vector.ofFn fun i : Fin dw ↦ (bytesLanes dw b).getD i.val 0

end Tree

end
end LeanPcs.Protocol.Extraction
