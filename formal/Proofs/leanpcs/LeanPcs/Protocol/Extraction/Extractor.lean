module

public import LeanPcs.Common.RandomPermutation
public import LeanPcs.Common.FieldLaws
public import Spec.Prover.Witness

/-!
# Reading words from bytes

`bytesWord`: the little-endian 64-bit word of a byte string's first eight bytes, the inverse of
`wordBytes`; `bytesLanes`: the first `L` such words.
-/

@[expose] public section

namespace LeanPcs.Extraction

open Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.Compile
open LeanPcs.Protocol.Verifier Spec.Whir LeanPcs.Protocol.KeccakHash

/-- The little-endian 64-bit word of the first eight bytes (the inverse of `wordBytes`). -/
def bytesWord (b : Bytes) : UInt64 :=
  UInt64.ofNat ((b.take 8).foldr (fun x acc ↦ x.toNat + 256 * acc) 0)

/-- The first `L` little-endian 64-bit words of a byte string. -/
def bytesLanes : ℕ → Bytes → List UInt64
  | 0, _ => []
  | L + 1, b => bytesWord b :: bytesLanes L (b.drop 8)

end LeanPcs.Extraction

end
