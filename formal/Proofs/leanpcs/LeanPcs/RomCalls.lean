module

public import LeanPcs.Verifier
public import Spec.Chain
public import LeanPcs.Protocol.WithHash
public import LeanVM.Protocol.LeanPcs.Claim

/-!
# The calls of leanPCS in the random-oracle model

leanPCS's verifier and honest prover hash with SHAKE256-320 (the Merkle trees and the seed) and
permute the sponge, and the PIOPs' Fiat–Shamir chain hashes with the sponge of the domain byte
`0x02` (`Spec.Chain`). The two hashes are the sponge over one permutation, with the suffix bytes
`0x1F` and `0x02` of their paddings. In the random-oracle steps of the proofs they are one lazily
sampled function from byte strings to 320-bit digests, the suffix byte kept as the last byte of the
input (`callShake`), beside the permutation (`callPermutation`,
`LeanPcs.Protocol.WithHash`): the calls `PcsCalls`, `HashCalls` with a digest of five words. A
chain call and a SHAKE256 call are distinct queries, whatever their lengths: their inputs end with
different suffix bytes. And the length of a claim's bytes, the seed's input (`length_claimBytes`).
-/

@[expose] public section

namespace LeanPcs

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanPcs.Protocol LeanVM.Protocol
open LeanVM.Semantics (KeccakState)
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile
open OracleComp OracleSpec

/-- The suffix byte of SHAKE256's padding, the last byte of a SHAKE256-320 input of the hash
oracle. -/
def shakeTag : UInt8 := 0x1F

/-- The suffix byte of the chain's padding (`Spec.Chain.chainDomain`), the last byte of a chain
input of the hash oracle. -/
def chainTag : UInt8 := 0x02

/-- leanPCS's calls: the hash, a function from byte strings (a message, then its suffix byte) to
320-bit digests (queries `.inl x`), and Keccak-f[1600] (queries `.inr s`). -/
abbrev PcsCalls : OracleSpec (Bytes ⊕ KeccakState) := HashCalls 5

/-- A call to the hash oracle on an input with its suffix byte. -/
def callHash (x : Bytes) : OracleComp PcsCalls Digest320 := liftM (PcsCalls.query (.inl x))

/-- A call to SHAKE256-320. -/
def callShake (x : Bytes) : OracleComp PcsCalls Digest320 := callHash (x ++ [shakeTag])

/-! ## The bytes of a claim -/

/-- An element of `E` is `24` bytes. -/
theorem length_elementBytes (x : LeanVM.Parameters.E) : (elementBytes x).length = 24 := rfl

/-- A SHAKE256-320 digest has 40 bytes. -/
theorem length_digestBytes (d : Digest320) : (Spec.LeanPcs.digestBytes d).length = 40 := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [_, _, _, _, _], _ => rfl

/-- **A claim's bytes**: the header `[version, n]`, the commitment, the point and the value. -/
theorem claimBytes_eq (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    claimBytes shape commitment claim = [version.toUInt8, shape.n.toUInt8] ++ digestBytes commitment.root ++
      claim.point.toList.flatMap elementBytes ++ elementBytes claim.value := by
  simp only [claimBytes, Claim.encode, Vector.length_toList, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

/-- **A claim's bytes are `66 + 24 n`**: the header, the commitment, the point and the value. -/
theorem length_claimBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    (claimBytes shape commitment claim).length = 66 + 24 * shape.n := by
  simp only [claimBytes_eq, List.length_append, length_flatMap_elementBytes, Vector.length_toList,
    length_digestBytes, length_elementBytes, List.length_cons, List.length_nil]
  omega

end LeanPcs

end
