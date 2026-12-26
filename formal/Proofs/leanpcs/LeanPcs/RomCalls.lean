module

public import Spec.LeanPcs.Verifier
public import Spec.Chain
public import LeanPcs.Protocol.WithHash

/-!
# The calls of leanPCS in the random-oracle model

leanPCS's verifier and honest prover hash with SHAKE256-320 (the Merkle trees and the seed) and
with Keccak-256 (the out-of-domain point), and permute the sponge; the PIOPs' Fiat–Shamir chain
hashes with the sponge of the domain byte `0x02` (`Spec.Chain`). The three hashes are the sponge
over one permutation, with the suffix bytes `0x1F`, `0x01` and `0x02` of their paddings. In the
random-oracle steps of the proofs they are one lazily sampled function from byte strings to 320-bit
digests, the suffix byte kept as the last byte of the input (`callShake`, `callKeccak`,
`callChain`), beside the permutation (`callPermutation`, `LeanPcs.Protocol.WithHash`): the calls
`PcsCalls`, `HashCalls` with a digest of five words. Keccak-256 is the first 256 bits of its
answer. A chain call and a SHAKE256 or Keccak-256 call are distinct queries, whatever their
lengths: their inputs end with different suffix bytes.
-/

@[expose] public section

namespace LeanPcs

open Spec.LeanPcs Spec.Keccak LeanPcs.Protocol
open LeanPcs.Protocol.Compile Spec.Verifier.Compile
open OracleComp OracleSpec

/-- The suffix byte of SHAKE256's padding, the last byte of a SHAKE256-320 input of the hash
oracle. -/
def shakeTag : UInt8 := 0x1F

/-- The suffix byte of Keccak-256's padding, the last byte of a Keccak-256 input of the hash
oracle. -/
def keccakTag : UInt8 := 0x01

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

/-- A call to the chain's hash, read to 320 bits (its state is the answer's 40 bytes). -/
def callChain (x : Bytes) : OracleComp PcsCalls Digest320 := callHash (x ++ [chainTag])

/-- The chain's suffix byte is its domain byte. -/
theorem chainTag_eq : chainTag = Spec.Chain.chainDomain := rfl

/-- The first 256 bits of a 320-bit digest. -/
def truncate256 (digest : Digest320) : Digest256 :=
  #v[digest[0], digest[1], digest[2], digest[3]]

/-- A call to Keccak-256: the first 256 bits of the hash oracle's answer. -/
def callKeccak (x : Bytes) : OracleComp PcsCalls Digest256 :=
  truncate256 <$> callHash (x ++ [keccakTag])

end LeanPcs

end
