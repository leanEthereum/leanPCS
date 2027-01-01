/-
  LeanPcs.Protocol.WithHash

  The oracle calls of the random-oracle steps at any digest width.
-/

module

public import Common.FieldLaws
public import Spec.Verifier.Lib
public import LeanPcs.Protocol.HashKit
public import Security.Model
public import LeanVM.Protocol.ExperimentVcv
public import LeanVM.Protocol.WithHash

/-!
# A hash of their own

The statement hashes with `keccak256With F`, the sponge over the permutation `F`. The random-oracle
steps of the proofs replace the answers to two oracle calls, the hash and the permutation. Here
the two calls take any digest width (`HashCalls`, `callPermutation`), and a hash kit calls the hash
on the message followed by its suffix (`HashKit.callHash`). At a digest of four words, `HashCalls`
is upstream's `LeanVM.KeccakCalls`.
-/

@[expose] public section

namespace LeanPcs.Protocol
open LeanVM.Protocol

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization Common
  LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)

end LeanPcs.Protocol

namespace LeanPcs

open LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
open LeanVM (decEqFinFunction bitLength log2Ceil bytecodeWords)
open LeanVM.Protocol (Digest256)
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile Common
open OracleComp OracleSpec
open Common (permutationOracleSpec PermutationEdges)
open scoped ENNReal

/-! ### The oracle calls -/

/-- The calls of a verifier whose hash has digests of `dw` words: the hash, a function from byte
strings to digests (queries `.inl x`), and Keccak-f[1600] (queries `.inr s`). `KeccakCalls` at
`dw = 4`. -/
abbrev HashCalls (dw : ℕ) : OracleSpec (Bytes ⊕ KeccakState) :=
  (Bytes →ₒ Digest dw) + (KeccakState →ₒ KeccakState)

/-- A call to the permutation, beside a hash of digests of `dw` words. -/
def callPermutation {dw : ℕ} (s : KeccakState) : OracleComp (HashCalls dw) KeccakState :=
  liftM ((HashCalls dw).query (.inr s))

/-- A call to the hash on a message, at a hash kit: the query at the message followed by the kit's
suffix. -/
def Protocol.Compile.HashKit.callHash {dw : ℕ} (kit : HashKit dw) (x : Bytes) :
    OracleComp (HashCalls dw) (Digest dw) :=
  liftM ((HashCalls dw).query (.inl (x ++ kit.tag)))

end LeanPcs

end
