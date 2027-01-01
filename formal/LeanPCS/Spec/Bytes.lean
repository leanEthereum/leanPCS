module

public import LeanPCS.Spec.LeanPcs.Verifier

/-!
# Bytes

Byte strings as the Rust and the EVM hold them: their bits (`bitOf`), big-endian numbers, the 24 bytes of an element
of `E` (`Spec.LeanPcs.elementBytes`, `crates/pcs_claim/src/lib.rs`'s `element_bytes`), Keccak-256 as bytes (over a
permutation `π`, `keccak256With`, and at Keccak-f[1600], `keccak256`), a sponge's rate, and taking a prefix.
-/

@[expose] public section

namespace LeanPCS.Spec

/-- Bytes, as everywhere in `Spec` (`List UInt8`, as leanVM's `Bytes`). -/
abbrev Bytes : Type := List UInt8

/-- Bit `i` of a byte string: bit `i mod 8` of byte `i / 8`, low bit first (zero past its end). -/
def bitOf (bytes : Bytes) (i : Nat) : Bool := (bytes.getD (i / 8) 0).toNat.testBit (i % 8)

/-- The bytes of an ASCII string (a tag or a transcript's name). -/
def ascii (s : String) : Bytes := s.toList.map fun c ↦ c.toNat.toUInt8

/-- A big-endian number. -/
def beNat (bytes : Bytes) : Nat := bytes.foldl (fun acc b ↦ acc * 256 + b.toNat) 0

/-- The `width` low bytes of `n`, big-endian. -/
def beBytes (width n : Nat) : Bytes := (List.range width).reverse.map fun i ↦ (n / 256 ^ i % 256).toUInt8

/-- The first `n` bytes and the rest, if there are `n`. -/
def takeBytes (n : Nat) (bytes : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ bytes.length then some (bytes.take n, bytes.drop n) else none

/-- The 24 bytes of an element of `E`, big-endian (`Spec.LeanPcs.elementBytes`). -/
def elementBytes (x : Spec.Field.E) : Bytes := Spec.LeanPcs.elementBytes x

/-- The element of `E` of 24 bytes (`Spec.LeanPcs.elementOfBytes`). -/
def elementOfBytes (bytes : Bytes) : Spec.Field.E := Spec.LeanPcs.elementOfBytes bytes

section With

open Spec.Keccak

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- Keccak-256's sponge on `data` over the permutation `π`: its state after the last permutation (pad10*1 with
`0x01`, rate 136 bytes; `KeccakHash.absorbWith`). -/
def keccakStateWith (data : Bytes) : m KeccakState :=
  absorbWith π (data.length / rate) (Vector.replicate 25 0) data

/-- Keccak-256 over the permutation `π`, its 32 bytes. -/
def keccak256With (data : Bytes) : m Bytes := digestBytes <$> Keccak.keccak256With π data

end With

/-- A Keccak state's rate: its 136 bytes, lanes `0 … 16` little-endian, the first 32 the digest
(`leanvm_statement::transcript::chain_rate`). -/
def rateBytes (state : Spec.Keccak.KeccakState) : Bytes :=
  (List.range 17).flatMap fun i ↦
    Spec.Keccak.wordBytes (Spec.Keccak.F1600.lane state i)

/-- The deployed permutation, Keccak-f[1600], as an oracle of the identity monad: every pure name of `Spec` that
hashes is its `…With` form at it. -/
def keccakPerm (s : Spec.Keccak.KeccakState) : Id Spec.Keccak.KeccakState :=
  pure (Spec.Keccak.keccakF1600 s)

/-- Keccak-256, its 32 bytes (`primitives::hash::hash`): `keccak256With` at Keccak-f[1600]. -/
def keccak256 (data : Bytes) : Bytes := Id.run (keccak256With keccakPerm data)

/-- Bytes `offset .. offset + len` of `data`, zeros past its end (the EVM's `CALLDATALOAD`, `CALLDATACOPY`). -/
def bytesAt (data : Bytes) (offset len : Nat) : Bytes :=
  ((data.drop offset).take len) ++ List.replicate (len - (data.length - offset)) 0

/-- Eight bytes as a `K`-word, big-endian (`crates/membership/quotient/src/statement.rs`'s `words`). -/
def wordOfBytes (bytes : Bytes) : Spec.Field.K := Spec.Field.K.ofBits (beNat bytes)

/-- The first `count` `K`-words of bytes, eight bytes each, big-endian. -/
def wordsOf (count : Nat) (bytes : Bytes) : List Spec.Field.K :=
  (List.range count).map fun k ↦ wordOfBytes ((bytes.drop (8 * k)).take 8)

end LeanPCS.Spec

end
