module

public import LeanPCS.Spec.Bytes
public import LeanPCS.Spec.Mldsa.Fips204.Ntt

/-!
# ML-DSA-87: encodings

FIPS 204 §7.1–7.2: bits and bytes (Algorithms 9–13), SimpleBitPack (16), SimpleBitUnpack (18), BitUnpack (19),
HintBitUnpack (21), pkDecode (23), sigDecode (27) and w1Encode (28). Bit strings are `List Bool`, little-endian
within a byte (BytesToBits). `crates/mldsa/circuit/src/mldsa.rs`: `pack`, `unpack`, `w1_encode`,
`PublicKey::decode`, `Signature::decode`.
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Fips204

/-- **IntegerToBits** (Algorithm 9): `x mod 2^α`, `α` bits, low bit first. -/
def integerToBits (x α : Nat) : List Bool := (List.range α).map fun i ↦ x.testBit i

/-- **BitsToInteger** (Algorithm 10): the integer of a bit string, low bit first. -/
def bitsToInteger (y : List Bool) : Nat := y.foldr (fun bit acc ↦ 2 * acc + if bit then 1 else 0) 0

/-- **BytesToBits** (Algorithm 13): each byte's eight bits, low bit first. -/
def bytesToBits (z : Bytes) : List Bool := z.flatMap fun b ↦ integerToBits b.toNat 8

/-- **BitsToBytes** (Algorithm 12): bit `i` adds `2^(i mod 8)` to byte `⌊i/8⌋`; the bit string's length a multiple
of 8. -/
def bitsToBytes (y : List Bool) : Bytes :=
  (List.range (y.length / 8)).map fun i ↦ (bitsToInteger ((y.drop (8 * i)).take 8)).toUInt8

/-- **SimpleBitPack** (Algorithm 16): each coefficient in `bitlen b` bits (coefficients in `[0, b]`). -/
def simpleBitPack (w : Poly) (b : Nat) : Bytes :=
  bitsToBytes (w.toList.flatMap fun wi ↦ integerToBits wi.toNat (bitlen b))

/-- The `c` bits of coefficient `i` in a bit string: `z[ic], …, z[ic + c − 1]`. -/
def bitsAt (z : Array Bool) (c i : Nat) : List Bool := (z.extract (i * c) (i * c + c)).toList

/-- **SimpleBitUnpack** (Algorithm 18): coefficient `i` from bits `ic … ic + c − 1`, `c = bitlen b`. -/
def simpleBitUnpack (v : Bytes) (b : Nat) : Poly :=
  let c := bitlen b
  let z := (bytesToBits v).toArray
  Vector.ofFn fun i ↦ (bitsToInteger (bitsAt z c i) : Int)

/-- **BitUnpack** (Algorithm 19): coefficient `i` is `b` minus the integer of bits `ic … ic + c − 1`,
`c = bitlen (a + b)`. -/
def bitUnpack (v : Bytes) (a b : Nat) : Poly :=
  let c := bitlen (a + b)
  let z := (bytesToBits v).toArray
  Vector.ofFn fun i ↦ (b : Int) - bitsToInteger (bitsAt z c i)

/-- A hint: `k` polynomials of `R_2`, as their coefficients' bits. -/
abbrev Hint := Vector (Vector Bool 256) 8

/-- The zero hint. -/
def Hint.zero : Hint := Vector.replicate 8 (Vector.replicate 256 false)

/-- Byte `i` of `y` as a number (`0` past its end). -/
def byteAt (y : Bytes) (i : Nat) : Nat := (y.getD i 0).toNat

/-- HintBitUnpack's steps 7–14 for `h[i]`: the indices `first ≤ Index < last`, each `y[Index]` set in `hi`,
rejecting a non-increasing pair (step 9). -/
def hintPolyUnpack (y : Bytes) (first last : Nat) : Option (Vector Bool 256) :=
  (List.range (last - first)).foldlM (fun hi t ↦
    let index := first + t
    if index > first ∧ byteAt y (index - 1) ≥ byteAt y index then none
    else some (hi.setIfInBounds (byteAt y index) true)) (Vector.replicate 256 false)

/-- **HintBitUnpack** (Algorithm 21): the hint of `y` (`ω + k` bytes), or `none` (`⊥`) on a malformed `y`: a count
`y[ω + i]` below `Index` or above `ω` (step 4), indices not increasing within a polynomial (step 9), a nonzero byte
after the last index (step 17). -/
def hintBitUnpack (y : Bytes) : Option Hint := do
  let (h, index) ← (List.range k).foldlM (fun (h, index) i ↦
      let last := byteAt y (omega + i)
      if last < index ∨ last > omega then none
      else (fun hi ↦ (h.setIfInBounds i hi, last)) <$> hintPolyUnpack y index last) (Hint.zero, 0)
  if (List.range (omega - index)).any (fun t ↦ byteAt y (index + t) ≠ 0) then none else some h

/-- The bits a coefficient of `t1` takes in a public key, `bitlen(q − 1) − d = 10`. -/
def t1Bits : Nat := bitlen (q - 1) - d

/-- A public key, decoded: `ρ` and `t1`. -/
structure PublicKey where
  rho : Bytes
  t1 : Vector Poly 8

/-- **pkDecode** (Algorithm 23): `ρ` (32 bytes) and the `k` polynomials of `t1`, `SimpleBitUnpack(·, 2^10 − 1)` of
`32 · 10` bytes each. -/
def pkDecode (pk : Bytes) : PublicKey :=
  let bytesPer := 32 * t1Bits
  { rho := pk.take 32
    t1 := Vector.ofFn fun i ↦ simpleBitUnpack ((pk.drop (32 + bytesPer * i)).take bytesPer) (2 ^ t1Bits - 1) }

/-- A signature, decoded: the commitment hash `c̃`, the response `z` (coefficients in `[−γ1 + 1, γ1]` from
sigDecode), the hint `h`. -/
structure Signature where
  ctilde : Bytes
  z : Vector Poly 7
  h : Hint

/-- The bytes of one polynomial of `z` in a signature, `32 · (1 + bitlen(γ1 − 1)) = 640`. -/
def zPolyBytes : Nat := 32 * (1 + bitlen (gamma1 - 1))

/-- **sigDecode** (Algorithm 27): `c̃` (`λ/4` bytes), the `ℓ` polynomials of `z` (`BitUnpack(·, γ1 − 1, γ1)`), and
the hint (`HintBitUnpack` of the last `ω + k` bytes); `none` where the hint is `⊥`. -/
def sigDecode (sigma : Bytes) : Option Signature :=
  let ctilde := sigma.take ctildeBytes
  let z : Vector Poly 7 := Vector.ofFn fun i ↦
    bitUnpack ((sigma.drop (ctildeBytes + zPolyBytes * i)).take zPolyBytes) (gamma1 - 1) gamma1
  (fun h ↦ { ctilde, z, h }) <$> hintBitUnpack (sigma.drop (ctildeBytes + zPolyBytes * l))

/-- **w1Encode** (Algorithm 28): each polynomial of `w1` by `SimpleBitPack(·, (q − 1)/(2γ2) − 1)`, 4 bits a
coefficient. -/
def w1Encode (w1 : Vector Poly 8) : Bytes :=
  w1.toList.flatMap fun p ↦ simpleBitPack p ((q - 1) / (2 * gamma2) - 1)

end LeanPCS.Spec.Mldsa.Fips204

end
