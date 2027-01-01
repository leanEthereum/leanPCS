module

public import LeanPCS.Spec.Mldsa.Fips204.Encode

/-!
# ML-DSA-87: sigEncode

FIPS 204 §7.2: BitPack (Algorithm 17), HintBitPack (Algorithm 20) and sigEncode (Algorithm 26), on IntegerToBits
(Algorithm 9) and BitsToBytes (Algorithm 12) of `Spec.Mldsa.Fips204.Encode`. The verifier never encodes: sigEncode
states the byte string of a decoded signature, sigDecode's inverse on signatures with `λ/4` bytes of `c̃`, `z`'s
coefficients in `[−γ1 + 1, γ1]` and at most `ω` ones in the hint (`Mldsa.Fips.sigDecode_sigEncode`).
`mldsa-fips204-diff` checks `sigEncode (sigDecode σ) = σ` on OpenSSL's signatures and the Rust's edited ones.
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Fips204

/-- **BitPack** (Algorithm 17): each coefficient `w_i` as `IntegerToBits(b − w_i, bitlen(a + b))`, then BitsToBytes
(coefficients in `[−a, b]`). -/
def bitPack (w : Poly) (a b : Nat) : Bytes :=
  bitsToBytes (w.toList.flatMap fun wi ↦ integerToBits ((b : Int) - wi).toNat (bitlen (a + b)))

/-- **HintBitPack** (Algorithm 20): `y`, `ω + k` zero bytes, and `Index = 0`; for each polynomial `h[i]` and each
`j` with `h[i]_j ≠ 0`, `y[Index] ← j` and `Index ← Index + 1`; after `h[i]`, `y[ω + i] ← Index` (at most `ω` ones in
`h`). -/
def hintBitPack (h : Hint) : Bytes :=
  ((List.range k).foldl (fun (y, index) i ↦
      let (y, index) := (List.range 256).foldl (fun (y, index) j ↦
          if h[i]![j]! then (y.set index j.toUInt8, index + 1) else (y, index)) (y, index)
      (y.set (omega + i) index.toUInt8, index))
    (List.replicate (omega + k) (0 : UInt8), 0)).1

/-- **sigEncode** (Algorithm 26): `c̃`, then each polynomial of `z` by `BitPack(·, γ1 − 1, γ1)`, then
`HintBitPack(h)`. -/
def sigEncode (sig : Signature) : Bytes :=
  sig.ctilde ++ sig.z.toList.flatMap (fun zi ↦ bitPack zi (gamma1 - 1) gamma1) ++ hintBitPack sig.h

end LeanPCS.Spec.Mldsa.Fips204

end
