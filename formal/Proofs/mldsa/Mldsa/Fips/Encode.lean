-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Fips.Lists
public import Mldsa.Fips.Rounding
public import LeanPCS.Spec.Mldsa.Fips204.Verify

/-!
# w1Encode as the bits the circuit hashes

FIPS 204's w1Encode (Algorithm 28: SimpleBitPack of each polynomial, 4 bits a coefficient, low bit first) is the
bit string `crates/mldsa/circuit/src/circuit.rs` feeds to `H` after `μ`: coefficient `n` of polynomial `i`, bit `b`,
at bit `(256 i + n) · 4 + b` (`bitOf_w1Encode`), 1024 bytes in all (`w1Encode_length`). With the circuit's four
UseHint bits (`Mldsa.Bits.circuit_useHint`: `bitsOf (UseHint(h, w)) 4`), the bit there is that output bit
(`bitOf_w1Encode_w1Of`).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Fips

open Spec.Mldsa.Fips204

/-- w1Encode's packing bound: `(q − 1)/(2γ2) − 1 = 15`. -/
theorem w1_bound : (q - 1) / (2 * gamma2) - 1 = 15 := rfl

/-- `bitlen 15 = 4`. -/
theorem bitlen_15 : bitlen 15 = 4 := rfl

/-- SimpleBitPack at `15` makes `128` bytes. -/
theorem simpleBitPack_length (p : Poly) : (simpleBitPack p 15).length = 128 := by
  rw [simpleBitPack, length_bitsToBytes, length_flatMap_uniform _ (bitlen 15) (fun _ ↦ length_integerToBits _ _),
    Vector.length_toList, bitlen_15]

/-- SimpleBitPack at `15`, bit by bit: bit `b < 4` of coefficient `n` at `4 n + b`. -/
theorem bitOf_simpleBitPack (p : Poly) (n : Fin 256) {b : Nat} (hb : b < 4) :
    Spec.bitOf (simpleBitPack p 15) (4 * n + b) = p[n].toNat.testBit b := by
  have hlen : (p.toList.flatMap fun wi ↦ integerToBits wi.toNat (bitlen 15)).length = 1024 := by
    rw [length_flatMap_uniform _ (bitlen 15) (fun _ ↦ length_integerToBits _ _), Vector.length_toList, bitlen_15]
  unfold simpleBitPack
  rw [bitOf_bitsToBytes _ (by rw [hlen]; omega), List.getD_eq_getElem?_getD,
    getElem?_flatMap_uniform (fun wi : Int ↦ integerToBits wi.toNat (bitlen 15)) 4
      (fun _ ↦ by rw [length_integerToBits, bitlen_15]) p.toList n b hb,
    List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact n.isLt), Option.bind_some]
  simp only [bitlen_15, integerToBits, List.getElem?_map, List.getElem?_range hb, Option.map_some,
    Option.getD_some, Vector.getElem_toList, Fin.getElem_fin]

/-- **w1Encode makes `1024` bytes.** -/
theorem w1Encode_length (w1 : Vector Poly 8) : (w1Encode w1).length = 1024 := by
  unfold w1Encode
  rw [w1_bound, length_flatMap_uniform _ 128 simpleBitPack_length, Vector.length_toList]

/-- **w1Encode, bit by bit**: bit `b < 4` of coefficient `n` of polynomial `i` is at `(256 i + n) · 4 + b`, the
circuit's order. -/
theorem bitOf_w1Encode (w1 : Vector Poly 8) (i : Fin 8) (n : Fin 256) {b : Nat} (hb : b < 4) :
    Spec.bitOf (w1Encode w1) ((256 * i + n) * 4 + b) = (w1[i][n]).toNat.testBit b := by
  unfold w1Encode
  rw [w1_bound, show (256 * (i : Nat) + n) * 4 + b = 8 * 128 * i + (4 * n + b) by omega,
    bitOf_flatMap_uniform (fun p ↦ simpleBitPack p 15) 128 simpleBitPack_length w1.toList
      (by rw [Vector.length_toList]; exact i.isLt) (by omega)]
  simp only [Vector.getElem_toList, Fin.getElem_fin]
  exact bitOf_simpleBitPack _ n hb

/-- The `k` low bits of `x` (`Mldsa.Bits.bitsOf`) are its `testBit`s. -/
theorem getD_bitsOf : ∀ (m x k : Nat), k < m → (Mldsa.Bits.bitsOf x m).getD k false = x.testBit k
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, x, 0, _ => by
    rw [Mldsa.Bits.bitsOf, List.getD_cons_zero, Nat.testBit_zero]
  | m + 1, x, k + 1, h => by
    rw [Mldsa.Bits.bitsOf, List.getD_cons_succ, getD_bitsOf m (x / 2) k (by omega), Nat.testBit_succ]

/-- **The hashed bit is the circuit's UseHint bit**: bit `(256 i + n) · 4 + b` of `w1Encode(w'1)`,
`w'1 = UseHint(h, w)` (FIPS's `w1Of`), is bit `b` of the circuit's output `bitsOf (useHint h w) 4`. -/
theorem bitOf_w1Encode_w1Of (h : Hint) (w : Vector Poly 8) (i : Fin 8) (n : Fin 256) {b : Nat} (hb : b < 4) :
    Spec.bitOf (w1Encode (w1Of h w)) ((256 * i + n) * 4 + b) =
      (Mldsa.Bits.bitsOf (useHint h[i][n] w[i][n]).toNat 4).getD b false := by
  rw [bitOf_w1Encode _ i n hb, getD_bitsOf 4 _ b hb]
  simp only [w1Of, Fin.getElem_fin, Vector.getElem_ofFn]

/-- `bitOf_w1Encode_w1Of` at a stream position `p < 8192`: polynomial `p / 1024`, coefficient `p % 1024 / 4`, bit
`p % 4`. -/
theorem bitOf_w1Encode_w1Of' (h : Hint) (w : Vector Poly 8) {p : Nat} (hp : p < 8 * 1024) :
    Spec.bitOf (w1Encode (w1Of h w)) p =
      (Mldsa.Bits.bitsOf (useHint h[p / 1024][p % 1024 / 4] w[p / 1024][p % 1024 / 4]).toNat 4).getD
        (p % 4) false := by
  have e := bitOf_w1Encode_w1Of h w ⟨p / 1024, by omega⟩ ⟨p % 1024 / 4, by omega⟩ (b := p % 4) (by omega)
  rw [show (256 * (p / 1024) + p % 1024 / 4) * 4 + p % 4 = p by omega] at e
  exact e

end Mldsa.Fips

end
