-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F0.Circ.Shake320Spec
import Base.Evm.Words

@[expose] public section

/-!
# Bytes as bits, and the statement bit by bit

`bitOf bytes q` is bit `q % 8` of byte `q / 8`. `h40_bits`: the bits of `h40(tag, data)` for a message of at most
`103` bytes are `ShakeBits.hash` of the bits of `tag32 tag ‖ data` (`shake320_bits`); `foldl_bytes_testBit`: bit `j`
of a big-endian number of bytes is bit `j % 8` of the byte `j / 8` from the end. `secretOfBits` decodes the circuit's
input bits into a `Secret` (`bitOf_bytesOfBits`, `bitsToNat_testBit`).
-/

namespace Membership.F0.PcsCircuit

open LeanPcs.Protocol
open Base.Keccak

/-! ## Numbers and bytes from bits -/

/-- A little-endian list of bits as a number. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Bit `t` of `bitsToNat bs` is entry `t` of `bs`. -/
theorem bitsToNat_testBit : ∀ (bs : List Bool) (t : Nat), (bitsToNat bs).testBit t = bs.getD t false
  | [], t => by simp [bitsToNat]
  | b :: bs, 0 => by cases b <;> simp [bitsToNat, Nat.add_mul_mod_self_left]
  | b :: bs, t + 1 => by
    rw [Nat.testBit_add_one]
    have : ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 = bitsToNat bs := by cases b <;> simp; omega
    rw [bitsToNat, this, bitsToNat_testBit bs t]
    simp

/-- `bitsToNat bs` is below `2^bs.length`. -/
theorem bitsToNat_lt : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have := bitsToNat_lt bs
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- The byte whose bit `t` is `f t`. -/
def byteOfBits (f : Nat → Bool) : UInt8 := (bitsToNat ((List.range 8).map f)).toUInt8

/-- Bit `t < 8` of `byteOfBits f` is `f t`. -/
theorem byteOfBits_testBit (f : Nat → Bool) (t : Nat) (ht : t < 8) :
    (byteOfBits f).toNat.testBit t = f t := by
  have hlt := bitsToNat_lt ((List.range 8).map f)
  simp only [List.length_map, List.length_range] at hlt
  simp only [byteOfBits, Nat.toUInt8]
  rw [UInt8.toNat_ofNat_of_lt' (by simpa [UInt8.size] using hlt), bitsToNat_testBit]
  simp [ht]

/-- The `n` bytes whose bits are `f 0, f 1, …, f (8n − 1)`, byte order, low bit first. -/
def bytesOfBits (n : Nat) (f : Nat → Bool) : List UInt8 :=
  (List.range n).map fun p => byteOfBits fun t => f (8 * p + t)

/-- `bytesOfBits n f` has `n` bytes. -/
theorem bytesOfBits_length (n : Nat) (f : Nat → Bool) : (bytesOfBits n f).length = n := by simp [bytesOfBits]

/-- Bit `k < 8n` of `bytesOfBits n f` is `f k`. -/
theorem bitOf_bytesOfBits (n : Nat) (f : Nat → Bool) (k : Nat) (hk : k < 8 * n) :
    bitOf (bytesOfBits n f) k = f k := by
  simp only [bitOf, bytesOfBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
    (show k / 8 < n by omega), Option.map_some, Option.getD_some]
  rw [byteOfBits_testBit _ _ (Nat.mod_lt _ (by decide))]
  congr 1; omega

/-- The bits a level takes: the sibling's `320`, then the direction. -/
def levelBits : Nat := 321

/-- The secret whose input bits are `bits`: `x`'s `256`, then each level's `320` sibling bits and its direction
bit. -/
def secretOfBits (bits : Nat → Bool) : Secret where
  x := bytesOfBits 32 bits
  siblings := (List.range depth).map fun i => bytesOfBits 40 fun j => bits (256 + 321 * i + j)
  directions := bitsToNat ((List.range depth).map fun i => bits (256 + 321 * i + 320))

/-! ## Hashes of tagged messages -/

theorem bitOf_append (A B : List UInt8) (p : Nat) :
    bitOf (A ++ B) p = if p < 8 * A.length then bitOf A p else bitOf B (p - 8 * A.length) := by
  simp only [bitOf, List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h : p < 8 * A.length
  · have : p / 8 < A.length := by omega
    simp [h, this]
  · have : ¬ p / 8 < A.length := by omega
    simp only [h, this, ite_false]
    rw [show p / 8 - A.length = (p - 8 * A.length) / 8 by omega, show p % 8 = (p - 8 * A.length) % 8 by omega]

/-- `ShakeBits.hash L` depends only on the first `8 L` message bits. -/
theorem hash_congr {L : Nat} {m m' : Nat → Bool} (h : ∀ p < 8 * L, m p = m' p) (k : Nat) (hk : k < 320) :
    ShakeBits.hash L m k = ShakeBits.hash L m' k := by
  have hI : BitsEq (ShakeBits.init L m) (ShakeBits.init L m') := by
    intro i hi z hz
    simp only [ShakeBits.init]
    split
    · exact h _ (by assumption)
    · rfl
  exact foldl_round_congr _ hI _ (by omega) _ (mod64_lt k)

/-- `tag32 tag` has `32` bytes. -/
theorem tag32_length (tag : List UInt8) : (Spec.Frame.tag32 tag).length = 32 := by
  simp only [Spec.Frame.tag32, Spec.Frame.tagBytes, List.length_append, List.length_take, List.length_replicate]
  omega

/-- **The bits of `h40(tag, data)`**, for a message `tag32 tag ‖ data` of one block: `ShakeBits.hash` of the bits of
the tag, then of the data. -/
theorem h40_bits (tag data : List UInt8) (hd : data.length ≤ 103) (m : Nat → Bool)
    (hm : ∀ p < 8 * (32 + data.length), m p =
      if p < 256 then bitOf (Spec.Frame.tag32 tag) p else bitOf data (p - 256)) (k : Nat) (hk : k < 320) :
    ShakeBits.hash (32 + data.length) m k = bitOf (Spec.Frame.h40 tag data) k := by
  have hl : (Spec.Frame.tag32 tag ++ data).length = 32 + data.length := by
    rw [List.length_append, tag32_length]
  rw [h40_eq_S320, shake320_bits _ (by omega) k hk, hl]
  refine hash_congr (fun p hp => ?_) k hk
  rw [hm p hp, bitOf_append, tag32_length]

/-- The first `n` bytes keep their bits below `8 n`. -/
theorem bitOf_take (l : List UInt8) (n k : Nat) (hk : k < 8 * n) : bitOf (l.take n) k = bitOf l k := by
  simp only [bitOf, List.getD_eq_getElem?_getD, List.getElem?_take, show k / 8 < n by omega, ite_true]

/-- `h40` returns `40` bytes. -/
theorem h40_length (tag data : List UInt8) : (Spec.Frame.h40 tag data).length = 40 := PcsUse.length_h40 _ _

/-! ## The public words -/

/-- A big-endian number of bytes: bit `j` is bit `j % 8` of the byte `j / 8` from the end. -/
theorem foldl_bytes_testBit (g : Nat → Nat) (hg : ∀ k, g k < 256) :
    ∀ (n j : Nat), j < 8 * n →
      ((List.range n).foldl (fun acc k => acc * 256 + g k) 0).testBit j = (g (n - 1 - j / 8)).testBit (j % 8)
  | 0, j, hj => by omega
  | n + 1, j, hj => by
    have ih := foldl_bytes_testBit g hg n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (fun acc k => acc * 256 + g k) 0 = F at ih ⊢
    rw [show F * 256 + g n = 2 ^ 8 * F + g n by omega,
      Nat.testBit_two_pow_mul_add _ (show g n < 2 ^ 8 from hg n)]
    by_cases h : j < 8
    · rw [ite_eq_left h, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]; simp
    · rw [ite_eq_right h, ih (j - 8) (by omega), show n - 1 - (j - 8) / 8 = n + 1 - 1 - j / 8 by omega,
        show (j - 8) % 8 = j % 8 by omega]

end Membership.F0.PcsCircuit

end
