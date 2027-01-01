-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import LeanPCS.Spec.Mldsa.Fips204.Encode

/-!
# FIPS 204's bit strings, entry by entry

The facts about lists of bits and bytes the encodings need: an entry of a concatenation of pieces of one length
(`getElem?_flatMap_uniform`, `bitOf_flatMap_uniform`), BitsToInteger's bits (`testBit_bitsToInteger`), BytesToBits
and BitsToBytes as `Spec.bitOf` (`getD_bytesToBits`, `bitOf_bitsToBytes`).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Fips

open Spec.Mldsa.Fips204

/-- **An entry of a concatenation of pieces of length `m`**: entry `r < m` of piece `i`. -/
theorem getElem?_flatMap_uniform {α β : Type} (f : α → List β) (m : Nat) (hf : ∀ x, (f x).length = m) :
    ∀ (l : List α) (i r : Nat), r < m → (l.flatMap f)[m * i + r]? = l[i]?.bind fun x ↦ (f x)[r]?
  | [], i, r, _ => by simp
  | x :: l, 0, r, hr => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; exact hr)]
    rfl
  | x :: l, i + 1, r, hr => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega), hf,
      show m * (i + 1) + r - m = m * i + r by rw [Nat.mul_succ]; omega]
    exact getElem?_flatMap_uniform f m hf l i r hr

/-- A concatenation of `l.length` pieces of length `m` has length `m · l.length`. -/
theorem length_flatMap_uniform {α β : Type} (f : α → List β) (m : Nat) (hf : ∀ x, (f x).length = m) :
    ∀ l : List α, (l.flatMap f).length = m * l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_uniform f m hf l, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

/-- `IntegerToBits(x, α)` has `α` bits. -/
theorem length_integerToBits (x α : Nat) : (integerToBits x α).length = α := by
  rw [integerToBits, List.length_map, List.length_range]

/-- `BitsToBytes(y)` has `|y| / 8` bytes. -/
theorem length_bitsToBytes (y : List Bool) : (bitsToBytes y).length = y.length / 8 := by
  rw [bitsToBytes, List.length_map, List.length_range]

/-- **A bit of a concatenation of byte strings of `m` bytes**: bit `r < 8m` of piece `i`. -/
theorem bitOf_flatMap_uniform {α : Type} (f : α → Spec.Bytes) (m : Nat) (hf : ∀ x, (f x).length = m)
    (l : List α) {i : Nat} (hi : i < l.length) {r : Nat} (hr : r < 8 * m) :
    Spec.bitOf (l.flatMap f) (8 * m * i + r) = Spec.bitOf (f l[i]) r := by
  unfold Spec.bitOf
  rw [show (8 * m * i + r) / 8 = m * i + r / 8 by rw [Nat.mul_assoc]; omega,
    show (8 * m * i + r) % 8 = r % 8 by rw [Nat.mul_assoc]; omega, List.getD_eq_getElem?_getD,
    getElem?_flatMap_uniform f m hf l i (r / 8) (by omega), List.getElem?_eq_getElem hi, Option.bind_some,
    List.getD_eq_getElem?_getD]

/-- `BitsToInteger` of a bit and the rest. -/
theorem bitsToInteger_cons (b : Bool) (y : List Bool) :
    bitsToInteger (b :: y) = 2 * bitsToInteger y + if b then 1 else 0 := rfl

/-- **The bits of `BitsToInteger(y)` are `y`**, low bit first, zeros past its end. -/
theorem testBit_bitsToInteger : ∀ (y : List Bool) (j : Nat), (bitsToInteger y).testBit j = y.getD j false
  | [], j => by simp [bitsToInteger]
  | b :: y, 0 => by
    rw [bitsToInteger_cons, Nat.testBit_zero, List.getD_cons_zero]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      omega
    · simp only [↓reduceIte, decide_eq_true_eq]
      omega
  | b :: y, j + 1 => by
    rw [bitsToInteger_cons, Nat.testBit_succ, List.getD_cons_succ, ← testBit_bitsToInteger y j]
    congr 1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte]
      omega

/-- `BitsToInteger(y) < 2^|y|`. -/
theorem bitsToInteger_lt : ∀ y : List Bool, bitsToInteger y < 2 ^ y.length
  | [] => by simp [bitsToInteger]
  | b :: y => by
    have := bitsToInteger_lt y
    rw [bitsToInteger_cons, List.length_cons, Nat.pow_succ]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte]
      omega

/-- **BytesToBits, bit by bit**: bit `t` of `BytesToBits(z)` is `Spec.bitOf z t`. -/
theorem getD_bytesToBits (z : Spec.Bytes) (t : Nat) : (bytesToBits z).getD t false = Spec.bitOf z t := by
  unfold bytesToBits Spec.bitOf
  have e := getElem?_flatMap_uniform (fun b : UInt8 ↦ integerToBits b.toNat 8) 8 (fun _ ↦ length_integerToBits _ _)
    z (t / 8) (t % 8) (by omega)
  rw [Nat.div_add_mod] at e
  rw [List.getD_eq_getElem?_getD, e, List.getD_eq_getElem?_getD]
  cases z[t / 8]? with
  | none => simp
  | some b =>
    simp only [Option.bind_some, Option.getD_some, integerToBits,
      List.getElem?_map, List.getElem?_range (show t % 8 < 8 by omega), Option.map_some]

/-- **BitsToBytes, bit by bit**: bit `k` of `BitsToBytes(y)` is `y[k]`, for `k` in its whole bytes. -/
theorem bitOf_bitsToBytes (y : List Bool) {k : Nat} (hk : k < 8 * (y.length / 8)) :
    Spec.bitOf (bitsToBytes y) k = y.getD k false := by
  unfold Spec.bitOf bitsToBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
    Option.getD_some]
  have hlt : bitsToInteger ((y.drop (8 * (k / 8))).take 8) < 256 := by
    have h1 := bitsToInteger_lt ((y.drop (8 * (k / 8))).take 8)
    have h2 : ((y.drop (8 * (k / 8))).take 8).length ≤ 8 := by rw [List.length_take]; omega
    have h3 : 2 ^ ((y.drop (8 * (k / 8))).take 8).length ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) h2
    have h4 : (2 : Nat) ^ 8 = 256 := rfl
    omega
  have hu : ∀ n : Nat, n.toUInt8.toNat = n % 256 := fun n ↦ by simp
  rw [hu, Nat.mod_eq_of_lt hlt, testBit_bitsToInteger, List.getD_eq_getElem?_getD, List.getElem?_take,
    ite_eq_left (by omega), List.getElem?_drop, List.getD_eq_getElem?_getD, show 8 * (k / 8) + k % 8 = k by omega]

end Mldsa.Fips

end
