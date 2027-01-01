-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Bits.Gadgets
public import LeanPCS.Spec.Membership.Circuit
public import LeanPcs.Common.FieldLaws

/-!
# SampleInBall's `pack` and the numbers bits spell

`crates/mldsa/circuit/src/gadgets.rs`'s gadgets are `Mldsa.Bits.Gadgets`'s, at `K = GF(2^64)`; SampleInBall reads
its bytes with `pack`, Horner's rows `(3, b, acc)` from the top bit (`gPackFrom`, `3 = x + 1` the constant
`Spec.Membership.three`; the Rust's first row `(3, b, 0)` is `b`). `pack` of eight bits is the `K` word of the byte
they spell, `K.ofBits (bitsFrom f k 8)` (`gPackFrom_bitF`): `Σ b_i x^i` over `i < 8` has no carries.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Ball

open Spec.Field Mldsa.Bits

/-- `pack` of the `n` bits `f k, …, f (k + n − 1)`, low first: Horner's rows `(3, f k, ·)` from the top bit
(`Gb::pack`). -/
def gPackFrom (f : Nat → K) : Nat → Nat → K
  | _, 0 => 0
  | k, n + 1 => gate Spec.Membership.three (f k) (gPackFrom f (k + 1) n)

/-- The number the `n` bits `f k, …, f (k + n − 1)` spell, low first. -/
def bitsFrom (f : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | k, n + 1 => (if f k then 1 else 0) + 2 * bitsFrom f (k + 1) n

/-! ## `pack` on bits -/

/-- `n` bits spell a number below `2^n`. -/
theorem bitsFrom_lt (f : Nat → Bool) (k n : Nat) : bitsFrom f k n < 2 ^ n := by
  induction n generalizing k with
  | zero => simp only [bitsFrom, pow_zero, Nat.lt_one_iff]
  | succ n ih =>
    have := ih (k + 1)
    simp only [bitsFrom, pow_succ]
    split <;> omega

/-- One Horner row on a word of at most seven bits: no reduction. -/
theorem row_three_ofBits_small : ∀ m : Fin 128,
    gate Spec.Membership.three 0 (K.ofBits m) = K.ofBits (2 * m) ∧
      gate Spec.Membership.three 1 (K.ofBits m) = K.ofBits (1 + 2 * m) := by
  decide +kernel

/-- `pack` of `n ≤ 8` bits is the `K` word of the number they spell. -/
theorem gPackFrom_bitF (f : Nat → Bool) (k n : Nat) (hn : n ≤ 8) :
    gPackFrom (fun i ↦ bitF (f i)) k n = K.ofBits (bitsFrom f k n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have hlt : bitsFrom f (k + 1) n < 128 :=
      lt_of_lt_of_le (bitsFrom_lt f (k + 1) n) (by
        calc 2 ^ n ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 128 := rfl)
    simp only [gPackFrom, bitsFrom]
    rw [ih (k + 1) (by omega)]
    have h := row_three_ofBits_small ⟨_, hlt⟩
    cases f k
    · simpa only [bitF_false, Bool.false_eq_true, ↓reduceIte, zero_add] using h.1
    · simpa only [bitF_true, ↓reduceIte] using h.2

/-- The bits of a number below `2^8` spell it back (and below `2^9`, its low byte). -/
theorem bitsFrom_testBit : ∀ m : Fin 512, bitsFrom (fun i ↦ m.val.testBit i) 0 8 = m.val % 256 := by
  decide +kernel

/-- `bitsFrom_testBit` at a natural number below `512`. -/
theorem bitsFrom_testBit' (m : Nat) (hm : m < 512) : bitsFrom (fun i ↦ m.testBit i) 0 8 = m % 256 :=
  bitsFrom_testBit ⟨m, hm⟩

end Mldsa.Ball
