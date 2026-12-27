-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Bits.Gadgets

/-!
# Little-endian integers and the comparison gadgets

`val bs` is the integer the bits `bs` spell, low bit first (the circuit's order), and `bitsOf n k` the `k` low bits
of `n` (`val_bitsOf`, `bitsOf_val`). On cells that are bits (`bitF` of `Bool`s), over any field of characteristic two:

- `gt_const x c` (one row a bit: `a ∧ gt` where `c`'s bit is set, `a ∨ gt` where it is not) is `val x > c`
  for `c < 2^|x|` (`gtConstG_spec`);
- `any x` (the OR of the bits) is `val x ≠ 0` (`anyG_spec`).

Each is first a function on `Bool`s (`…B`) that the cells' values follow (`…_map`), then that function's meaning.
SampleInBall's comparator `gt` is `Mldsa.Ball.gGt`.
-/

@[expose] public section

namespace Mldsa.Bits

/-! ## Little-endian integers -/

/-- The integer of bits, low bit first. -/
def val : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * val bs

/-- The `k` low bits of `n`, low bit first. -/
def bitsOf (n : ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => decide (n % 2 = 1) :: bitsOf (n / 2) k

/-- No bits spell `0`. -/
@[simp] theorem val_nil : val [] = 0 := rfl

/-- A low bit `b` before `bs` spells `b + 2 · val bs`. -/
@[simp] theorem val_cons (b : Bool) (bs : List Bool) : val (b :: bs) = b.toNat + 2 * val bs := rfl

/-- `k` bits spell less than `2^k`. -/
theorem val_lt : ∀ bs : List Bool, val bs < 2 ^ bs.length
  | [] => by simp
  | b :: bs => by
    have := val_lt bs
    have := Bool.toNat_le b
    rw [val_cons, List.length_cons, pow_succ]
    omega

/-- `bitsOf n k` has `k` bits. -/
@[simp] theorem length_bitsOf (n k : ℕ) : (bitsOf n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [bitsOf, List.length_cons, ih]

/-- The `k` low bits of `n` spell `n mod 2^k`. -/
theorem val_bitsOf (n k : ℕ) : val (bitsOf n k) = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [bitsOf, Nat.mod_one]
  | succ k ih =>
    rw [bitsOf, val_cons, ih, pow_succ, mul_comm (2 ^ k) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- Bits are the low bits of the integer they spell. -/
theorem bitsOf_val : ∀ bs : List Bool, bitsOf (val bs) bs.length = bs
  | [] => rfl
  | b :: bs => by
    have hb := Bool.toNat_le b
    have h2 : (b.toNat + 2 * val bs) / 2 = val bs := by omega
    rw [val_cons, List.length_cons, bitsOf, h2, bitsOf_val bs]
    cases b <;> simp

/-- Two lists of `k` bits are equal when they spell one integer. -/
theorem eq_of_val_eq {xs ys : List Bool} (hl : xs.length = ys.length) (hv : val xs = val ys) : xs = ys := by
  rw [← bitsOf_val xs, ← bitsOf_val ys, hl, hv]

variable {F : Type*} [Field F] [CharP F 2]

/-! ## `gt_const` -/

/-- `gt_const`'s fold over the cells, from `acc`: `a ∧ gt` where `c`'s low bit is set, `a ∨ gt` where it is not. -/
def gtConstFrom (acc : F) : List F → ℕ → F
  | a :: x, c => gtConstFrom (if c % 2 = 1 then andG a acc else orG a acc) x (c / 2)
  | [], _ => acc

/-- The gadget `gt_const x c`: the fold from `0`. -/
def gtConstG (x : List F) (c : ℕ) : F := gtConstFrom 0 x c

/-- `gt_const`'s fold on `Bool`s. -/
def gtConstFromB (acc : Bool) : List Bool → ℕ → Bool
  | a :: x, c => gtConstFromB (if c % 2 = 1 then a && acc else a || acc) x (c / 2)
  | [], _ => acc

/-- `gt_const`'s fold on bit cells is its fold on `Bool`s. -/
theorem gtConstFrom_map : ∀ (acc : Bool) (x : List Bool) (c : ℕ),
    gtConstFrom (bitF acc : F) (x.map bitF) c = bitF (gtConstFromB acc x c)
  | acc, a :: x, c => by
    simp only [List.map_cons, gtConstFrom, gtConstFromB]
    split_ifs
    · rw [andG_bit, gtConstFrom_map]
    · rw [orG_bit, gtConstFrom_map]
  | _, [], _ => rfl

/-- `gt_const`'s fold compares `val x` with `c` (`c < 2^|x|`), `acc` deciding equality. -/
theorem gtConstFromB_iff : ∀ (acc : Bool) (x : List Bool) (c : ℕ), c < 2 ^ x.length →
    (gtConstFromB acc x c = true ↔ c < val x ∨ (val x = c ∧ acc = true))
  | acc, [], c, h => by simp_all [gtConstFromB]
  | acc, a :: x, c, h => by
    have hc : c / 2 < 2 ^ x.length := by
      rw [List.length_cons, pow_succ] at h
      omega
    rw [gtConstFromB, gtConstFromB_iff _ x _ hc, val_cons]
    rcases Nat.mod_two_eq_zero_or_one c with h2 | h2 <;> cases a <;> cases acc <;> simp [h2] <;> omega

/-- **`gt_const` on bits** is `val x > c`, for `c < 2^|x|` (the Rust asserts it). -/
theorem gtConstG_spec (x : List Bool) (c : ℕ) (hc : c < 2 ^ x.length) :
    gtConstG (x.map bitF) c = (bitF (decide (c < val x)) : F) := by
  rw [gtConstG, ← bitF_false, gtConstFrom_map, bitF_inj]
  have := gtConstFromB_iff false x c hc
  by_cases hlt : c < val x <;> simp_all

/-- `gt_const x c = 0`, the assertion the circuit makes, is `val x ≤ c`. -/
theorem gtConstG_eq_zero (x : List Bool) (c : ℕ) (hc : c < 2 ^ x.length) :
    gtConstG (x.map bitF) c = (0 : F) ↔ val x ≤ c := by
  rw [gtConstG_spec x c hc, bitF_eq_zero, decide_eq_false_iff_not, not_lt]

/-! ## `any` -/

/-- The gadget `any x`: `or` folded from `0`, `acc ← or(acc, b)`. -/
def anyG (x : List F) : F := x.foldl orG 0

/-- The `or` fold on bit cells is `||` on `Bool`s. -/
theorem foldl_orG_map : ∀ (acc : Bool) (x : List Bool),
    (x.map bitF).foldl orG (bitF acc : F) = bitF (acc || x.any id)
  | acc, [] => by simp
  | acc, a :: x => by
    rw [List.map_cons, List.foldl_cons, orG_bit, foldl_orG_map, List.any_cons, Bool.or_assoc]
    rfl

/-- Bits spell `0` exactly when every bit is clear. -/
theorem val_eq_zero_iff : ∀ x : List Bool, val x = 0 ↔ x.any id = false
  | [] => by simp
  | a :: x => by
    have := val_eq_zero_iff x
    cases a <;> simp_all

/-- **`any` on bits** is `val x ≠ 0`. -/
theorem anyG_spec (x : List Bool) : anyG (x.map bitF) = (bitF (decide (val x ≠ 0)) : F) := by
  rw [anyG, ← bitF_false, foldl_orG_map, Bool.false_or, bitF_inj]
  have := val_eq_zero_iff x
  cases h : x.any id <;> simp_all

end Mldsa.Bits

end
