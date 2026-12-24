module

public import Common.FieldLaws
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# π2's circuit: bits as words of `K`

A bit is the word `0` or `1` of `K = GF(2^64)` (`ofBool`). In characteristic two the sum of bits is their exclusive or
and `a + c + b·c` is χ's `a ⊕ (¬b ∧ c)` (`ofBool_xor`, `ofBool_chi`); a word equal to its square is a bit
(`eq_ofBool_of_sq`: `b² = b` has the two roots `0, 1` in a field), which is how the circuit's free bits are checked
(`crates/leanvm/rec/src/circuit/units.rs`, `Bools`).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters

/-- A bit as a word of `K`. -/
def ofBool (b : Bool) : K := if b then 1 else 0

theorem one_add_one : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1

@[simp] theorem ofBool_true : ofBool true = 1 := rfl
/-- `ofBool false` is `0`. -/
@[simp] theorem ofBool_false : ofBool false = 0 := rfl

/-- The exclusive or of two bits is their sum in `K`. -/
theorem ofBool_xor (a b : Bool) : ofBool (a ^^ b) = ofBool a + ofBool b := by
  cases a <;> cases b <;> simp [ofBool, one_add_one]

/-- χ's bit `a ⊕ (¬b ∧ c)` is `a + c + b·c` in `K`. -/
theorem ofBool_chi (a b c : Bool) : ofBool (a ^^ (!b && c)) = ofBool a + ofBool c + ofBool b * ofBool c := by
  cases a <;> cases b <;> cases c <;> simp [ofBool, one_add_one]

/-- `ofBool` is injective. -/
theorem ofBool_injective : Function.Injective ofBool := by
  intro a b h
  cases a <;> cases b <;> simp_all [ofBool]

/-- **A word equal to its square is a bit.** -/
theorem eq_ofBool_of_sq {x : K} (h : x * x = x) : ∃ b, x = ofBool b := by
  have h' : x * (x + 1) = 0 := by rw [mul_add, h, mul_one]; exact CharTwo.add_self_eq_zero x
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact ⟨false, h0⟩
  · exact ⟨true, by rw [ofBool_true]; exact (CharTwo.add_eq_zero.mp h1)⟩

/-- The bit a word is, read off its lane (`true` iff it is not `0`). -/
def toBool (x : K) : Bool := x != 0

/-- `toBool` reads back the bit that `ofBool` wrote. -/
theorem toBool_ofBool (b : Bool) : toBool (ofBool b) = b := by
  cases b <;> rfl

/-- A word equal to its square is the word of its bit. -/
theorem eq_ofBool_toBool {x : K} (h : x * x = x) : x = ofBool (toBool x) := by
  obtain ⟨b, rfl⟩ := eq_ofBool_of_sq h
  rw [toBool_ofBool]

end Pi2.Circuit

end
