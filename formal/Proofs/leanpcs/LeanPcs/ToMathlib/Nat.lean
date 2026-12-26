/-
  LeanPcs.ToMathlib.Nat

  General `Nat` lemmas Mathlib does not state, in Mathlib's namespace and naming.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Attr.Core
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.Basic

namespace Nat

public section

/-- Adding `2^e` to a number with bit `e` clear sets bit `e` and keeps the others. -/
theorem testBit_add_two_pow {x e : ℕ} (h : x.testBit e = false) (t : ℕ) :
    (x + 2 ^ e).testBit t = (x.testBit t || decide (t = e)) := by
  have hr : x % 2 ^ (e + 1) < 2 ^ e := Nat.lt_pow_two_of_testBit _ fun i hi ↦ by
    rw [Nat.testBit_mod_two_pow]
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · simp [show ¬i < e + 1 by omega]
    · simp [h]
  have hx := (Nat.div_add_mod x (2 ^ (e + 1))).symm
  have hlt : 2 ^ e + x % 2 ^ (e + 1) < 2 ^ (e + 1) := by
    have := Nat.pow_succ 2 e
    omega
  rw [show x + 2 ^ e = 2 ^ (e + 1) * (x / 2 ^ (e + 1)) + (2 ^ e + x % 2 ^ (e + 1)) by omega,
    Nat.testBit_two_pow_mul_add _ hlt]
  conv_rhs => rw [hx, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  rcases lt_trichotomy t e with hte | rfl | hte
  · simp [Nat.lt_succ_of_lt hte, Nat.testBit_two_pow_add_gt hte, Nat.ne_of_lt hte]
  · have hb : (x % 2 ^ (t + 1)).testBit t = false := by rw [Nat.testBit_mod_two_pow]; simpa
    simp [Nat.testBit_two_pow_add_eq, hb]
  · simp [show ¬t < e + 1 by omega, (Nat.ne_of_lt hte).symm]

end

end Nat
