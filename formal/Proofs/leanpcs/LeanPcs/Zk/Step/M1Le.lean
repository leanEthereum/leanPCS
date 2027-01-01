module

public import LeanPcs.Zk.Step.M1Hits
public import LeanPcs.Zk.Step.M1Leaf
public import LeanPcs.Zk.Step.M1Plain

/-!
# Events after a draw, and the room of `m1Error`

What the bound on `M1` (`prEvent_m1_le`, `m1_le_proved`, `LeanPcs.Zk.Masked.Step.M1Le`) reads that is not of
the layout.

* `prEvent_bind_le_of_imp`, `prEvent_bind_le_add_const`: events after a common draw.
* `hashedRoom`: the room for the queries of `H` in `m1Error`; `guesses_le`: the guesses' term, for a number of
  queries within it, is within the part of `m1Error` that `leafBadError` leaves.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-! ## Events after a draw -/

section Prob

variable {α β : Type}

/-- An event of a continuation that implies an event of the draw is at most as likely. -/
theorem prEvent_bind_le_of_imp (mx : ProbComp α) (f : α → ProbComp β) (p : α → Prop)
    (q : β → Prop) (h : ∀ a, ∀ b ∈ support (f a), q b → p a) :
    Pr{let b ← mx >>= f}[q b] ≤ Pr{let a ← mx}[p a] :=
  prEvent_bind_le_prEvent_of_support mx f p q fun a _ hp ↦
    prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hq ↦ hp (h a b hb hq)

/-- A bound on the event of every continuation by an event of another continuation plus a
constant survives a common draw. -/
theorem prEvent_bind_le_add_const (mx : ProbComp α) (f : α → ProbComp β) (g : α → ProbComp Prop)
    (q : β → Prop) (κ : ℝ≥0∞) (h : ∀ a, Pr{let y ← f a}[q y] ≤ Pr{let b ← g a}[b] + κ) :
    Pr{let y ← mx >>= f}[q y] ≤ Pr{let b ← mx >>= g}[b] + κ := by
  rw [map_bind, prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent]
  calc ∑' a, Pr{let z ← mx}[z = a] * Pr{let y ← f a}[q y]
      ≤ ∑' a, (Pr{let z ← mx}[z = a] * Pr{let b ← g a}[b] + Pr{let z ← mx}[z = a] * κ) :=
        tsum_le_tsum fun a ↦ (mul_le_mul' le_rfl (h a)).trans (mul_add _ _ _).le
    _ = ∑' a, Pr{let z ← mx}[z = a] * Pr{let b ← g a}[b] + (∑' a, Pr{let z ← mx}[z = a]) * κ := by
        rw [tsum_add, ENNReal.tsum_mul_right]
    _ ≤ ∑' a, Pr{let z ← mx}[z = a] * Pr{let b ← g a}[b] + κ :=
        add_le_add le_rfl (mul_le_of_le_one_left' (tsum_prEvent_le_one mx))

end Prob

/-! ## At `m1Error` -/

/-- **The room for the queries of `H`** in `m1Error`: the guesses' term pays for any number of
queries within `hashedRoom Q`. -/
def hashedRoom (Q : Nat) : Nat := Q + 2 ^ 82

-- The bound's constants are powers of two past `2^256`.
set_option exponentiation.threshold 1200 in
/-- The guesses' term, for a number of queries of `H` within `hashedRoom`, is within the part of
`m1Error` that `leafBadError` leaves. -/
theorem guesses_le (Q N : Nat) (hN : N ≤ hashedRoom Q) :
    3 * (N : Real) * (2 ^ 31 / 2 ^ 1088) ≤ ((Q : Real) + 2 ^ 82) / 2 ^ 1000 := by
  have h1 : (N : Real) ≤ (Q : Real) + 2 ^ 82 := by exact_mod_cast hN
  have hQ : (0 : Real) ≤ (Q : Real) + 2 ^ 82 := by positivity
  have e : (3 : Real) * 2 ^ 31 / 2 ^ 1088 ≤ 1 / 2 ^ 1000 := by norm_num
  calc 3 * (N : Real) * (2 ^ 31 / 2 ^ 1088) ≤ 3 * ((Q : Real) + 2 ^ 82) * (2 ^ 31 / 2 ^ 1088) := by
        gcongr
    _ = ((Q : Real) + 2 ^ 82) * (3 * 2 ^ 31 / 2 ^ 1088) := by ring
    _ ≤ ((Q : Real) + 2 ^ 82) * (1 / 2 ^ 1000) := mul_le_mul_of_nonneg_left e hQ
    _ = ((Q : Real) + 2 ^ 82) / 2 ^ 1000 := by ring

end LeanPcs.Zk

end
