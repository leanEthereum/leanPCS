module

public import LeanPcs.Zk.Step.M1Hits
public import LeanPcs.Zk.Step.M1Leaf
public import LeanPcs.Zk.Step.M1Plain

/-!
# The bad event `M1` is rare

`prEvent_m1_le`: in the logged Merkle-lazy world on the honest table, `M1` has probability at most
`m1Bound (ε Q) (N Q)`, if the history of the strategy's run turns bad with probability at most
`ε Q` (`LeafBadLe ε`) and the world makes at most `N Q` queries of `H` (`HashedLe N`).
`m1_le_weak`: the same from the bound on the bad histories over `plainBase` (`LeafBadPlainLe`).
`m1_le_proved`: `M1Le`, at `m1Error`, from `LeafBadPlainLe` at `leafBadError` and `HashedLe N` for
any `N` within `hashedRoom`.

The logged world is the strategy's run over `quietBase`, the masks its secret
(`prEvent_m1_le_quiet`). There `M1` is a guess that hits a hidden leaf or a bad history
(`m1On_hits`), and each kind of guess hits with probability at most `leafProb` a guess: those made
before the masks are drawn (`leaf_le`), those of the steps
(`Common.Interactive.secret_unpredictable` with `leaf_reaches_le`) and those of the end
(`Common.Interactive.secret_unpredictable_end` with `leaf_follows_le`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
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

/-! ## A guess made before the masks are drawn -/

/-! ## The run and its end, together -/

/-! ## The bound after a choice of the distinguisher -/

/-! ## The bound -/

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
