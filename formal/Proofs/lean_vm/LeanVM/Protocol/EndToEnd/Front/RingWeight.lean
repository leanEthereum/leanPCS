/-
  LeanVM.Protocol.EndToEnd.Front.RingWeight

  The Frobenius of `E` on sums, bits and equality weights, and the ring-switching program's weight
  as a sum of equality kernels: the layout-free part of leanVM's `RingFidelity.lean`, the rest of
  which is not vendored.
-/

module

public import LeanVM.Protocol.Keccak.Multilinear
public import LeanVM.Protocol.Keccak.Linear
public import LeanVM.Protocol.RingVerifier
public import LeanVM.Protocol.EndToEnd.Claims
import LeanVM.Protocol.Whir.Complete.Tables
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# The Frobenius and the ring-switching weight

`eqAt_frob`: the Frobenius of an equality weight raises its point; `ringWeight_eq_sum`: the
program's weight is `Σ_k c_k eq(r^(2^k), ·)`; `eqEval_boolPoint_eqAt`: `eq_eval` against a cube
point is the equality weight. Read by the executable weight table (`Prover/WeightTable.lean`).
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Ring LeanVM.Protocol.KeccakGkr

@[expose] public section

/-! ## The Frobenius of `E` -/

/-- The Frobenius `b ↦ b^(2^k)` is additive. -/
theorem ring_frob_add (a b : E) (k : ℕ) : (a + b) ^ 2 ^ k = a ^ 2 ^ k + b ^ 2 ^ k :=
  add_pow_char_pow a b 2 k

/-- The Frobenius commutes with finite sums. -/
theorem ring_frob_sum {ι : Type} (s : Finset ι) (f : ι → E) (k : ℕ) :
    (∑ i ∈ s, f i) ^ 2 ^ k = ∑ i ∈ s, f i ^ 2 ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ring_frob_add, ih]

/-- The Frobenius fixes a bit. -/
theorem bitE_frob (b : Bool) (k : ℕ) : bitE b ^ 2 ^ k = bitE b := by
  cases b <;> simp [bitE]

/-- The Frobenius of an equality weight raises the point. -/
theorem eqAt_frob (k : ℕ) : ∀ (pt : List E) (w : ℕ),
    eqAt pt w ^ 2 ^ k = eqAt (pt.map (· ^ 2 ^ k)) w
  | [], _ => by simp
  | r :: rs, w => by
    rw [List.map_cons, eqAt_cons, eqAt_cons, mul_pow, eqAt_frob k rs]
    split_ifs
    · rfl
    · rw [ring_frob_add, one_pow]

/-! ## The weight -/

/-- **The program's weight is `Σ_k c_k eq(r^(2^k), ·)`** (`Ring.ringWeight_fold`). -/
theorem ringWeight_eq_sum (r y cs : List E) :
    ringWeight r y cs =
      ∑ k ∈ Finset.range cs.length, cs.getD k 0 * eqEval (r.map (· ^ 2 ^ k)) y := by
  rw [ringWeight, Ring.ringWeight_fold, zero_add, idxSum_eq_sum_range]

/-- `eq_eval` against a cube point on as many coordinates is the equality weight `eqAt`. -/
theorem eqEval_boolPoint_eqAt : ∀ (p : List E) (y : ℕ), eqEval p (boolPoint p.length y) = eqAt p y
  | [], _ => by simp [eqEval, boolPoint]
  | r :: p, y => by
    rw [List.length_cons, Whir.Complete.boolPoint_succ, Whir.Complete.eqEval_cons,
      eqEval_boolPoint_eqAt p, eqAt_cons]
    congr 1
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · simp [hy]
    · simp only [hy, decide_true, ↓reduceIte]
      linear_combination CharTwo.add_self_eq_zero (1 : E)

end

end LeanVM.Protocol.EndToEnd.Front
