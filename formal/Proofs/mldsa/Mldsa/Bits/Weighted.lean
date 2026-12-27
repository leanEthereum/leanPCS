-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Bits.Compare
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# The exponents `int_from_bits` makes from bits

`int_from_bits(bits, weights, offset)` (`crates/mldsa/circuit/src/gadgets.rs`) holds the integer
`Σ w_i b_i + offset` (`weightedSum`). This module reads the sums the sections of `Mldsa.Bits` use as `val` and
`count`:

- powers of two times `c` (`pow2Weights c n`): `c · val bs` (`weightedSum_pow2`);
- all ones: the number of set bits (`weightedSum_ones`);
- concatenated: the sum of the parts (`weightedSum_append`).

So `w'`'s coefficient (`r1`'s weights `2γ2 · 2^k`, `e`'s `2^k`, offset `q − γ2`) is
`val r1 · 2γ2 + val e + q − γ2` (`w_exponent`), `≡ val r1 · 2γ2 + val e − γ2 (mod q)` (`w_exponent_modEq`), the
congruence `Mldsa.Bits.circuit_useHint` takes; `z`'s (weights `2^k`, offset `q − (γ1 − β − 1)`) is
`val v + q − (γ1 − β − 1)`; the hints' weight (ones, offset 0) is their count.
-/

@[expose] public section

namespace Mldsa.Bits

/-- `Σ w_i b_i` over the pairs of `weights` and `bits` (`zip`'s length). -/
def weightedSum : List ℤ → List Bool → ℤ
  | w :: ws, b :: bs => w * b.toNat + weightedSum ws bs
  | _, _ => 0

/-- The weights `c · 2^k`, `k < n`. -/
def pow2Weights (c : ℤ) (n : ℕ) : List ℤ := (List.range n).map fun k ↦ c * 2 ^ k

/-- The weights `c · 2^k`, `k ≤ n`: `c`, then `2c · 2^k`, `k < n`. -/
theorem pow2Weights_succ (c : ℤ) (n : ℕ) : pow2Weights c (n + 1) = c :: pow2Weights (2 * c) n := by
  simp only [pow2Weights, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, mul_one]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  simp only [Function.comp_apply, pow_succ]
  ring

/-- Weights `c · 2^k` on bits: `c · val bs`. -/
theorem weightedSum_pow2 : ∀ (c : ℤ) (bs : List Bool), weightedSum (pow2Weights c bs.length) bs = c * val bs
  | c, [] => by simp [weightedSum]
  | c, b :: bs => by
    rw [List.length_cons, pow2Weights_succ, weightedSum, weightedSum_pow2 (2 * c) bs, val_cons]
    push_cast
    ring

/-- Weights all one: the number of set bits. -/
theorem weightedSum_ones : ∀ bs : List Bool, weightedSum (List.replicate bs.length 1) bs = bs.count true
  | [] => rfl
  | b :: bs => by
    rw [List.length_cons, List.replicate_succ, weightedSum, weightedSum_ones bs, List.count_cons]
    cases b <;> simp [add_comm]

/-- Concatenated weights on concatenated bits: the sum of the parts. -/
theorem weightedSum_append : ∀ (ws ws' : List ℤ) (bs bs' : List Bool), ws.length = bs.length →
    weightedSum (ws ++ ws') (bs ++ bs') = weightedSum ws bs + weightedSum ws' bs'
  | [], _, [], _, _ => by simp [weightedSum]
  | w :: ws, ws', b :: bs, bs', h => by
    simp only [List.cons_append, weightedSum]
    rw [weightedSum_append ws ws' bs bs' (by simpa using h), add_assoc]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

/-- `w'`'s coefficient in the circuit: `int_from_bits(r1 ‖ e, 2γ2 · 2^k ‖ 2^k, q − γ2)` is
`val r1 · 2γ2 + val e + q − γ2`. -/
theorem w_exponent (r1 e : List Bool) (hr1 : r1.length = 4) :
    weightedSum (pow2Weights (2 * 261888) 4 ++ pow2Weights 1 e.length) (r1 ++ e) + (8380417 - 261888) =
      (val r1 : ℤ) * (2 * 261888) + val e + 8380417 - 261888 := by
  rw [weightedSum_append _ _ _ _ (by simp [pow2Weights, hr1]), ← hr1, weightedSum_pow2, weightedSum_pow2]
  ring

/-- `w'`'s coefficient is `≡ val r1 · 2γ2 + val e − γ2 (mod q)`. -/
theorem w_exponent_modEq (r1 e : List Bool) :
    (val r1 : ℤ) * (2 * 261888) + val e + 8380417 - 261888 ≡
      (val r1 : ℤ) * (2 * 261888) + val e - 261888 [ZMOD 8380417] := by
  unfold Int.ModEq
  omega

end Mldsa.Bits

end
