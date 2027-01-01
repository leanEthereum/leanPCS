module

public import Spec.Verifier.Layout
public import Common.FieldLaws
import LeanPcs.Field
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-! # The stock evaluations on padded and masked points

A circuit for a box of classes runs each point at the largest length of the box. A mask `0^a 1^k 0^b` keeps a
window of a point and zeros the rest (`mask_window`). Coordinates that are zero in both points of `eqEval` give the
factor `1` (`eqEval_zeros`). The stacked weight and the bus selectors take the index bits from the lowest size of the
box to the largest, masked to the window of the class. An aligned index inside the stack has no other bit, so the
product is the class's `eqAbove` (`eqAbove_bits`) and its stacked weight (`stackPoint_bits`). `indexMle` and
`paddingWeight` ignore zero coordinates past the class's length (`indexMle_zeros`, `paddingWeight_zeros`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Placement eqEval indexMle indexMleFrom paddingWeight prodE selectorPoint)

private theorem eqEval_prod (left right : List E) :
    eqEval left right = (List.zipWith (fun x z ↦ 1 + x + z) left right).prod := by
  rw [eqEval, List.prod_eq_foldl]

/-- `eqEval` of two points cut at the same place is the product of the two parts. -/
theorem eqEval_append (left right left' right' : List E) (length : left.length = right.length) :
    eqEval (left ++ left') (right ++ right') = eqEval left right * eqEval left' right' := by
  simp only [eqEval_prod, List.zipWith_append length, List.prod_append]

private theorem eqEval_replicate_zero (n : Nat) : eqEval (List.replicate n 0) (List.replicate n 0) = 1 := by
  rw [eqEval_prod, List.zipWith_replicate]
  simp

/-- Coordinates that are zero in both points give the factor `1 + 0 + 0 = 1`. The zeros can sit anywhere, at the
same place in both points. -/
theorem eqEval_zeros (left right left' right' : List E) (n : Nat) (length : left.length = right.length) :
    eqEval (left ++ List.replicate n 0 ++ left') (right ++ List.replicate n 0 ++ right') =
      eqEval (left ++ left') (right ++ right') := by
  rw [eqEval_append _ _ _ _ (by simp [length]), eqEval_append _ _ _ _ length, eqEval_replicate_zero, mul_one,
    eqEval_append _ _ _ _ length]

/-- `selectorPoint` over `a + b` bits is the first `a` bits, then the next `b`. -/
theorem selectorPoint_append (n a b : Nat) :
    selectorPoint n (a + b) = selectorPoint n a ++ selectorPoint (n >>> a) b := by
  simp only [selectorPoint, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Nat.shiftRight_add]

private theorem selectorPoint_zero (b : Nat) : selectorPoint 0 b = List.replicate b 0 := by
  simp only [selectorPoint, Nat.zero_shiftRight, Nat.zero_mod]
  rw [List.eq_replicate_iff]
  exact ⟨by simp, fun x hx => by obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx; rfl⟩

/-- The bits of an index `n` aligned to `2^size` and below `2^log`, read from `low ≤ size` to `top ≥ log`, are zeros
below `size`, the bits of `n >>> size` up to `log`, and zeros above. -/
theorem selectorPoint_aligned (n size log low top : Nat) (aligned : 2 ^ size ∣ n) (fits : n < 2 ^ log)
    (hlow : low ≤ size) (hsize : size ≤ log) (htop : log ≤ top) :
    selectorPoint (n >>> low) (top - low) =
      List.replicate (size - low) 0 ++ selectorPoint (n >>> size) (log - size) ++ List.replicate (top - log) 0 := by
  obtain ⟨q, rfl⟩ := aligned
  have spread : top - low = (size - low) + (log - size) + (top - log) := by omega
  rw [spread, selectorPoint_append, selectorPoint_append, ← Nat.shiftRight_add, ← Nat.shiftRight_add,
    show low + (size - low) = size by omega, show low + (size - low + (log - size)) = log by omega]
  have high : (2 ^ size * q) >>> log = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt fits
  have below : selectorPoint ((2 ^ size * q) >>> low) (size - low) = List.replicate (size - low) 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [selectorPoint], ?_⟩
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj := List.mem_range.mp hj
    rw [← Nat.shiftRight_add, Nat.shiftRight_eq_div_pow,
      show size = (low + j) + (size - (low + j)) by omega, Nat.pow_add, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      show size - (low + j) = (size - (low + j) - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc,
      Nat.mul_mod_right]
    rfl
  rw [below, high, selectorPoint_zero]

private theorem indexMleFrom_zeros (n : Nat) (power acc : E) :
    indexMleFrom power (List.replicate n 0) acc = acc := by
  induction n generalizing power acc with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, indexMleFrom, ih]

/-- Zero coordinates past the point leave `indexMle` unchanged, because each gives the factor `1 + 0 · (…) = 1`. -/
theorem indexMle_zeros (point : List E) (n : Nat) : indexMle (point ++ List.replicate n 0) = indexMle point := by
  suffices ∀ (power acc : E), indexMleFrom power (point ++ List.replicate n 0) acc =
      indexMleFrom (power ^ 2 ^ point.length) (List.replicate n 0) (indexMleFrom power point acc) by
    rw [indexMle, indexMle, this, indexMleFrom_zeros]
  induction point with
  | nil => intro power acc; simp [indexMleFrom]
  | cons r point ih =>
    intro power acc
    simp only [List.cons_append, indexMleFrom, List.length_cons]
    rw [ih, ← pow_mul, ← Nat.pow_succ']

private theorem paddingWeight_zero (point : List E) (rows : Nat) (fits : rows ≤ 2 ^ point.length) :
    paddingWeight (point ++ [0]) rows = paddingWeight point rows := by
  have top : (rows >>> (point.length + 1)) % 2 = 0 := by
    have := Nat.two_pow_pos point.length
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by rw [Nat.pow_succ]; omega)]
  simp only [paddingWeight, List.length_append, List.length_singleton, top, List.zipIdx_append, List.foldl_append,
    List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]
  rw [show eOfNat 0 = 0 from rfl]
  ring

/-- Zero coordinates past the point leave `paddingWeight` unchanged when the row count fits the point's cube, because
the bits of the count past the point are zero. -/
theorem paddingWeight_zeros (point : List E) (rows n : Nat) (fits : rows ≤ 2 ^ point.length) :
    paddingWeight (point ++ List.replicate n 0) rows = paddingWeight point rows := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc, paddingWeight_zero _ _ (by
      simp only [List.length_append, List.length_replicate]
      exact Nat.le_trans fits (Nat.pow_le_pow_right (by decide) (by omega))), ih]

end VerifierCircuit.Proof
