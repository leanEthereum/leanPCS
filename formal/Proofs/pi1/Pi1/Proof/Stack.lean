module

public import Pi1.Proof.Eq
public import Pi1.Proof.Parts.Setup

/-!
# Reads of a stack

A table that is a product of a low part and a high part of the row has the product of their weights
(`rowValue_mul`). A read of a column at a block of a stack is a sum over the column's words (`sum_read`), and its
weight is the column's weight times the block's place (`rowValue_read`). A stack extended by zero has the weight of
the stack times `Π_(l ≥ n) (1 + r_l)` (`rowValue_extend`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1.Keccak Pi1.Statement Finset
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The weight of `g(row mod 2^v) h(⌊row / 2^v⌋)` is the weight of `g` at the low `v` coordinates times the weight
of `h` at the others. -/
theorem rowValue_mul (v : ℕ) (g h : ℕ → E) (r : List E) (hv : v ≤ r.length) :
    rowValue (fun row ↦ g (row % 2 ^ v) * h (row / 2 ^ v)) r = rowValue g (r.take v) * rowValue h (r.drop v) := by
  have ha : (r.take v).length = v := List.length_take_of_le hv
  simp only [rowValue]
  rw [sum_mul_sum, sum_comm]
  conv_lhs => rw [← List.take_append_drop v r, List.length_append, pow_add, sum_range_mul]
  rw [ha]
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.mp hi
  have heq := eqAt_append (r.take v) (r.drop v) (i := i) (by rw [ha]; exact hi) q
  rw [ha] at heq
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hi, zero_add]
  ring

/-- The weight of the table that is `1` at `o` only is `eq(r, o)`. -/
theorem rowValue_single (r : List E) {o : ℕ} (ho : o < 2 ^ r.length) :
    rowValue (fun row ↦ if row = o then 1 else 0) r = eqAt r o := by
  simp [rowValue, mem_range.mpr ho]

/-- The weight of the constant table `1` is `1`. -/
theorem rowValue_one (r : List E) : rowValue (fun _ ↦ 1) r = 1 := by
  simp only [rowValue, mul_one]
  exact sum_eqAt r

/-- A read of a column of `2^v` words at block `o` of a stack of `2^n` words, as a sum over all `2^R` rows. -/
theorem sum_read (R n v o : ℕ) (hn : n ≤ R) (hv : v ≤ n) (ho : o < 2 ^ (n - v)) (P S : ℕ → E) :
    ∑ row ∈ range (2 ^ R), (if row / 2 ^ v % 2 ^ (n - v) = o then P (row % 2 ^ v) else 0) *
        (if row < 2 ^ n then S row else 0) =
      ∑ i ∈ range (2 ^ v), P i * S (o * 2 ^ v + i) := by
  have hsub : range (2 ^ n) ⊆ range (2 ^ R) := range_subset_range.mpr (Nat.pow_le_pow_right two_pos hn)
  rw [← sum_subset hsub fun row _ h ↦ by simp only [mem_range, not_lt] at h; simp [Nat.not_lt.mpr h],
    show 2 ^ n = 2 ^ v * 2 ^ (n - v) by rw [← pow_add, Nat.add_sub_of_le hv], sum_range_mul,
    sum_eq_single_of_mem o (mem_range.mpr ho) fun q hq hne ↦ sum_eq_zero fun i hi ↦ ?_]
  · refine sum_congr rfl fun i hi ↦ ?_
    have hi := mem_range.mp hi
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hi, zero_add, Nat.mod_eq_of_lt ho,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    have : i + 2 ^ v * o < 2 ^ v * 2 ^ (n - v) := by nlinarith
    simp only [↓reduceIte, this]
    rw [Nat.add_comm i, Nat.mul_comm (2 ^ v)]
  · have hi := mem_range.mp hi
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hi, zero_add, Nat.mod_eq_of_lt (mem_range.mp hq)]
    simp [hne]

/-- The read's weight at `r`: the column's weight at the low `v` coordinates times the block's place. -/
theorem rowValue_read (n v o : ℕ) (hv : v ≤ n) (ho : o < 2 ^ (n - v)) (P : ℕ → E) (r : List E)
    (hr : n ≤ r.length) :
    rowValue (fun row ↦ if row / 2 ^ v % 2 ^ (n - v) = o then P (row % 2 ^ v) else 0) r =
      rowValue P (r.take v) * ∏ l ∈ Ico v n, (if o.testBit (l - v) then r.getD l 0 else 1 + r.getD l 0) := by
  have hlen : ((r.drop v).take (n - v)).length = n - v := by simp only [List.length_take, List.length_drop]; omega
  have hW : (fun row ↦ if row / 2 ^ v % 2 ^ (n - v) = o then P (row % 2 ^ v) else 0) =
      fun row ↦ P (row % 2 ^ v) * ((if row / 2 ^ v % 2 ^ (n - v) = o then 1 else 0) * 1) := by
    funext row; split_ifs <;> simp
  rw [hW, rowValue_mul v P (fun q ↦ (if q % 2 ^ (n - v) = o then 1 else 0) * 1) r (by omega),
    rowValue_mul (n - v) (fun j ↦ if j = o then 1 else 0) (fun _ ↦ 1) _ (by simp only [List.length_drop]; omega),
    rowValue_one, mul_one, rowValue_single _ (by rw [hlen]; exact ho), eqAt_eq_prod, prod_Ico_eq_prod_range, hlen]
  refine congrArg (_ * ·) (prod_congr rfl fun k hk ↦ ?_)
  have hk := mem_range.mp hk
  simp [List.getD_eq_getElem?_getD, hk, List.getElem?_drop]

/-- A stack extended by zero: its value at the low `n` coordinates times `Π_(l ≥ n) (1 + r_l)`. -/
theorem rowValue_extend (n : ℕ) (S : ℕ → E) (r : List E) (hr : n ≤ r.length) :
    rowValue (fun row ↦ if row < 2 ^ n then S row else 0) r =
      rowValue S (r.take n) * ∏ l ∈ Ico n r.length, (1 + r.getD l 0) := by
  have hW : (fun row ↦ if row < 2 ^ n then S row else 0) =
      fun row ↦ S (row % 2 ^ n) * (if row / 2 ^ n = 0 then 1 else 0) := by
    funext row
    by_cases h : row < 2 ^ n
    · simp [h, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
    · simp [h, Nat.div_eq_zero_iff]
  rw [hW, rowValue_mul n S (fun q ↦ if q = 0 then 1 else 0) r hr, rowValue_single _ (by positivity), eqAt_eq_prod,
    prod_Ico_eq_prod_range, List.length_drop]
  refine congrArg (_ * ·) (prod_congr rfl fun k _ ↦ ?_)
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

end Pi1.Proof

end
