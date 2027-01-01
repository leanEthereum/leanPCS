-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ball.Circuit
public import Mldsa.Ball.Scan

/-!
# The circuit's selection is the scan of the bytes

After the bytes `8 … 8 + n − 1` the selection's cells hold, for the bytes the scan accepted (`acc`, `a` of them,
`a ≤ 60`): the register `i = 196 + a` in bits, `count` the one-hot of `a`, `selected[t]` the `K` word of the `t`-th
accepted byte for `t < a` and `0` after (`SelInv`, `selAfter_inv`, `selPhase_inv`). So no step's byte is selected
twice nor left half-selected: each `selected[t]` is one byte or `0`. The pieces: the comparator on bits
(`gGt_bitF`: LSB-first `>`), the carry chain on the register (`carry_bitF`, `inc_bits`), and one byte
(`byteStep_inv`): `accept` is `196 + a < 256 ∧ byte ≤ 196 + a`; `count` never passes 60 because no byte is accepted
once `i = 256`, and `t < min(60, p − 7)` leaves out no live `t` since `a ≤ p − 8` at byte `p`.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Ball

open Spec.Field Mldsa.Bits

/-! ## Bits -/

/-- The top bit of `n + 1` bits. -/
theorem bitsFrom_succ_top (f : Nat → Bool) (k n : Nat) :
    bitsFrom f k (n + 1) = bitsFrom f k n + 2 ^ n * (if f (k + n) then 1 else 0) := by
  induction n generalizing k with
  | zero => simp only [bitsFrom, Nat.add_zero, pow_zero, one_mul, mul_zero, zero_add]
  | succ n ih =>
    rw [bitsFrom, ih (k + 1), bitsFrom, pow_succ, show k + 1 + n = k + (n + 1) by omega]
    split <;> split <;> omega

/-- The comparator reads its operands' first `n` cells only. -/
theorem gGt_congr {x x' y y' : Nat → K} (n : Nat) (hx : ∀ k < n, x k = x' k) (hy : ∀ k < n, y k = y' k) :
    gGt x y n = gGt x' y' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gGt]
    rw [ih (fun k hk ↦ hx k (by omega)) (fun k hk ↦ hy k (by omega)), hx n (by omega), hy n (by omega)]

/-- The comparator on bits is `>` of the numbers they spell. -/
theorem gGt_bitF (f g : Nat → Bool) (n : Nat) :
    gGt (fun k ↦ bitF (f k)) (fun k ↦ bitF (g k)) n =
      bitF (decide (bitsFrom g 0 n < bitsFrom f 0 n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gGt]
    rw [ih, xorG_bit, muxG_bit, bitsFrom_succ_top f, bitsFrom_succ_top g, Nat.zero_add]
    have hf := bitsFrom_lt f 0 n
    have hg := bitsFrom_lt g 0 n
    cases f n <;> cases g n <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        mul_zero, mul_one, add_zero] <;> congr 1 <;>
      first
        | exact decide_eq_decide.mpr (by omega)
        | exact (decide_eq_false (by omega)).symm
        | exact (decide_eq_true (by omega)).symm

/-- The carry chain on bits. -/
def carryB (f : Nat → Bool) (c : Bool) : Nat → Bool
  | 0 => c
  | k + 1 => f k && carryB f c k

/-- The carry chain on bits is `carryB`. -/
theorem carry_bitF (f : Nat → Bool) (c : Bool) (k : Nat) :
    carry (fun i ↦ bitF (f i)) (bitF c) k = bitF (carryB f c k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [carry, carryB, ih, andG_bit]

/-- The carry chain reads the register's first `k` cells only. -/
theorem carry_congr {i i' : Nat → K} (c : K) (k : Nat) (h : ∀ k' < k, i k' = i' k') : carry i c k = carry i' c k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [carry]; rw [ih (fun k' hk ↦ h k' (by omega)), h k (by omega)]

/-- A carry chain from `0` stays `0`. -/
theorem carry_zero (i : Nat → K) (k : Nat) : carry i 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [carry, ih, andG_eq, mul_zero]

/-- The register's increment, at the values it takes (`196 + a`, `a < 60`). -/
theorem inc_bits : ∀ a : Fin 60, ∀ k : Fin 9,
    ((196 + a.val).testBit k ^^ carryB (fun i ↦ (196 + a.val).testBit i) true k) = (196 + (a.val + 1)).testBit k := by
  decide +kernel

/-- The register's bit 8 is `196 + a ≥ 256`. -/
theorem bit8 : ∀ a : Fin 61, (196 + a.val).testBit 8 = decide (256 ≤ 196 + a.val) := by
  decide +kernel

/-- `bit8` at `a ≤ 60`. -/
theorem bit8' (a : Nat) (h : a ≤ 60) : (196 + a).testBit 8 = decide (256 ≤ 196 + a) := bit8 ⟨a, by omega⟩

/-! ## One byte -/

/-- The selection's cells after the scan accepted `acc`. -/
def SelInv (acc : List Nat) (st : Sel) : Prop :=
  acc.length ≤ 60 ∧ (∀ k < 9, st.i k = bitF ((196 + acc.length).testBit k)) ∧
  (∀ t, st.count t = bitF (decide (t = acc.length))) ∧
  (∀ t, st.selected t = if t < acc.length then K.ofBits (acc.getD t 0) else 0)

/-- The selection's initial cells satisfy the invariant for no accepted byte. -/
theorem selInit_inv : SelInv [] selInit := by
  refine ⟨by simp only [List.length_nil, Nat.zero_le], fun k _ ↦ rfl, fun t ↦ ?_, fun t ↦ rfl⟩
  show (if t = 0 then 1 else 0) = bitF (decide (t = 0))
  by_cases h : t = 0 <;> simp only [h, ↓reduceIte, decide_true, decide_false, bitF_true, bitF_false]

/-- `accept`'s condition on numbers. -/
theorem accept_bool (a v : Nat) (h : a ≤ 60) :
    (!(decide ((196 + a) % 256 < v) || decide (256 ≤ 196 + a))) = decide (196 + a < 256 ∧ v ≤ 196 + a) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- `accept` at byte `p`: the scan's condition. -/
theorem acceptCell_eq (s : Nat → Bool) (p : Nat) (acc : List Nat) (st : Sel) (h : SelInv acc st) :
    acceptCell s p st = bitF (decide (196 + acc.length < 256 ∧ byteVal s p ≤ 196 + acc.length)) := by
  obtain ⟨hlen, hi, -, -⟩ := h
  have hgt : gGt (byteCell s p) st.i 8 = bitF (decide ((196 + acc.length) % 256 < byteVal s p)) := by
    rw [gGt_congr (x' := byteCell s p) (y' := fun k ↦ bitF ((196 + acc.length).testBit k)) 8
      (fun _ _ ↦ rfl) (fun k hk ↦ hi k (by omega))]
    unfold byteCell
    rw [gGt_bitF, bitsFrom_testBit' (196 + acc.length) (by omega)]
    rfl
  have hi8 : st.i 8 = bitF (decide (256 ≤ 196 + acc.length)) := by
    rw [hi 8 (by omega), bit8 ⟨acc.length, by omega⟩]
  unfold acceptCell
  rw [hgt, hi8, orG_bit, notG_bit, accept_bool _ _ hlen]

/-- One byte keeps the invariant, the scan stepping by the byte. -/
theorem byteStep_inv (s : Nat → Bool) (p : Nat) (acc : List Nat) (st : Sel) (h : SelInv acc st)
    (hp : acc.length + 8 ≤ p) : SelInv (scanStep acc (byteVal s p)) (byteStep s p st) := by
  have hacc := acceptCell_eq s p acc st h
  obtain ⟨hlen, hi, hc, hs⟩ := h
  have hpack : gPackFrom (byteCell s p) 0 8 = K.ofBits (byteVal s p) := gPackFrom_bitF _ 0 8 le_rfl
  have hI : ∀ k, (byteStep s p st).i k =
      if k < 9 then xorG (st.i k) (carry st.i (acceptCell s p st) k) else st.i k := fun _ ↦ rfl
  have hC : ∀ t, (byteStep s p st).count t = if t ≤ 60 then
      muxG (acceptCell s p st) (st.count t) (if t = 0 then 0 else st.count (t - 1)) else st.count t := fun _ ↦ rfl
  have hS : ∀ t, (byteStep s p st).selected t = if t < min 60 (p - 7) then
      xorG (st.selected t) (andG (andG (acceptCell s p st) (st.count t)) (K.ofBits (byteVal s p)))
      else st.selected t := fun t ↦ by rw [← hpack]; rfl
  by_cases hA : 196 + acc.length < 256 ∧ byteVal s p ≤ 196 + acc.length
  · have hscan : scanStep acc (byteVal s p) = acc ++ [byteVal s p] := by unfold scanStep; rw [ite_eq_left hA]
    have h1 : acceptCell s p st = bitF true := by rw [hacc, decide_eq_true hA]
    rw [hscan]
    have hl : (acc ++ [byteVal s p]).length = acc.length + 1 := by
      simp only [List.length_append, List.length_singleton]
    have hA1 := hA.1
    refine ⟨(by rw [hl]; omega), fun k hk ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hI, ite_eq_left hk, hl, h1, hi k hk,
        carry_congr _ k (i' := fun i ↦ bitF ((196 + acc.length).testBit i)) (fun k' hk' ↦ hi k' (by omega)),
        carry_bitF, xorG_bit, inc_bits ⟨acc.length, by omega⟩ ⟨k, hk⟩]
    · rw [hC, hl, h1]
      by_cases ht : t ≤ 60
      · rw [ite_eq_left ht, muxG_bit, ite_eq_left rfl]
        by_cases h0 : t = 0
        · rw [ite_eq_left h0, h0, decide_eq_false (Nat.zero_ne_add_one _)]
          rfl
        · rw [ite_eq_right h0, hc (t - 1)]
          congr 1
          exact decide_eq_decide.mpr (by omega)
      · rw [ite_eq_right ht, hc t]
        congr 1
        exact decide_eq_decide.mpr (by omega)
    · rw [hS, hl, h1]
      by_cases ht : t < min 60 (p - 7)
      · rw [ite_eq_left ht, hs t, hc t, andG_bit, Bool.true_and, andG_bitF_left]
        by_cases hta : t < acc.length
        · rw [ite_eq_left hta, decide_eq_false (show ¬ t = acc.length by omega), ite_eq_right Bool.false_ne_true,
            xorG_zero_right,
            ite_eq_left (show t < acc.length + 1 by omega)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hta]
        · by_cases hte : t = acc.length
          · rw [ite_eq_right hta, decide_eq_true hte, ite_eq_left rfl, xorG_zero_left,
              ite_eq_left (show t < acc.length + 1 by omega), hte,
              List.getD_eq_getElem?_getD, List.getElem?_concat_length]
            rfl
          · rw [ite_eq_right hta, decide_eq_false hte, ite_eq_right Bool.false_ne_true, xorG_zero_left,
              ite_eq_right (show ¬ t < acc.length + 1 by omega)]
      · rw [ite_eq_right ht, hs t, ite_eq_right (show ¬ t < acc.length by omega),
          ite_eq_right (show ¬ t < acc.length + 1 by omega)]
  · have hscan : scanStep acc (byteVal s p) = acc := by unfold scanStep; rw [ite_eq_right hA]
    have h0 : acceptCell s p st = 0 := by rw [hacc, decide_eq_false hA]; rfl
    rw [hscan]
    refine ⟨hlen, fun k hk ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hI, ite_eq_left hk, h0, carry_zero, xorG_zero_right, hi k hk]
    · rw [hC, h0, ← hc t]
      by_cases ht : t ≤ 60
      · rw [ite_eq_left ht, ← bitF_false, muxG_bit, ite_eq_right Bool.false_ne_true]
      · rw [ite_eq_right ht]
    · rw [hS, h0, ← hs t]
      by_cases ht : t < min 60 (p - 7)
      · rw [ite_eq_left ht, andG_eq, andG_eq, zero_mul, zero_mul, xorG_zero_right]
      · rw [ite_eq_right ht]

/-! ## All bytes -/

/-- After the bytes `8 … 8 + n − 1`, the selection holds the scan of their values. -/
theorem selAfter_inv (s : Nat → Bool) (n : Nat) :
    SelInv (((List.range n).map (fun q ↦ byteVal s (8 + q))).foldl scanStep []) (selAfter s n) ∧
      (((List.range n).map (fun q ↦ byteVal s (8 + q))).foldl scanStep []).length ≤ n := by
  induction n with
  | zero => exact ⟨selInit_inv, by simp only [List.range_zero, List.map_nil, List.foldl_nil, List.length_nil,
      le_refl]⟩
  | succ n ih =>
    have hsel : selAfter s (n + 1) = byteStep s (8 + n) (selAfter s n) := by
      simp only [selAfter, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    rw [hsel]
    refine ⟨byteStep_inv s (8 + n) _ _ ih.1 (by omega), ?_⟩
    have := ih.2
    have := scanStep_length (((List.range n).map (fun q ↦ byteVal s (8 + q))).foldl scanStep []) (byteVal s (8 + n))
    omega

/-- After all the bytes, the selection holds the scan of the stream's bytes `8 … 135`. -/
theorem selPhase_inv (s : Nat → Bool) : SelInv ((streamBytes s).foldl scanStep []) (selPhase s) :=
  (selAfter_inv s 128).1

end Mldsa.Ball
