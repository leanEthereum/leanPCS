-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Stack.Basis

/-!
# The setup's bytecode tuples, read back

The setup's tuple block interleaves the sixteen slots (word `s + 16 k`: coefficient `k` of slot `s`), so its
multilinear extension at slot `s`'s four boolean coordinates (`slotPoint s`, low first) and the digits of `ω_i` is
slot `s`'s column at `ω_i` (`mleK_bits`: each boolean coordinate keeps one half of the words), which is slot `s` of
instruction `i` (`setupTuple_value`, by `basisValue_bCoefficients`).
-/

@[expose] public section

namespace Pi1.Stack

open LeanVM.Parameters

/-- A boolean coordinate as an element of `K`. -/
def bitK (b : Bool) : K := if b then 1 else 0

/-- The half of a table a boolean coordinate keeps: entries `2 j + b`. -/
def half (c : Array K) (b : Bool) : Array K := Array.ofFn (n := c.size / 2) fun j ↦ c.getD (2 * j.val + b.toNat) 0

/-- The entries a list of boolean coordinates keeps, low first. -/
def select (c : Array K) : List Bool → Array K
  | [] => c
  | b :: bs => select (half c b) bs

theorem foldK_bitK (c : Array K) (b : Bool) : foldK c (bitK b) = half c b := by
  unfold foldK half bitK
  congr 1
  funext j
  cases b
  · simp
  · simp only [↓reduceIte, one_mul, Bool.toNat_true]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **Boolean coordinates select entries**: the multilinear extension at boolean coordinates, then `ps`, is the
selected entries' at `ps`. -/
theorem mleK_bits (c : Array K) : ∀ (bs : List Bool) (ps : List K),
    mleK c (bs.map bitK ++ ps) = mleK (select c bs) ps
  | [], _ => rfl
  | b :: bs, ps => by
    rw [List.map_cons, List.cons_append, mleK_cons, foldK_bitK, mleK_bits (half c b) bs ps]
    rfl

/-- The index boolean coordinates name, low first. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsVal bs

theorem bitsVal_lt : ∀ bs : List Bool, bitsVal bs < 2 ^ bs.length
  | [] => by simp [bitsVal]
  | b :: bs => by
    have := bitsVal_lt bs
    have := Bool.toNat_le b
    simp only [bitsVal, List.length_cons, pow_succ]
    omega

theorem size_half (c : Array K) (b : Bool) : (half c b).size = c.size / 2 := Array.size_ofFn

theorem half_getD (c : Array K) (b : Bool) {j : ℕ} (hj : j < c.size / 2) :
    (half c b).getD j 0 = c.getD (2 * j + b.toNat) 0 := by
  simp [half, Array.getD_eq_getD_getElem?, hj]

theorem size_select : ∀ (bs : List Bool) (c : Array K), (select c bs).size = c.size / 2 ^ bs.length
  | [], c => by simp [select]
  | b :: bs, c => by
    rw [select, size_select bs (half c b), size_half, List.length_cons, pow_succ, Nat.div_div_eq_div_mul,
      mul_comm]

/-- **The entries boolean coordinates select**: entry `k` is the table's `2^|bs| k + bitsVal bs`. -/
theorem select_getD : ∀ (bs : List Bool) (c : Array K) {k : ℕ}, k < (select c bs).size →
    (select c bs).getD k 0 = c.getD (2 ^ bs.length * k + bitsVal bs) 0
  | [], c, k, _ => by simp [select, bitsVal]
  | b :: bs, c, k, hk => by
    rw [select] at hk ⊢
    rw [select_getD bs (half c b) hk]
    have hv := bitsVal_lt bs
    have hk' : k < (half c b).size / 2 ^ bs.length := by rwa [size_select] at hk
    have hj : 2 ^ bs.length * k + bitsVal bs < c.size / 2 := by
      rw [size_half] at hk'
      have h1 : (k + 1) * 2 ^ bs.length ≤ c.size / 2 :=
        (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.succ_le_of_lt hk')
      calc 2 ^ bs.length * k + bitsVal bs < 2 ^ bs.length * k + 2 ^ bs.length := Nat.add_lt_add_left hv _
        _ = (k + 1) * 2 ^ bs.length := by ring
        _ ≤ c.size / 2 := h1
    rw [half_getD c b hj]
    congr 1
    simp only [bitsVal, List.length_cons, pow_succ]
    ring

/-- Slot `s`'s four boolean coordinates, low first. -/
def slotBits (s : ℕ) : List Bool := (List.range 4).map s.testBit

theorem bitsVal_slotBits {s : ℕ} (hs : s < 16) : bitsVal (slotBits s) = s := by
  interval_cases s <;> rfl

theorem select_slot (c : Array K) {n : ℕ} (hc : c.size = 2 ^ (n + 4)) {s : ℕ} (hs : s < 16) :
    select c (slotBits s) = Array.ofFn (n := 2 ^ n) fun k ↦ c.getD (16 * k.val + s) 0 := by
  have hlen : (slotBits s).length = 4 := by simp [slotBits]
  have hsz : (select c (slotBits s)).size = 2 ^ n := by
    rw [size_select, hlen, hc, pow_add, Nat.mul_div_cancel _ (by norm_num)]
  refine Array.ext (by rw [hsz, Array.size_ofFn]) fun k h1 _ ↦ ?_
  have h := select_getD (slotBits s) c h1
  rw [hlen, bitsVal_slotBits hs, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1,
    Option.getD_some] at h
  rw [h, Array.getElem_ofFn]
  norm_num


/-- **The setup's tuple block at slot `s` and `ω_i` is slot `s` of instruction `i`.** -/
theorem setupTuple_value (program : Spec.KeccakVm.Program) {shape : Spec.Pi1.Shape}
    (hs : shape ∈ Security.Pi1.shapes) {s i : ℕ} (hs16 : s < 16) (hi : i < 2 ^ shape.logBytecode) :
    mleK (c1Block (setupLayout shape) (stackOf (Spec.Pi1.setupWords program shape)) .bytecodeTuple)
        ((slotBits s).map bitK ++ (List.range shape.logBytecode).map fun l ↦ Spec.Pi1.point (i >>> l)) =
      Spec.Pi1.tupleSlot program s i := by
  have hr : shape.logBytecode ≤ 31 := by
    simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide
  set slot := Array.ofFn (n := 2 ^ shape.logBytecode) fun i ↦ Spec.Pi1.tupleSlot program s i.val with hslot
  have hsz : slot.size = 2 ^ shape.logBytecode := Array.size_ofFn
  rw [setupBlock_tuple program hs, mleK_bits, select_slot (n := shape.logBytecode) _ (by simp) hs16]
  have e : (Array.ofFn (n := 2 ^ shape.logBytecode) fun k ↦
      (Array.ofFn (n := 2 ^ (shape.logBytecode + 4)) fun j ↦ (Spec.Pi1.bCoefficients shape.logBytecode
        (Array.ofFn (n := 2 ^ shape.logBytecode) fun i ↦ Spec.Pi1.tupleSlot program (j.val % 16) i.val)).getD
          (j.val / 16) 0).getD (16 * k.val + s) 0) = Spec.Pi1.bCoefficients shape.logBytecode slot := by
    refine Array.ext (by simp [bCoefficients_size, hsz]) fun k h1 h2 ↦ ?_
    have hk : k < 2 ^ shape.logBytecode := by simpa using h1
    have hlt : 16 * k + s < 2 ^ (shape.logBytecode + 4) := by rw [pow_add]; omega
    have hmod : (16 * k + s) % 16 = s := by omega
    have hdiv : (16 * k + s) / 16 = k := by omega
    simp only [Array.getElem_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hlt, ↓reduceDIte,
      Option.getD_some, hmod, hdiv, hslot]
    rw [Array.getElem?_eq_getElem h2, Option.getD_some]
  rw [e]
  exact (basisValue_bCoefficients hr slot hsz hi).trans (by simp [hslot, Array.getD_eq_getD_getElem?, hi])

end Pi1.Stack

end

/-- info: 'Pi1.Stack.setupTuple_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Stack.setupTuple_value
