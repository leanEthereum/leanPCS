-- New here: the lincheck's first claim's two sides, as sums over the blocks.
module

public import Pi1.Complete.Core.Flock.Main
public import Pi1.Complete.Core.Flock.Term

/-!
# The two sides of the lincheck's first claim, as sums

* `lowAt_eq`: a table folded at the challenges, low variable first, is its multilinear extension there;
* `hatOf_getD`: the skip's extension of a packed table, entry by entry (`byteValue` of a byte at the Lagrange weights);
* `lowAt_hatOf`: `lowAt (hatOf zSkip (14 + κ) T) chi` is `blockSum T`: over the instances `o`, `eq(chiRest, o)` times
  the sum over a block's `2^17` positions of the row weights times the position's bit of `T`'s block `o`;
* `sum_cubeEq`: the eq weights sum to one.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Finset UniSound

/-! ## Eq weights -/

/-- **The eq weights sum to one.** -/
theorem sum_cubeEq (ps : List E) : ∑ x ∈ range (2 ^ ps.length), cubeEq ps ps.length x = 1 := by
  induction ps using List.reverseRecOn with
  | nil => simp [cubeEq]
  | append_singleton ps r ih =>
    rw [List.length_append, List.length_singleton, pow_succ, mul_two, Finset.sum_range_add,
      Finset.sum_congr rfl fun x hx ↦ cubeEq_snoc_low ps r (Finset.mem_range.mp hx),
      Finset.sum_congr rfl fun x hx ↦ cubeEq_snoc_high ps r (Finset.mem_range.mp hx),
      ← Finset.sum_mul, ← Finset.sum_mul, ih]
    linear_combination r * h2

/-- **A table folded at the challenges** (low variable first) is its multilinear extension at them. -/
theorem lowAt_eq : ∀ (chi : List E) (t : Array E), t.size = 2 ^ chi.length →
    lowAt t chi = ∑ x ∈ range (2 ^ chi.length), cubeEq chi chi.length x * t.getD x 0
  | [], t, _ => by
    simp [lowAt, cubeEq, Array.getElem!_eq_getD, Pi1.Flock.default_E]
  | r :: rest, t, ht => by
    have hs : (foldLow t r).size = 2 ^ rest.length := by
      rw [foldLow_size, ht, List.length_cons, pow_succ]; omega
    have h1 : lowAt t (r :: rest) = lowAt (foldLow t r) rest := rfl
    rw [h1, lowAt_eq rest _ hs, List.length_cons, pow_succ, mul_comm, FlockSound.Uni.tx_sum_range_two_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' := Finset.mem_range.mp hy
    have c0 := cubeEq_cons r rest rest.length y 0 (by norm_num)
    have c1 := cubeEq_cons r rest rest.length y 1 (by norm_num)
    simp only [add_zero, show ¬((0 : ℕ) = 1) from by norm_num, ↓reduceIte] at c0 c1
    rw [foldLow_getD t r (by rw [ht, List.length_cons, pow_succ]; omega), c0, c1]
    linear_combination (-(cubeEq rest rest.length y * t.getD (2 * y + 1) 0)) * h2

/-! ## Bits -/

/-- `bitE` is the word's bit. -/
theorem bitE_testBit (w : UInt64) {b : ℕ} (hb : b < 64) : bitE w b = if w.toNat.testBit b then 1 else 0 := by
  have key := shift_and_one_iff w b hb
  have e : w.toBitVec.getLsbD b = w.toNat.testBit b := rfl
  rw [e] at key
  unfold bitE
  exact if_congr key rfl rfl

/-- Bit `s` of byte `j` of a word is the word's bit `8j + s`. -/
theorem byteOf_testBit (w : UInt64) {j s : ℕ} (hj : j < 8) (hs : s < 8) :
    (FlockProver.byteOf w j).testBit s = w.toNat.testBit (8 * j + s) := by
  unfold FlockProver.byteOf
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight]
  have h1 : (8 * j).toUInt64.toNat % 64 = 8 * j := by
    interval_cases j <;> rfl
  have h2 : (0xFF : UInt64).toNat.testBit s = true := by
    interval_cases s <;> decide
  rw [h1, h2, Bool.and_true, add_comm]

theorem byteOf_lt (w : UInt64) (j : ℕ) : FlockProver.byteOf w j < 256 := by
  unfold FlockProver.byteOf
  rw [UInt64.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

/-- `byteValue`'s loop, as a sum. -/
theorem foldl_ite_add (f : ℕ → Bool) (g : ℕ → E) : ∀ (n : ℕ) (a : E),
    (List.range n).foldl (fun acc s ↦ if f s then acc + g s else acc) a =
      a + ∑ s ∈ range n, (if f s then g s else 0 : E)
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, foldl_ite_add f g n a, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs <;> ring

/-- **The skip's extension of a packed table**, entry `x`: `Σ_(s < 8) L_s(zSkip) · bit_(8 (x mod 8) + s)` of word
`x / 8`. -/
theorem hatOf_getD (zSkip : E) (n : ℕ) (t : Array UInt64) {x : ℕ} (hx : x < 2 ^ n) :
    (hatOf zSkip n t).getD x 0 =
      ∑ s ∈ range 8, (lagrange 8 zSkip).getD s 0 * bitE t[x / 8]! (8 * (x % 8) + s) := by
  unfold hatOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hx, dite_true, Option.getD_some]
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [byteOf_lt, dite_true, Option.getD_some]
  unfold byteValue
  rw [foldl_ite_add, zero_add]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := Finset.mem_range.mp hs
  rw [byteOf_testBit _ (Nat.mod_lt _ (by norm_num)) hs', bitE_testBit _ (by omega)]
  simp only [Array.getElem!_eq_getD, Pi1.Flock.default_E]
  split_ifs <;> simp

/-! ## The right side: `lowAt` of an extension -/

/-- **A packed table's sum over the blocks**: over the instances `o`, `eq(rest, o)` times the sum over a block's
positions `s` of the row weights `e_s` times bit `s mod 64` of word `2^11 o + s / 64` of `T`. -/
noncomputable def blockSum (T : Array UInt64) (eqO e : Array E) (κ : ℕ) : E :=
  ∑ o ∈ range (2 ^ κ), eqO.getD o 0 * ∑ s ∈ range (2 ^ 17), e.getD s 0 * bitE T[2048 * o + s / 64]! (s % 64)

/-- The positions of a table of `2^(14 + κ)` entries: instance `o`, word `w` of a block, byte `j`. -/
theorem sum_x (κ : ℕ) (f : ℕ → E) :
    ∑ x ∈ range (2 ^ (14 + κ)), f x =
      ∑ o ∈ range (2 ^ κ), ∑ w ∈ range (2 ^ 11), ∑ j ∈ range 8, f (j + 8 * w + 16384 * o) := by
  rw [sum_range_two_pow_add 14 κ]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [show (14 : ℕ) = 3 + 11 from rfl, sum_range_two_pow_add 3 11]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1

/-- The positions of a block: word `w`, byte `j`, bit `s`. -/
theorem sum_s (g : ℕ → E) :
    ∑ x ∈ range (2 ^ 17), g x = ∑ w ∈ range (2 ^ 11), ∑ j ∈ range 8, ∑ s ∈ range 8, g (s + 8 * j + 64 * w) := by
  rw [show (17 : ℕ) = 6 + 11 from rfl, sum_range_two_pow_add 6 11]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [show (6 : ℕ) = 3 + 3 from rfl, sum_range_two_pow_add 3 3]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1

/-- The row weights' entry: `eq(mid, w) · eq(low, j) · L_s(zSkip)` at position `64 w + 8 j + s`. -/
theorem rowWeights_split (zSkip : E) (chi : List E) (hchi : 14 ≤ chi.length) {s j w : ℕ} (hs : s < 8) (hj : j < 8)
    (hw : w < 2 ^ 11) :
    (rowWeights zSkip chi).getD (s + 8 * j + 64 * w) 0 =
      cubeEq ((chi.drop 3).take 11) 11 w * (cubeEq (chi.take 3) 3 j * (lagrange 8 zSkip).getD s 0) := by
  have hl3 : (chi.take 3).length = 3 := by rw [List.length_take]; omega
  have hl11 : ((chi.drop 3).take 11).length = 11 := by rw [List.length_take, List.length_drop]; omega
  unfold rowWeights
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  have hlt : s + 8 * j + 64 * w < 2 ^ Keccak.logSize := by rw [show Keccak.logSize = 17 from rfl]; omega
  simp only [hlt, dite_true, Option.getD_some]
  have e1 : (s + 8 * j + 64 * w) / 64 = w := by omega
  have e2 : (s + 8 * j + 64 * w) / 8 % 8 = j := by omega
  have e3 : (s + 8 * j + 64 * w) % 8 = s := by omega
  rw [e1, e2, e3, Array.getElem!_eq_getD, Array.getElem!_eq_getD, Array.getElem!_eq_getD, Pi1.Flock.default_E,
    show packing - 3 = 3 from rfl, show Keccak.logSize - packing = 11 from rfl,
    eqTable_getD _ (by rw [hl11]; exact hw), eqTable_getD _ (by rw [hl3]; omega), hl11, hl3]

/-- **The right side**: `lowAt` of a packed table's extension is its `blockSum`. -/
theorem lowAt_hatOf (κ : ℕ) (zSkip : E) (chi : List E) (hchi : chi.length = 14 + κ) (T : Array UInt64) :
    lowAt (hatOf zSkip (14 + κ) T) chi =
      blockSum T (eqTable (chiRest chi)) (rowWeights zSkip chi) κ := by
  have hrest : (chiRest chi).length = κ := by
    unfold chiRest
    rw [List.length_drop, List.length_drop, hchi, show packing - 3 = 3 from rfl,
      show Keccak.logSize - packing = 11 from rfl]
    omega
  have hsplit : chi = (chi.take 3 ++ (chi.drop 3).take 11) ++ chiRest chi := by
    unfold chiRest
    rw [show packing - 3 = 3 from rfl, show Keccak.logSize - packing = 11 from rfl, List.append_assoc,
      List.take_append_drop, List.take_append_drop]
  have hl3 : (chi.take 3).length = 3 := by rw [List.length_take]; omega
  have hl11 : ((chi.drop 3).take 11).length = 11 := by rw [List.length_take, List.length_drop]; omega
  have hl14 : (chi.take 3 ++ (chi.drop 3).take 11).length = 14 := by rw [List.length_append, hl3, hl11]
  have hc : ∀ j w o, j < 8 → w < 2 ^ 11 → cubeEq chi (14 + κ) (j + 8 * w + 16384 * o) =
      cubeEq (chi.take 3) 3 j * cubeEq ((chi.drop 3).take 11) 11 w * cubeEq (chiRest chi) κ o := by
    intro j w o hj hw
    have e1 := cubeEq_append (chi.take 3 ++ (chi.drop 3).take 11) (chiRest chi) hl14 κ
      (w := j + 8 * w) (by omega) o
    have e2 := cubeEq_append (chi.take 3) ((chi.drop 3).take 11) hl3 11 (w := j) (by norm_num; omega) w
    rw [← hsplit, show (2 : ℕ) ^ 14 = 16384 from rfl] at e1
    rw [show (2 : ℕ) ^ 3 = 8 from rfl, show (3 : ℕ) + 11 = 14 from rfl] at e2
    rw [e1, e2]
  rw [lowAt_eq chi _ (by rw [hatOf_size, hchi]), hchi, sum_x]
  unfold blockSum
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  have ho' := Finset.mem_range.mp ho
  rw [eqTable_getD _ (by rw [hrest]; exact ho'), hrest, sum_s]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hw' := Finset.mem_range.mp hw
  have hj' := Finset.mem_range.mp hj
  have hx : j + 8 * w + 16384 * o < 2 ^ (14 + κ) := by
    rw [pow_add]; have : o + 1 ≤ 2 ^ κ := ho'; nlinarith
  rw [hc j w o hj' hw', hatOf_getD zSkip (14 + κ) T hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := Finset.mem_range.mp hs
  rw [rowWeights_split zSkip chi (by omega) hs' hj' hw',
    show (j + 8 * w + 16384 * o) / 8 = 2048 * o + (s + 8 * j + 64 * w) / 64 by omega,
    show (j + 8 * w + 16384 * o) % 8 = j by omega,
    show (s + 8 * j + 64 * w) % 64 = 8 * j + s by omega]
  ring

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.lowAt_hatOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.lowAt_hatOf

/-- info: 'Pi1.Complete.FlockCore.sum_cubeEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.sum_cubeEq
