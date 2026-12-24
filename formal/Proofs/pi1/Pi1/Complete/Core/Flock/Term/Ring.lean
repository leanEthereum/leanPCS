-- New here: the ring switch's target of the honest slices, and Flock's relation on `C1`.
module

public import Pi1.Complete.Core.Flock.Term.Fold
public import Pi1.Complete.Core.Flock.Term.ZFold
public import Pi1.Complete.Core.Flock.Main
public import Pi1.Flock.Core.Fields
public import Pi1.Ids.RingIn
public import Pi1.Ids.BTarget
public import Pi1.Complete.Core.Batch.Inner.Compose

/-!
# The slices' meaning: the ring switch's claim on `q_flock`

The lincheck's slices are `z`'s bit tables folded at Flock's point `p` (`slices_getD`: slice `i` is
`Σ_x eq(p, x) · bit_i(z_x)`), so the ring switch's target of the slices at any map is
`Σ_k d_k ẑ(φ^k(p))` (`target_honest`), `d` the map's tower coefficients and `ẑ` the multilinear extension of `z`'s
words in `K`. Flock's relation of `reduce` (`⟨[⟨.qflock, p, ringTwist, 1⟩], target⟩`) therefore holds on `C1`'s words
whose `q_flock` block is `z` (`ringInnerHolds_honest`, `RingInnerHolds` of `Pi1.Complete.Core.Batch.Inner.Compose`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.FlockProver Finset UniSound UniStatement
open Pi1.Sound.Code Pi1.Ids

/-! ## Bits -/

/-- **The loop's bit is the cell's bit.** -/
theorem bitE_eq_cellBit (w : UInt64) (i : ℕ) (hi : i < 64) :
    bitE w i = Lv42.Protocol.cellBit (K.ofLane w) i := by
  have key : (w >>> i.toUInt64 &&& 1 = 1) ↔ (K.ofLane w).toBitVec.getLsbD i = true := by
    rw [K.toBitVec]
    simp only
    rw [← UInt64.toBitVec_inj, UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, ← BitVec.toNat_inj]
    have h1 : (i.toUInt64.toBitVec % 64).toNat = i := by
      simp only [BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt64.toNat_ofNat']
      simp
    simp only [BitVec.toNat_and, UInt64.toNat_toBitVec, UInt64.toNat_one, Nat.and_one_is_mod, BitVec.getLsbD,
      Nat.testBit, Nat.one_and_eq_mod_two]
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, h1, UInt64.toNat_toBitVec]
    constructor
    · intro h; simp [h]
    · intro h
      rcases Nat.mod_two_eq_zero_or_one (w.toNat >>> i) with h0 | h0
      · simp [h0] at h
      · exact h0
  unfold bitE Lv42.Protocol.cellBit
  by_cases h : w >>> i.toUInt64 &&& 1 = 1
  · rw [ite_eq_left h, ite_eq_left (key.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (key.mpr h'))]

/-- **A word in `E`** is its bits weighted by the powers of `x`. -/
theorem ofK_ofLane_bits (w : UInt64) :
    ofK (K.ofLane w) = ∑ i ∈ range 64, ofK (g ^ i) * bitE w i := by
  rw [FlockSound.ofK_eq_sum_cellBit]
  rw [show (2 : ℕ) ^ Lv42.Parameters.Flock.kSkip = 64 from rfl, Fin.sum_univ_eq_sum_range
    (fun i ↦ ofK (g ^ i) * Lv42.Protocol.cellBit (K.ofLane w) i) 64]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [bitE_eq_cellBit w i (Finset.mem_range.mp hi)]

/-! ## The cube of `m + k` variables, split -/

/-- A sum over `2^(m + k)` is a double sum over low and high parts. -/
theorem sum_range_two_pow_add (m k : ℕ) (f : ℕ → E) :
    ∑ x ∈ range (2 ^ (m + k)), f x = ∑ o ∈ range (2 ^ k), ∑ w ∈ range (2 ^ m), f (w + 2 ^ m * o) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) = m + k + 1 by omega, pow_succ, mul_two, sum_range_add, ih,
      ih (fun x ↦ f (2 ^ (m + k) + x)), pow_succ, mul_two, sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show 2 ^ (m + k) + (w + 2 ^ m * o) = w + 2 ^ m * (2 ^ k + o) by rw [pow_add]; ring]

theorem testBit_low (w o m j : ℕ) (hw : w < 2 ^ m) (hj : j < m) : (w + 2 ^ m * o).testBit j = w.testBit j := by
  rw [add_comm, Nat.testBit_two_pow_mul_add o hw, ite_eq_left hj]

theorem testBit_high (w o m j : ℕ) (hw : w < 2 ^ m) : (w + 2 ^ m * o).testBit (m + j) = o.testBit j := by
  rw [add_comm, Nat.testBit_two_pow_mul_add o hw, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- `cubeEq` of appended points at `w + 2^m * o` is the product of the two. -/
theorem cubeEq_append (q c : List E) {m : ℕ} (hq : q.length = m) (k : ℕ) {w : ℕ} (hw : w < 2 ^ m) (o : ℕ) :
    cubeEq (q ++ c) (m + k) (w + 2 ^ m * o) = cubeEq q m w * cubeEq c k o := by
  unfold cubeEq
  rw [Finset.prod_range_add]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    rw [List.getD_append _ _ _ _ (by omega), testBit_low w o m j hw hj']
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [List.getD_append_right _ _ _ _ (by omega), hq, Nat.add_sub_cancel_left, testBit_high w o m j hw]

/-! ## The slices -/

/-- **The honest slices**: slice `i` of `z` folded at the instance point `c` and the lincheck's challenges `new` is
`Σ_x eq(new.reverse ++ c, x) · bit_i(z_x)`. -/
theorem slices_getD (z : Array UInt64) (new c : List E) (hnew : new.length = 11) (i : ℕ) (hi : i < 64) :
    (new.foldl foldTop (zFold z (eqTable c))).getD i 0 =
      ∑ x ∈ range (2 ^ (11 + c.length)), cubeEq (new.reverse ++ c) (11 + c.length) x * bitE z[x]! i := by
  rw [foldTops_getD new 6 (zFold z (eqTable c)) (by rw [zFold_size, hnew]; rfl) i hi, hnew,
    sum_range_two_pow_add 11 c.length, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' := Finset.mem_range.mp hw
  rw [zFold_getD z (eqTable c) (i + 2 ^ 6 * w) (by rw [show (17 : ℕ) = 6 + 11 from rfl, pow_add]; nlinarith),
    eqTable_size, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  have ho' := Finset.mem_range.mp ho
  have h1 : (i + 2 ^ 6 * w) / 64 = w := by omega
  have h2 : (i + 2 ^ 6 * w) % 64 = i := by omega
  rw [h1, h2, eqTable_getD c ho', cubeEq_append new.reverse c (by rw [List.length_reverse, hnew]) c.length hw' o,
    show 2 ^ 11 * o + w = w + 2 ^ 11 * o by ring]
  ring

/-! ## The target -/

theorem phiT_mul_bitE (f : ℕ → E) (n : ℕ) (a : E) (w : UInt64) (i : ℕ) :
    FlockSound.Uni.phiT f n (a * bitE w i) = FlockSound.Uni.phiT f n a * bitE w i := by
  unfold bitE
  split
  · rw [mul_one, mul_one]
  · rw [mul_zero, mul_zero, FlockSound.Uni.phiT_zero]

/-- **The ring switch's target of the honest slices** at a map of six: `Σ_k d_k ẑ(φ^k(p))`, `p` the slices' point
`new.reverse ++ c`, `d` the map's tower coefficients, `ẑ` the multilinear extension of `z`'s words in `K`. -/
theorem target_honest (z : Array UInt64) (new c rm : List E) (hnew : new.length = 11) (hrm : rm.length = 6) :
    targetE (new.foldl foldTop (zFold z (eqTable c))).toList rm =
      ∑ k ∈ range 64, (Flock.towerCoefficients rm).getD k 0 *
        ∑ x ∈ range (2 ^ (11 + c.length)),
          cubeEq (UniSound.twist (new.reverse ++ c) k) (11 + c.length) x * ofK (K.ofLane z[x]!) := by
  set S := new.foldl foldTop (zFold z (eqTable c)) with hSdef
  set n := 11 + c.length with hn
  set p := new.reverse ++ c with hp
  set f : ℕ → E := fun j ↦ rm.getD j 0 with hf
  have hS : S.size = 64 := by
    rw [hSdef, foldTops_size, zFold_size, hnew]; rfl
  rw [TowerNet.targetE_eq _ _ (by simp [hS]) hrm, FlockSound.Uni.towerTarget_eq]
  have hs : ∀ i ∈ range 64, ofK (g ^ i) * FlockSound.Uni.phiT f 6 (S.toList.getD i 0) =
      ∑ x ∈ range (2 ^ n), FlockSound.Uni.phiT f 6 (cubeEq p n x) * (ofK (g ^ i) * bitE z[x]! i) := by
    intro i hi
    rw [FlockSound.Uni.toList_getD, hSdef, slices_getD z new c hnew i (Finset.mem_range.mp hi),
      FlockSound.Uni.phiT_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [phiT_mul_bitE]
    ring
  rw [Finset.sum_congr rfl hs, Finset.sum_comm]
  have hx : ∀ x ∈ range (2 ^ n), ∑ i ∈ range 64, FlockSound.Uni.phiT f 6 (cubeEq p n x) * (ofK (g ^ i) * bitE z[x]! i) =
      ∑ k ∈ range 64, (Flock.towerCoefficients rm).getD k 0 *
        (cubeEq (UniSound.twist p k) n x * ofK (K.ofLane z[x]!)) := by
    intro x _
    rw [← Finset.mul_sum, ← ofK_ofLane_bits, FlockSound.Uni.phiT_expand, show (2 : ℕ) ^ 6 = 64 by norm_num,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [FlockSound.Uni.towerCoefficients_getD rm k (Finset.mem_range.mp hk), FlockSound.Uni.cubeEq_twist]
    ring
  rw [Finset.sum_congr rfl hx, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]

/-! ## Flock's relation on `C1` -/

/-- **The ring term against a stack whose `q_flock` is one aligned block**: `Σ_k d_k Σ_x eq(φ^k(p), x) q(x)`
(`Pi1.Ids.ringInner_of`'s computation, for any layout, merged point and stack). -/
theorem ringInner_block (L : StackLayout) (rm : List E) (V n off : ℕ) (MP p : List E) (c1 : ℕ → K)
    (hV : V ≤ 64) (hLs : LimbsSmall L) (hlimbs : L.limbs .qflock = [(0, n, off)]) (hal : off % 2 ^ n = 0)
    (hin : off + 2 ^ n ≤ 2 ^ L.vars) (hLV : L.vars ≤ V) (hp : p.length = n) (hMPt : MP.take n = p) :
    ∑ u ∈ range (2 ^ V), termW L rm V .qflock MP ringTwist u * stE c1 L.vars u =
      ∑ k ∈ range 64, (Flock.towerCoefficients rm).getD k 0 *
        ∑ x ∈ range (2 ^ n), cubeEq (twist p k) n x * ofK (c1 (off + x)) := by
  have hlv : lv L .qflock = n := by
    unfold lv
    rw [hlimbs]
    rfl
  have hnL : n ≤ L.vars := by
    have h2 : 2 ^ n ≤ 2 ^ L.vars := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
  have hterm : ∀ u, termW L rm V .qflock MP ringTwist u =
      (∑ k ∈ range 64, (Flock.towerCoefficients rm).getD k 0 *
        ∏ m ∈ range n, (1 + bitN u m + sqn (p.getD m 0) k)) * selT (bitsE u V) n off 64 := by
    intro u
    have hbl : (bitsE u V).length = V := bitsE_length' u V
    unfold termW
    rw [weightAtE_eq _ _ _ _ _ (by rw [hbl]; exact hV) hLs]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.getD_cons_zero]
    rw [contrib_row _ _ _ _ _ _ _ (fun j h ↦ by cases h)]
    simp only [rowVal, ↓reduceIte, partSum, hlimbs, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, limbVal_eq, limbSc, one_mul]
    rw [hlv, hMPt]
    have hopr : (opr (bitsE u V)).take n = ((bitsE u V).take n).map (1 + ·) := by
      simp only [opr, List.map_take]
    rw [hopr, TowerNet.ringWeightE_eq p ((bitsE u V).take n) rm (by simp [hp, hbl]; omega), hp]
    have hl0 : (Pi1.Sound.Code.limbBasisE[0]! : E) = 1 := rfl
    rw [hl0, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.mp hm
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hm', ← List.getD_eq_getElem?_getD,
      bitsE_getD_V u V m (by omega)]
  have hoff' : off % 2 ^ V / 2 ^ n * 2 ^ n = off := by
    have h1 : off < 2 ^ V := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hLV
      have := Nat.one_le_two_pow (n := n)
      omega
    rw [Nat.mod_eq_of_lt h1, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hal)]
  have hsum : ∑ u ∈ range (2 ^ V), termW L rm V .qflock MP ringTwist u * stE c1 L.vars u =
      ∑ x ∈ range (2 ^ n), (∑ k ∈ range 64, (Flock.towerCoefficients rm).getD k 0 *
        ∏ m ∈ range n, (1 + bitN x m + sqn (p.getD m 0) k)) * ofK (c1 (off + x)) := by
    rw [Finset.sum_congr rfl fun u _ ↦ by rw [hterm u]]
    rw [block_sum V n off (hnL.trans hLV) (by omega) (fun u ↦ ∑ k ∈ range 64,
      (Flock.towerCoefficients rm).getD k 0 * ∏ m ∈ range n, (1 + bitN u m + sqn (p.getD m 0) k)) (stE c1 L.vars)]
    simp only [hoff']
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.mp hx
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ ↦ congrArg ((Flock.towerCoefficients rm).getD k 0 * ·) ?_
      exact Finset.prod_congr rfl fun m hm ↦ by
        rw [bitN_block off x n m hal hx' (Finset.mem_range.mp hm)]
    · unfold stE
      rw [ite_eq_left (show off + x < 2 ^ L.vars by omega)]
  rw [hsum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold cubeEq
  have hpr : ∀ m ∈ range n, (1 + bitN x m + sqn (p.getD m 0) k) =
      (1 + (twist p k).getD m 0 + if x.testBit m then 1 else 0) := by
    intro m hm
    have hm' : m < p.length := by rw [hp]; exact Finset.mem_range.mp hm
    simp only [twist, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hm',
      Option.map_some, Option.getD_some, bitN]
    ring
  rw [Finset.prod_congr rfl hpr]
  ring

/-- **Flock's relation holds on `C1`** (`RingInnerHolds`): `C1`'s `q_flock` one aligned block of `n = 11 + κ`
variables holding `z`'s words, the relation's point Flock's (`new.reverse ++ c`, the merged point extending it), its
value the ring switch's target of the honest slices at a map of six. -/
theorem ringInnerHolds_honest (L : StackLayout) (rm : List E) (V off : ℕ) (MP : List E) (a : Array K)
    (z : Array UInt64) (new c : List E) (hnew : new.length = 11) (hrm : rm.length = 6)
    (hV : V ≤ 64) (hLs : LimbsSmall L) (hlimbs : L.limbs .qflock = [(0, 11 + c.length, off)])
    (hal : off % 2 ^ (11 + c.length) = 0) (hin : off + 2 ^ (11 + c.length) ≤ 2 ^ L.vars) (hLV : L.vars ≤ V)
    (hMPt : MP.take (11 + c.length) = new.reverse ++ c)
    (hq : ∀ x < 2 ^ (11 + c.length), a.getD (off + x) 0 = K.ofLane z[x]!) :
    RingInnerHolds L rm V a MP (targetE (new.foldl foldTop (zFold z (eqTable c))).toList rm) := by
  unfold RingInnerHolds
  rw [ringInner_block L rm V (11 + c.length) off MP (new.reverse ++ c) (stkOf a) hV hLs hlimbs hal hin hLV
    (by simp [hnew]) hMPt, target_honest z new c rm hnew hrm]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.sum_congr rfl fun x hx ↦ ?_)
  simp only [stkOf, hq x (Finset.mem_range.mp hx)]

/-- **Flock's relation holds on `C1` at a shape** (`layoutOf shape .c1`, `q_flock` at `qfOff`, `Pi1.Ids.qfBlock`), the
batch of at most 64 variables, `c` of `κ` coordinates. -/
theorem ringInnerHolds_dep (D : Dep) (hV : batchV D.shape ≤ 64) (rm MP : List E) (a : Array K) (z : Array UInt64)
    (new c : List E) (hnew : new.length = 11) (hrm : rm.length = 6) (hc : c.length = D.κ)
    (hMPt : MP.take (11 + D.κ) = new.reverse ++ c)
    (hq : ∀ x < 2 ^ (11 + D.κ), a.getD (qfOff D.shape + x) 0 = K.ofLane z[x]!) :
    RingInnerHolds (Pi1.Ids.layoutOf D.shape .c1) rm (batchV D.shape) a MP
      (targetE (new.foldl foldTop (zFold z (eqTable c))).toList rm) := by
  have hb := qfBlock D
  have e : _root_.KeccakVm.kWords + D.κ = 11 + c.length := by rw [hc]
  have hl := hb.limbs
  have ha := hb.aligned
  have hi := hb.inside
  rw [e] at hl ha hi
  rw [← hc] at hMPt hq
  exact ringInnerHolds_honest _ rm _ (qfOff D.shape) MP a z new c hnew hrm hV (limbsSmall_of D.shape hV .c1)
    hl ha hi (layoutVars D.shape .c1) hMPt hq

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.slices_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.slices_getD

/-- info: 'Pi1.Complete.FlockCore.target_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.target_honest

/-- info: 'Pi1.Complete.FlockCore.ringInnerHolds_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.ringInnerHolds_honest

/-- info: 'Pi1.Complete.FlockCore.ringInnerHolds_dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.FlockCore.ringInnerHolds_dep
