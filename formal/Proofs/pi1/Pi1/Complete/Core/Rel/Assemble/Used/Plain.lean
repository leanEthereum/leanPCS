-- New here: the memory's and the bytecode's block relations at `t` (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Used.Reads

/-!
# The memory's and the bytecode's blocks at `t`

A memory or bytecode block's relation is `P_fin(t) R(t) + w_r(t) Q(t) = P_init(t)`: the verifier's pull is the
prover's value, the fingerprint of the columns at `t` (`address_eval`, `memAt_eval`, `slot_eval`, `finalAt_eval`),
its push the same with count `1`, and the identity is the exact numerator's at `t` (`leafNum_exact`,
`leafAlg_plain`): **`memory_rel`**, **`bytecode_rel`**.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.AtT
  Pi1.Complete.Core.Values Pi1.Complete.Core.HeapProof Pi1.Complete.Core.Quot
open Base.Novel (nov)

/-! ## The verifier's pulls and pushes -/

/-- `mainRelsE` unfolded into its relations. -/
theorem mainRelsE_plain (shape : Shape) (pw alphas weights : List E) (beta gamma t : E) (w vals : List E) :
    let v := vals.drop (tables.map tableReadsE).sum
    (mainRelsE shape pw alphas weights beta gamma t w vals).memoryPull = v.getD 2 0 ∧
      (mainRelsE shape pw alphas weights beta gamma t w vals).memoryPush =
        v.getD 2 0 + weights[2]! * (1 + v.getD 0 0) ∧
      (mainRelsE shape pw alphas weights beta gamma t w vals).bytecodePull = v.getD 4 0 ∧
      (mainRelsE shape pw alphas weights beta gamma t w vals).bytecodePush =
        v.getD 4 0 + weights[2]! * (1 + v.getD 3 0) := by
  unfold mainRelsE
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Entry `2` of `sevenOf` is the memory's pulled fingerprint. -/
theorem sevenOf_getD2 (shape : Shape) (c1 setup : Array K) (c2 : C2Data) (alphas : List E) (beta : E)
    (w : List E) : (sevenOf shape c1 setup c2 alphas beta w).getD 2 0 =
      memoryPrint (eqTableE alphas) beta (mleB (stackK (StackLayout.new (setupColumns shape)) setup .address) w)
        (memoryAt shape c1 w 3) [memoryAt shape c1 w 0, memoryAt shape c1 w 1, memoryAt shape c1 w 2] := by
  unfold sevenOf
  dsimp only
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.map_nil, List.take_succ_cons,
    List.take_zero, memoryAt]

/-- Entry `4` of `sevenOf` is the bytecode's pulled fingerprint. -/
theorem sevenOf_getD4 (shape : Shape) (c1 setup : Array K) (c2 : C2Data) (alphas : List E) (beta : E)
    (w : List E) : (sevenOf shape c1 setup c2 alphas beta w).getD 4 0 =
      (List.range 16).foldl (fun acc s ↦ if s = 2 then acc else acc + (eqTableE alphas).getD s 0 *
        mleB (Array.ofFn (n := 2 ^ shape.logBytecode) fun k ↦
          (stackK (StackLayout.new (setupColumns shape)) setup .bytecodeTuple).getD (s + 16 * k.val) 0) w)
        (beta + (eqTableE alphas).getD 2 0 * bytecodeFinalAt shape c1 w) := by
  unfold sevenOf
  dsimp only
  simp only [List.getD_cons_succ, List.getD_cons_zero, bytecodeFinalAt]

/-! ## The fingerprints' algebra -/

/-- `2 = 0` in `E`. -/
theorem two_E : (2 : E) = 0 := CharTwo.two_eq_zero

/-- The memory's fingerprint at count `1` is the one at count `c` plus `w_2 (1 + c)`. -/
theorem memoryPrint_one (W : Array E) (β a c l0 l1 l2 : E) :
    memoryPrint W β a 1 [l0, l1, l2] = memoryPrint W β a c [l0, l1, l2] + W.getD 2 0 * (1 + c) := by
  rw [Values.memoryPrint_three, Values.memoryPrint_three]
  linear_combination (-(W.getD 2 0 * c)) * two_E

/-- The verifier's bytecode pull is the tuple's fingerprint, slot `2` the final count. -/
theorem bcPull_eq (W : Array E) (β fin : E) (slot : ℕ → E) :
    (List.range 16).foldl (fun acc s ↦ if s = 2 then acc else acc + W.getD s 0 * slot s) (β + W.getD 2 0 * fin) =
      bytecodePrint W β (fun s ↦ if s = 2 then fin else slot s) := by
  unfold bytecodePrint
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  simp only [OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, Nat.succ_ne_self, ↓reduceIte,
    show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 2 by decide,
    show (5 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 2 by decide,
    show (9 : ℕ) ≠ 2 by decide, show (10 : ℕ) ≠ 2 by decide, show (11 : ℕ) ≠ 2 by decide,
    show (12 : ℕ) ≠ 2 by decide, show (13 : ℕ) ≠ 2 by decide, show (14 : ℕ) ≠ 2 by decide,
    show (15 : ℕ) ≠ 2 by decide]
  ring

/-- The bytecode's fingerprint with slot `2` one is the one with slot `2` the count plus `w_2 (1 + c)`. -/
theorem bcPrint_one (W : Array E) (β fin : E) (slot : ℕ → E) :
    bytecodePrint W β (fun s ↦ if s = 2 then 1 else slot s) =
      bytecodePrint W β (fun s ↦ if s = 2 then fin else slot s) + W.getD 2 0 * (1 + fin) := by
  unfold bytecodePrint
  rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  simp only [OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, Nat.succ_ne_self, ↓reduceIte,
    show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 2 by decide,
    show (5 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 2 by decide,
    show (9 : ℕ) ≠ 2 by decide, show (10 : ℕ) ≠ 2 by decide, show (11 : ℕ) ≠ 2 by decide,
    show (12 : ℕ) ≠ 2 by decide, show (13 : ℕ) ≠ 2 by decide, show (14 : ℕ) ≠ 2 by decide,
    show (15 : ℕ) ≠ 2 by decide]
  linear_combination (-(W.getD 2 0 * fin)) * two_E

/-! ## The relations -/

section Rels

variable {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Bytes} {c beta gamma : E}
  {heap : Array E}

/-- The digit `w_r` the verifier takes. -/
theorem digit_r (t : E) {r : ℕ} (hr : r < tDigits trace.shape) :
    (digitsAt trace.shape t)[r]! = QuotientSecurity.sq^[r] t := by
  rw [list_getElem!_eq, C1.digitsAt_eq_digitsE]
  exact getD_digitsE t hr

/-- The deployed facts a used block's relation takes. -/
structure UsedFacts (trace : Trace) (b : Block) : Prop where
  hh : trace.shape.heap.h ≤ 30
  hal : 2 ^ b.r ∣ b.position
  hr : b.r ≤ trace.shape.heap.h
  hr2 : 2 ≤ b.r
  hr25 : b.r ≤ 25
  hrt : b.r < tDigits trace.shape
  hlm : trace.shape.logMemory ≤ trace.shape.logBytecode + 4
  hlb : trace.shape.logBytecode ≤ tDigits trace.shape

/-- **A used block's relation from its identity at `t`** on the leaf quotient's count. -/
theorem used_of_alg (hH : HeapFacts trace program (eqTableE (busSquares c 4)) beta heap) {b : Block} {i : ℕ}
    (hbi : (b, i) ∈ trace.shape.heap.blocks.zipIdx) (hu : b.leaves ≠ .unused) (U : UsedFacts trace b) (t : E)
    (hholds : (c2Leaf trace program (busSquares c 4) beta heap b).holds = true)
    (hfits : (c2Leaf trace program (busSquares c 4) beta heap b).fits = true)
    (hcount : (leafData (activeOf trace t) (digitsAt trace.shape t) (mOf trace program c beta gamma t heap) b).2.2.1 =
      (c2Leaf trace program (busSquares c 4) beta heap b).count)
    (hlog : Nat.log2 (c2Leaf trace program (busSquares c 4) beta heap b).count < tDigits trace.shape)
    (hlog36 : Nat.log2 (c2Leaf trace program (busSquares c 4) beta heap b).count + 1 ≤ 36)
    (halg : (leafData (activeOf trace t) (digitsAt trace.shape t) (mOf trace program c beta gamma t heap) b).1 *
        (blockR heap b).eval t +
      (leafData (activeOf trace t) (digitsAt trace.shape t) (mOf trace program c beta gamma t heap) b).2.2.2 *
        (leafQ trace program (busSquares c 4) beta heap b).eval t =
      (leafData (activeOf trace t) (digitsAt trace.shape t) (mOf trace program c beta gamma t heap) b).2.1) :
    RelationHolds (hst trace program (c2At trace program c beta gamma heap))
      (blockRel trace.shape.heap.h (activeOf trace t) (digitsAt trace.shape t)
        (mOf trace program c beta gamma t heap) (b, i)) := by
  rw [blockRel_used _ _ _ _ b i hu, hcount, C1.digitsAt_eq_digitsE]
  exact leaf_rel trace program (qflockOf trace) (busSquares c 4) beta gamma heap hH (by have := U.hh; omega) hbi hu
    U.hal U.hr t (n := tDigits trace.shape) U.hrt.le hholds hfits hlog hlog36 _ _ _ halg

end Rels

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.used_of_alg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.used_of_alg

/-- info: 'Pi1.Complete.Core.Assemble.bcPrint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.bcPrint_one
