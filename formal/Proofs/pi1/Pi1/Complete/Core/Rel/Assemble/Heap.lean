-- New here: `C2`'s heap relations at `t` on the honest stacks (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Block
public import Pi1.Complete.Core.Rel.Heap

/-!
# The heap's relations at `t`

On `c2Data` (what `c2Of` makes from the honest heap), with C2's columns read back (`Reads`):

* **`tree_rel`**: the heap's tree relation holds at every `t`, given the tree quotient exact (`AtT.tree_holds`);
* **`root_rel`**: the heap's root relation holds, `init · T(1) = fin` from the heap's root (`HeapFacts.root`,
  `expectedRoot`) and a non-degenerate `β` (the initial state's fingerprint `init` nonzero);
* **`unused_rel`**: an unused block's relation holds: its leaves are one, so the block's polynomial is one
  (`novelE_mixed`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset Polynomial

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Sound.Code Pi1.Complete.Core.AtT Pi1.Complete.Core.Quot
  Pi1.Complete.Core.Values Pi1.Complete.Core.HeapProof
open Membership.Completeness.Novel (nov nov_congr natDegree_nov_lt)

section Rels

variable (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E) (beta gamma : E)
  (heap : Array E)

/-- The honest stacks on `c2Data`. -/
abbrev stOf : Stacks := hst trace program (c2Data trace program z alphas beta gamma heap)

/-- `C2` in the honest stacks: its layout and its placed words. -/
theorem stOf_c2 : stOf trace program z alphas beta gamma heap .c2 =
    (StackLayout.new (c2Cols trace program z alphas beta gamma heap),
      placeAll (StackLayout.new (c2Cols trace program z alphas beta gamma heap))
        (c2Placements trace program z alphas beta gamma heap)
        (Array.replicate (2 ^ (StackLayout.new (c2Cols trace program z alphas beta gamma heap)).vars) 0)) := by
  simp only [stOf, hst, honestStacks]
  rw [c2Data_layout, c2Data_words]

/-- A column of `C2` in the honest stacks, as `Reads` states it. -/
theorem c2_column (col : Column) (p : List E) :
    columnAt (stOf trace program z alphas beta gamma heap .c2) col p =
      mleLimbs ((c2Data trace program z alphas beta gamma heap).layout trace.shape)
        (c2Data trace program z alphas beta gamma heap).words col p := by
  rw [stOf_c2, c2Data_layout, c2Data_words]
  simp only [columnAt]

/-- The heap's polynomial's coefficients. -/
def heapCoeff (j : Nat) : E := (c2HeapNovel trace heap).getD j 0

/-- **The heap at the digits of `x` is its polynomial at `x`.** -/
theorem heap_read (p : List E) (x : E)
    (hp : ∀ l < trace.shape.heap.h, p.getD l 0 = QuotientSecurity.sq^[l] x) :
    columnAt (stOf trace program z alphas beta gamma heap .c2) .heap p =
      (nov 0 trace.shape.heap.h (heapCoeff trace heap)).eval x := by
  rw [c2_column]
  rw [read_heap, novelE_eval _ _ hp]
  rfl

/-- **The heap's tree relation holds at every `t`**, the tree quotient exact. -/
theorem tree_rel (hF : HeapFacts trace program (eqTableE alphas) beta heap) {N : Nat}
    (hN : trace.shape.heap.h < N) (t heapValue : E)
    (hval : heapValue = (nov 0 trace.shape.heap.h (heapCoeff trace heap)).eval t)
    (hq : ∀ a, 2 ^ trace.shape.heap.h + 1 ≤ a → (c2Tree trace heap).novel.getD a 0 = 0)
    (hexact : treeNumerator (nov 0 trace.shape.heap.h (heapCoeff trace heap)) =
      nov 0 N (fun a ↦ (c2Tree trace heap).novel.getD a 0) * QuotientSecurity.digitPoly trace.shape.heap.h) :
    let n := max trace.shape.heap.h (trace.shape.constraintVars + 4) + 2
    let w := digitsE t n
    let h := trace.shape.heap.h
    let atT := w.take h
    let atS := (w.drop 1).take h
    let atNext := atT.set 0 (atT[0]! + 1)
    RelationHolds (stOf trace program z alphas beta gamma heap)
      ⟨[term .heap atS w[1]!, term .heap atNext (w[1]! * heapValue),
        term (.treeQuotient 0) atT w[h]!, term (.treeQuotient 1) [] (w[h]! * w[h]!)], 0⟩ :=
  tree_holds (stOf trace program z alphas beta gamma heap) (by have := hF.depth; omega) (by omega) hN t heapValue
    (heapCoeff trace heap) (fun a ↦ (c2Tree trace heap).novel.getD a 0)
    (heap_read trace program z alphas beta gamma heap)
    (fun p x hp ↦ by
      rw [c2_column]
      rw [read_tree0, novelE_eval _ _ hp])
    (by rw [c2_column]; rw [read_tree1])
    hval hq hexact

/-- **The heap's tree relation holds at every `t`** on the honest heap (`HeapFacts`), the tree quotient exact by
`Quot.treeQuotient_honest`, at heap heights `2 … 30`. -/
theorem tree_rel' (hF : HeapFacts trace program (eqTableE alphas) beta heap) (hh2 : 2 ≤ trace.shape.heap.h)
    (hh30 : trace.shape.heap.h ≤ 30) (t heapValue : E)
    (hval : heapValue = (nov 0 trace.shape.heap.h (heapCoeff trace heap)).eval t) :
    let n := max trace.shape.heap.h (trace.shape.constraintVars + 4) + 2
    let w := digitsE t n
    let h := trace.shape.heap.h
    let atT := w.take h
    let atS := (w.drop 1).take h
    let atNext := atT.set 0 (atT[0]! + 1)
    RelationHolds (stOf trace program z alphas beta gamma heap)
      ⟨[term .heap atS w[1]!, term .heap atNext (w[1]! * heapValue),
        term (.treeQuotient 0) atT w[h]!, term (.treeQuotient 1) [] (w[h]! * w[h]!)], 0⟩ := by
  obtain ⟨q, hq0, hN, hnov, -, -⟩ := treeQuotient_honest hF hh2 hh30
  have hget : ∀ a, (c2Tree trace heap).novel.getD a 0 = q a := fun a ↦ by
    unfold c2Tree c2HeapNovel
    rw [hnov, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    split_ifs with ha
    · rfl
    · have := Nat.two_pow_pos (min 13 (trace.shape.heap.h - 1))
      exact (hq0 a (by omega)).symm
  have hB : Spec.Membership.basisSize = 36 := rfl
  refine tree_rel trace program z alphas beta gamma heap hF (N := Spec.Membership.basisSize) (by omega) t heapValue
    hval (fun a ha ↦ by rw [hget]; exact hq0 a ha) ?_
  have hc : nov 0 Spec.Membership.basisSize (fun a ↦ (c2Tree trace heap).novel.getD a 0) =
      nov 0 Spec.Membership.basisSize q := nov_congr 0 _ fun a _ ↦ hget a
  rw [hc, ← hN]
  unfold treeNumerator treeNum heapPoly heapCoeff c2HeapNovel
  ring

/-- `ω_1 = 1`. -/
theorem point_one : Spec.Membership.point 1 = 1 := by
  have := Pi1.Complete.Core.Quot.point_odd 0
  simpa [Spec.Membership.point] using this

/-- **The heap's polynomial at a leaf** `ω_j` is the leaf. -/
theorem heapPoly_at (hF : HeapFacts trace program (eqTableE alphas) beta heap) (hh : trace.shape.heap.h ≤ 32)
    {j : Nat} (hj : j < 2 ^ trace.shape.heap.h) :
    (nov 0 trace.shape.heap.h (heapCoeff trace heap)).eval (ofK (Spec.Membership.point j)) = heap.getD j 0 := by
  have hB : (32 : Nat) ≤ Spec.Membership.basisSize := by decide
  have h := nov_coefficientsE (m := trace.shape.heap.h) (by omega) 0 heap hF.size hj
  rw [zero_add] at h
  exact h

/-- **The heap's root relation holds**: `init · T(1) = fin`. -/
theorem root_rel (hF : HeapFacts trace program (eqTableE alphas) beta heap) (hh : trace.shape.heap.h ≤ 32)
    (hb : ¬ BadBeta trace program alphas beta) :
    let h := trace.shape.heap.h
    let W := eqTableE alphas
    let init := statePrint W beta 1
    let fin := statePrint W beta (gpow (2 ^ trace.shape.logBytecode - 1))
    RelationHolds (stOf trace program z alphas beta gamma heap)
      ⟨[term .heap ((List.range h).map fun l ↦ if l = 0 then (1 : E) else 0) init], fin⟩ := by
  intro h W init fin
  refine root_holds (stOf trace program z alphas beta gamma heap) (heapCoeff trace heap) init fin
    (heap_read trace program z alphas beta gamma heap) ?_
  have h1 : (1 : E) = ofK (Spec.Membership.point 1) := by rw [point_one]; rfl
  have hpos : 1 < 2 ^ h := Nat.one_lt_two_pow (by have := hF.depth; omega)
  rw [h1, heapPoly_at trace program alphas beta heap hF hh hpos, hF.root]
  have hinit : init ≠ 0 := by
    show statePrint W beta 1 ≠ 0
    rw [statePrint_eq]
    exact fp_ne_of_not_bad hb List.mem_cons_self
  show init * (statePrint W beta (gpow (2 ^ trace.shape.logBytecode - 1)) * init⁻¹) = fin
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ hinit, mul_one]

/-- **An unused block's relation holds**: its leaves are one. -/
theorem unused_rel (hF : HeapFacts trace program (eqTableE alphas) beta heap) (hh : trace.shape.heap.h ≤ 32)
    {b : Block} (hbm : b ∈ trace.shape.heap.blocks) (hbu : b.leaves = .unused) (hal : 2 ^ b.r ∣ b.position)
    (hr : b.r ≤ trace.shape.heap.h) (t : E) {w : List E} (hw : ∀ l < b.r, w[l]! = QuotientSecurity.sq^[l] t) :
    RelationHolds (stOf trace program z alphas beta gamma heap)
      ⟨[term .heap (mixedAt trace.shape.heap.h b.r b.position w) 1], 1⟩ := by
  have hin := (hF.leafLevel b hbm).2
  unfold RelationHolds
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [termValue_term _ _ (fun _ h ↦ by cases h), one_mul]
  show columnAt (stOf trace program z alphas beta gamma heap .c2) .heap _ = _
  rw [c2_column]
  rw [read_heap]
  unfold c2HeapNovel
  rw [novelE_mixed hh hr hal hin heap hF.size t hw]
  -- the block's polynomial is one: it is one at every leaf
  have hB : (32 : Nat) ≤ Spec.Membership.basisSize := by decide
  have hpowr : 2 ^ b.r ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (hr.trans hh)
  have hpowB : 2 ^ 32 ≤ 2 ^ Spec.Membership.basisSize := Nat.pow_le_pow_right (by norm_num) hB
  have hone : (nov 0 b.r fun a ↦ (coefficientsE b.r 0 (heap.extract b.position (b.position + 2 ^ b.r))).getD a 0) =
      C 1 := by
    refine eq_of_eval_points (base := 0) (T := 2 ^ b.r) (natDegree_nov_lt _ _)
      (by rw [natDegree_C]; exact Nat.two_pow_pos _) (by omega) fun i hi ↦ ?_
    rw [Nat.zero_add, block_eval hh hr hin heap hF.size hi, eval_C]
    have hl := hF.leaf b hbm i hi
    rw [hbu] at hl
    simpa [leafDen, leafNum] using hl
  rw [hone, eval_C]

end Rels

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.tree_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.tree_rel

/-- info: 'Pi1.Complete.Core.Assemble.tree_rel'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.tree_rel'

/-- info: 'Pi1.Complete.Core.Assemble.root_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.root_rel

/-- info: 'Pi1.Complete.Core.Assemble.unused_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.unused_rel
