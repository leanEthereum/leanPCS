-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsReal/Realize.lean (`kvRealizesK`) and
-- b928045d:formal/legacy/UniSound/UniSound/Ids/LvRealize.lean, on `hdOf` and the Keccak VM's instance read off `C1`
-- (`Pi1.Stack.kvStack`).
module

public import Pi1.Ids.RowPos
public import Pi1.Ids.MainOk
public import Pi1.Heap.LeanIsa

@[expose] public section

/-!
# The heap read off `C1` realizes the Keccak VM's bus

**`hdOf_realizes`**: where the copies hold (so the counts fit), the heap read off `C1` (`hdOf`) has, on each side, a
permutation of the Keccak VM's instance's tuples (`Heap.Realizes`) at the stack `C1` carries (`stackK`):

* the heap's blocks are, by kind and size, the memory's, the bytecode's and the six tables' (`HeapGood`), unused
  blocks having none (`heapSide_perm`);
* a table's active rows of `C1` are its executed rows at their positions (`active_perm`), whose tuples are the
  instance's (`rowTuples_eq`, by `Pi1.Stack.column_kvStack`);
* the memory's, the bytecode's and the state boundary's tuples are the instance's boundary rows (`memRow_eq`, …).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Stack
open Lv42.Protocol (Side M3Instance)

/-- A block's tuples of a side. -/
def sideTuples : Side → Heap.LeafBlock (Vector K 16) → List (Vector K 16)
  | .push, b => b.pushes
  | .pull, b => b.pulls

/-- A block of a kind and a size. -/
noncomputable def kindBlock (D : Dep) (counts : List ℕ) (c : Stk) (k : Leaves × ℕ) : Heap.LeafBlock (Vector K 16) :=
  blockOfK D counts c ⟨k.1, k.2, 0⟩

theorem blockOfK_kind (D : Dep) (counts : List ℕ) (c : Stk) (b : Block) :
    blockOfK D counts c b = kindBlock D counts c (b.leaves, b.r) := rfl

/-- **The heap's blocks, side by side**, are the shape's kinds'. -/
theorem heapSide_perm (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) (counts : List ℕ) (c : Stk) (σ : Side) :
    (D.shape.heap.blocks.flatMap fun b ↦ sideTuples σ (blockOfK D counts c b)).Perm
      ((shapeKinds D.shape).flatMap fun k ↦ sideTuples σ (kindBlock D counts c k)) := by
  have e1 : (D.shape.heap.blocks.flatMap fun b ↦ sideTuples σ (blockOfK D counts c b)) =
      (D.shape.heap.blocks.map fun b ↦ (b.leaves, b.r)).flatMap fun k ↦ sideTuples σ (kindBlock D counts c k) := by
    rw [List.flatMap_map]; rfl
  have e2 := Heap.LeanIsa.flatMap_filter_of_nil (fun k : Leaves × ℕ ↦ k.1 != .unused)
    (fun k ↦ sideTuples σ (kindBlock D counts c k)) (D.shape.heap.blocks.map fun b ↦ (b.leaves, b.r))
    (fun k _ hk ↦ by
      simp only [bne_eq_false_iff_eq] at hk
      obtain ⟨L, r⟩ := k
      simp only at hk
      subst hk
      cases σ <;> simp [sideTuples, kindBlock, blockOfK, Heap.LeafBlock.pushes_unused, Heap.LeafBlock.pulls_unused])
  have e3 : (D.shape.heap.blocks.map fun b ↦ (b.leaves, b.r)).filter (fun k : Leaves × ℕ ↦ k.1 != .unused) =
      blockKinds D.shape := by
    rw [List.filter_map]; rfl
  rw [e1, ← e2, e3]
  exact (heapGood_of hs).kinds.flatMap_right _

/-! ## The tables -/

/-- The tuples of table `t`'s block of `C1` on a side: its active rows'. -/
theorem tableSide_eq (S : Shape) (counts : List ℕ) (c : Stk) (σ : Side) (r : ℕ) {t : ℕ} (ht : t < 6) :
    sideTuples σ (tableBlockK S counts c r t) =
      ((List.range (2 ^ r)).filter (rowActive (counts.getD t 0) r)).flatMap
        fun y ↦ rowTuplesK ⟨t, ht⟩ σ (c1Row S c t y) := by
  rw [← flatMap_ite_filter]
  cases σ <;> simp [sideTuples, tableBlockK, ht, Heap.LeafBlock.pushes, Heap.LeafBlock.pulls]

/-- **A table's executed rows' tuples, read off the instance**, are `rowTuplesK` at `C1`'s rows. -/
theorem rowTuples_eq (D : Dep) (hp : D.program.Valid) (s : St4) (c : Stk) (t : Fin 6) (σ : Side) {x : ℕ}
    (hx : x < (countsNat s).getD t 0) :
    Heap.rowTuples (instK D hp s) (stackK D hp s c) (Lv42.Protocol.LeanIsa.opIdx t) σ x =
      rowTuplesK t σ (c1Row D.shape c t
        (rowPosition ((countsNat s).getD t 0) (D.shape.heights.getD t 0) x)) := by
  have hτ : x < 2 ^ (instK D hp s).τ (Lv42.Protocol.LeanIsa.opIdx t) :=
    lt_of_lt_of_le hx ((sizesK D s).rows_le t)
  unfold Heap.rowTuples rowTuplesK
  simp only [hτ, ↓reduceDIte]
  refine List.map_congr_left fun f _ ↦ ?_
  unfold Heap.flushTuple
  congr 1
  funext P
  congr 1
  funext i
  unfold M3Instance.row
  refine (column_kvStack (KeccakVmProofs.progOf D.program hp) (sizesK D s) D.shape c _ _).trans ?_
  fin_cases t <;> simp [kvColumn, c1Row, c1Val, sizesK, sizesOf, Lv42.Protocol.LeanIsa.opIdx]

/-- **A table's sides**: the heap's block of `C1` and the instance's flushes of the table are permutations. -/
theorem tableSide_perm (D : Dep) (hp : D.program.Valid) (hs : D.shape ∈ Security.Pi1.shapes) (s : St4) (c : Stk)
    (hfit : CountsFit D.shape s.2) (t : Fin 6) (σ : Side) :
    (sideTuples σ (kindBlock D (countsNat s) c (.table t, D.shape.heights.getD t 0))).Perm
      (Heap.tableTuples (instK D hp s) (stackK D hp s c) (Lv42.Protocol.LeanIsa.opIdx t) σ) := by
  set n := (countsNat s).getD t 0 with hn
  set h := D.shape.heights.getD t 0 with hh
  have hS6 : D.shape.heights.length = 6 := Pi1.Sound.Inst.heights_length hs
  have htl : t.val < s.2.length := by rw [hfit.1, hS6]; exact t.isLt
  obtain ⟨n', hn', hn32, he⟩ := hfit.2 t htl
  have hnn : n = n' := by
    rw [hn]
    unfold countsNat
    rw [List.getD_eq_getElem _ _ (by simpa using htl), List.getElem_map, ← List.getD_eq_getElem _ 0 htl, he]
    exact toNat_eK n' hn32
  have hnh : n ≤ 2 ^ h := hnn ▸ hn'
  have e1 : sideTuples σ (kindBlock D (countsNat s) c (.table t, h)) =
      ((List.range (2 ^ h)).filter (rowActive n h)).flatMap
        fun y ↦ rowTuplesK t σ (c1Row D.shape c t y) :=
    tableSide_eq D.shape (countsNat s) c σ h t.isLt
  rw [e1]
  refine ((active_perm h n hnh).symm.flatMap_right _).trans ?_
  rw [List.flatMap_map]
  refine List.Perm.trans ?_ (Heap.rows_perm_tableTuples _ _ _ σ)
  have hrows : (instK D hp s).rows (Lv42.Protocol.LeanIsa.opIdx t) = n := by
    show (sizesK D s).rows t = n
    rfl
  rw [hrows]
  exact List.Perm.of_eq (List.flatMap_congr fun x hx ↦ (rowTuples_eq D hp s c t σ (List.mem_range.mp hx)).symm)

end Pi1.Ids

end

/-- info: 'Pi1.Ids.tableSide_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.tableSide_perm

/-- info: 'Pi1.Ids.heapSide_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.heapSide_perm
