-- New here: the heap's layout (`Spec.Pi1.HeapLayout.new`): its used blocks laid end to end, its unused blocks past
-- them.
module

public import Pi1.Complete.Core.Rel.Heap.Tree

/-!
# The heap's layout

`HeapLayout.new logMemory logBytecode heights`: the memory's, the bytecode's and each table's blocks (`usedOf`),
sorted largest first, laid end to end from `base = 2^d` (`blocksFrom`, `fold_used`), `d = ⌈log₂ total⌉` so that they
fit (`total_le_base`); then unused blocks covering the rest of `[base, 2·base)` (`unusedBlocks_mem`). `h = d + 1`.
-/

@[expose] public section

namespace Pi1.Complete.Core.HeapProof

open Finset
open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover

/-- The used blocks' kinds and sizes before sorting. -/
def usedOf (logMemory logBytecode : Nat) (heights : List Nat) : List (Leaves × Nat) :=
  [(.memory, logMemory), (.bytecode, logBytecode)] ++ (heights.zipIdx.map fun (r, t) ↦ (.table t, r))

/-- The used blocks sorted as `HeapLayout.new` sorts them. -/
def sortedOf (logMemory logBytecode : Nat) (heights : List Nat) : List (Leaves × Nat) :=
  (usedOf logMemory logBytecode heights).mergeSort fun a b ↦ a.2 > b.2 || (a.2 == b.2 && a.1.order ≤ b.1.order)

/-- The leaves of `2^r` each, laid end to end. -/
def totalOf (l : List (Leaves × Nat)) : Nat := (l.map fun p ↦ 2 ^ p.2).sum

/-- **Blocks laid end to end** from `base + o`. -/
def blocksFrom (base : Nat) : Nat → List (Leaves × Nat) → List Block
  | _, [] => []
  | o, (l, r) :: rest => ⟨l, r, base + o⟩ :: blocksFrom base (o + 2 ^ r) rest

theorem fold_used (base : Nat) (used : List (Leaves × Nat)) (acc : List Block) (o : Nat) :
    used.foldl (fun (blocks, offset) (leaves, r) ↦ (blocks ++ [(⟨leaves, r, base + offset⟩ : Block)],
        offset + 2 ^ r)) (acc, o) =
      (acc ++ blocksFrom base o used, o + totalOf used) := by
  induction used generalizing acc o with
  | nil => simp [blocksFrom, totalOf]
  | cons p rest ih =>
    obtain ⟨l, r⟩ := p
    rw [List.foldl_cons]
    refine (ih _ _).trans ?_
    simp [blocksFrom, totalOf, List.append_assoc, Nat.add_assoc]

theorem fold_total (l : List (Leaves × Nat)) (a : Nat) :
    l.foldl (fun acc (_, r) ↦ acc + 2 ^ r) a = a + totalOf l := by
  induction l generalizing a with
  | nil => simp [totalOf]
  | cons p rest ih =>
    obtain ⟨l, r⟩ := p
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    simp [totalOf, Nat.add_assoc]

/-- `v ≤ 2 ^ log2Ceil v`. -/
theorem log2Ceil_spec (v : Nat) : v ≤ 2 ^ log2Ceil v := by
  unfold log2Ceil
  split
  · rename_i h; have : (1 : Nat) ≤ 2 ^ 0 := le_rfl; omega
  · rename_i h
    have := Nat.lt_log2_self (n := v - 1)
    rw [pow_succ]
    omega

/-- The sorted used blocks of a shape. -/
def heapSorted (s : Shape) : List (Leaves × Nat) := sortedOf s.logMemory s.logBytecode s.heights

/-- The used blocks' leaves of a shape. -/
def heapTotal (s : Shape) : Nat := totalOf (heapSorted s)

/-- The heap's first leaf position, `2^d`. -/
def heapBase (s : Shape) : Nat := 2 ^ log2Ceil (heapTotal s)

/-- **The heap's layout**, unfolded. -/
theorem heap_eq (s : Shape) :
    s.heap = ⟨log2Ceil (heapTotal s) + 1, blocksFrom (heapBase s) 0 (heapSorted s) ++
      unusedBlocks (heapBase s) (heapBase s + 1) (heapTotal s)⟩ := by
  unfold Shape.heap HeapLayout.new heapBase heapTotal heapSorted sortedOf usedOf
  simp only [fold_total, fold_used, Nat.zero_add, List.nil_append]

/-- The used leaves fit below `heapBase`. -/
theorem heapTotal_le (s : Shape) : heapTotal s ≤ heapBase s := log2Ceil_spec _

/-- The sorted used blocks are the unsorted ones, permuted. -/
theorem sortedOf_perm (lm lb : Nat) (heights : List Nat) : (sortedOf lm lb heights).Perm (usedOf lm lb heights) :=
  List.mergeSort_perm _ _

/-! ## The unused blocks -/

/-- Every block of `unusedBlocks` is unused and lies in the heap's free range. -/
theorem unusedBlocks_mem (base : Nat) :
    ∀ fuel offset, ∀ b ∈ unusedBlocks base fuel offset,
      b.leaves = .unused ∧ base + offset ≤ b.position ∧ b.position + 2 ^ b.r ≤ 2 * base
  | 0, _, b, hb => by simp [unusedBlocks] at hb
  | fuel + 1, offset, b, hb => by
    unfold unusedBlocks at hb
    split at hb
    · rename_i hlt
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨rfl, le_refl _, ?_⟩
        simp only
        generalize hr : ((List.range (min (trailingZeros offset) 63 + 1)).reverse.find?
          fun r ↦ decide (offset + 2 ^ r ≤ base)).getD 0 = r
        rcases hfind : (List.range (min (trailingZeros offset) 63 + 1)).reverse.find?
            (fun r ↦ decide (offset + 2 ^ r ≤ base)) with _ | r'
        · rw [hfind] at hr
          simp only [Option.getD_none] at hr
          subst hr
          simp only [pow_zero]
          omega
        · rw [hfind] at hr
          simp only [Option.getD_some] at hr
          subst hr
          have := List.find?_some hfind
          simp only [decide_eq_true_eq] at this
          omega
      · obtain ⟨h1, h2, h3⟩ := unusedBlocks_mem base fuel _ b hb
        exact ⟨h1, le_trans (by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _) h2, h3⟩
    · simp at hb

end Pi1.Complete.Core.HeapProof

end

/-- info: 'Pi1.Complete.Core.HeapProof.heap_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.heap_eq

/-- info: 'Pi1.Complete.Core.HeapProof.unusedBlocks_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.unusedBlocks_mem
