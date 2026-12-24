-- New here: the leaves `heapOf` places, block by block, on the heap's layout.
module

public import Pi1.Complete.Core.Rel.Heap.Layout

/-!
# The blocks placed

`heapOf` starts from `2^h` ones and writes each used block's values at its positions (`placeStep`). On blocks laid end
to end (`blocksFrom`), each block's positions end with its values (`fold_inBlock`), the positions before and after them
are untouched (`fold_low`, `fold_high`), and the product of the positions they cover is the product of every block's
values (`fold_prod`). Unused blocks write nothing (`fold_unused`).
-/

@[expose] public section

namespace Pi1.Complete.Core.HeapProof

open Finset
open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover

/-- **`heapOf`'s step on a block**, the values of each kind given. -/
def placeStep (V : Leaves → Array E) (heap : Array E) (b : Block) : Array E :=
  if b.leaves = .unused then heap else placeAt (V b.leaves) heap b.position (2 ^ b.r)

theorem size_placeStep (V : Leaves → Array E) (heap : Array E) (b : Block) :
    (placeStep V heap b).size = heap.size := by
  unfold placeStep; split <;> simp [size_placeAt]

/-- Placing unused blocks changes nothing. -/
theorem fold_unused (V : Leaves → Array E) (A : Array E) (bs : List Block) (h : ∀ b ∈ bs, b.leaves = .unused) :
    bs.foldl (placeStep V) A = A := by
  induction bs generalizing A with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons, show placeStep V A b = A by unfold placeStep; rw [ite_eq_left (h b (by simp))]]
    exact ih A fun b' hb' ↦ h b' (by simp [hb'])

/-- Placing blocks keeps the size. -/
theorem size_fold (V : Leaves → Array E) (A : Array E) (bs : List Block) :
    (bs.foldl (placeStep V) A).size = A.size := by
  induction bs generalizing A with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, ih, size_placeStep]

section Used

variable (V : Leaves → Array E) (base : Nat)

theorem fold_low : ∀ (used : List (Leaves × Nat)) (o : Nat) (A : Array E) (x : Nat), x < base + o →
    ((blocksFrom base o used).foldl (placeStep V) A).getD x 0 = A.getD x 0
  | [], _, _, _, _ => rfl
  | (l, r) :: rest, o, A, x, hx => by
    have := Nat.two_pow_pos r
    simp only [blocksFrom, List.foldl_cons]
    rw [fold_low rest (o + 2 ^ r) _ x (by omega)]
    unfold placeStep
    split
    · rfl
    · rw [getD_placeAt, ite_eq_right (by simp only; omega)]

/-- Placing the used blocks leaves the entries past them. -/
theorem fold_high : ∀ (used : List (Leaves × Nat)) (o : Nat) (A : Array E) (x : Nat),
    base + o + totalOf used ≤ x →
    ((blocksFrom base o used).foldl (placeStep V) A).getD x 0 = A.getD x 0
  | [], _, _, _, _ => rfl
  | (l, r) :: rest, o, A, x, hx => by
    have ht : totalOf ((l, r) :: rest) = 2 ^ r + totalOf rest := by simp [totalOf]
    simp only [blocksFrom, List.foldl_cons]
    rw [fold_high rest (o + 2 ^ r) _ x (by omega)]
    unfold placeStep
    split
    · rfl
    · rw [getD_placeAt, ite_eq_right (by simp only; omega)]

/-- **Each block's positions end with its values.** -/
theorem fold_inBlock : ∀ (used : List (Leaves × Nat)) (o : Nat) (A : Array E),
    (∀ p ∈ used, p.1 ≠ .unused) → base + o + totalOf used ≤ A.size →
    ∀ b ∈ blocksFrom base o used, ∀ i < 2 ^ b.r,
      ((blocksFrom base o used).foldl (placeStep V) A).getD (b.position + i) 0 = (V b.leaves).getD i 0
  | [], _, _, _, _, b, hb, _, _ => by simp [blocksFrom] at hb
  | (l, r) :: rest, o, A, hu, hs, b, hb, i, hi => by
    have ht : totalOf ((l, r) :: rest) = 2 ^ r + totalOf rest := by simp [totalOf]
    have hl : l ≠ .unused := hu (l, r) (by simp)
    simp only [blocksFrom, List.foldl_cons, List.mem_cons] at hb ⊢
    rcases hb with rfl | hb
    · simp only at hi ⊢
      rw [fold_low V base rest (o + 2 ^ r) _ _ (by omega)]
      unfold placeStep
      rw [ite_eq_right hl, getD_placeAt, ite_eq_left (by simp only; omega), Nat.add_sub_cancel_left]
    · exact fold_inBlock rest (o + 2 ^ r) _ (fun p hp ↦ hu p (by simp [hp]))
        (by rw [size_placeStep]; omega) b hb i hi

/-- **The product of the blocks' positions** is the product of every block's values. -/
theorem fold_prod : ∀ (used : List (Leaves × Nat)) (o : Nat) (A : Array E),
    (∀ p ∈ used, p.1 ≠ .unused) → base + o + totalOf used ≤ A.size →
    ∏ x ∈ Ico (base + o) (base + o + totalOf used), ((blocksFrom base o used).foldl (placeStep V) A).getD x 0 =
      (used.map fun p ↦ ∏ i ∈ range (2 ^ p.2), (V p.1).getD i 0).prod
  | [], _, _, _, _ => by simp [totalOf]
  | (l, r) :: rest, o, A, hu, hs => by
    have ht : totalOf ((l, r) :: rest) = 2 ^ r + totalOf rest := by simp [totalOf]
    have hl : l ≠ .unused := hu (l, r) (by simp)
    have hs' : base + (o + 2 ^ r) + totalOf rest ≤ (placeStep V A ⟨l, r, base + o⟩).size := by
      rw [size_placeStep]; omega
    rw [ht, ← Nat.add_assoc, ← prod_Ico_consecutive _ (Nat.le_add_right (base + o) (2 ^ r))
      (Nat.le_add_right _ _)]
    simp only [blocksFrom, List.foldl_cons, List.map_cons, List.prod_cons]
    congr 1
    · rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
      refine prod_congr rfl fun i hi ↦ ?_
      rw [mem_range] at hi
      rw [fold_low V base rest (o + 2 ^ r) _ _ (by omega)]
      unfold placeStep
      rw [ite_eq_right hl, getD_placeAt, ite_eq_left (by simp only; omega), Nat.add_sub_cancel_left]
    · have := fold_prod rest (o + 2 ^ r) _ (fun p hp ↦ hu p (by simp [hp])) hs'
      rwa [← Nat.add_assoc] at this

end Used

end Pi1.Complete.Core.HeapProof

end

/-- info: 'Pi1.Complete.Core.HeapProof.fold_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.fold_prod

/-- info: 'Pi1.Complete.Core.HeapProof.fold_inBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.fold_inBlock
