-- New here: the prover's product heap (`Spec.Pi1.Prover.treeLevels`) is the heap of its leaves.
module

public import Spec.Pi1.Prover
public import Pi1.Heap.Honest
public import Pi1.Complete.Core.Rel.Statement

/-!
# The prover's tree of products

`Spec.Pi1.Prover.treeLevels h heap` sets every inner node `1 ≤ i < 2^(h-1)` to the product of its children, from the
leaves up, and position `0` to zero. It is `Heap.heapOf h` of its leaves on every position `1 ≤ i < 2^h`
(`treeLevels_getD`): the leaves `[2^(h-1), 2^h)` are kept (`treeLevels_leaf`), every inner node is the product of its
children (`treeLevels_node`), and the root is the product of the leaves (`treeLevels_root`).

Also the array facts the heap's proofs use: `set!`, and the placement of a block's values (`placeAt`).
-/

@[expose] public section

namespace Pi1.Complete.Core.HeapProof

open Finset
open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover

/-! ## Arrays -/

theorem getD_set! (a : Array E) (i j : Nat) (v : E) :
    (a.set! i v).getD j 0 = if i = j ∧ i < a.size then v else a.getD j 0 := by
  simp only [Array.set!, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < a.size
    · simp [hi]
    · simp [hi]
  · simp [hij]

theorem size_set! (a : Array E) (i : Nat) (v : E) : (a.set! i v).size = a.size := by
  simp [Array.set!]

/-- An entry of `replicate n v` is `v`. -/
theorem getD_replicate (n x : Nat) (v : E) (hx : x < n) : (Array.replicate n v).getD x 0 = v := by
  simp [Array.getD_eq_getD_getElem?, hx]

/-! ## A block placed -/

/-- **A block's values placed** at `pos`: what `heapOf` writes for a block of `n` leaves. -/
def placeAt (values heap : Array E) (pos n : Nat) : Array E :=
  (List.range n).foldl (fun heap i ↦ heap.set! (pos + i) (values.getD i 0)) heap

/-- `placeAt` keeps the heap's size. -/
theorem size_placeAt (values heap : Array E) (pos n : Nat) : (placeAt values heap pos n).size = heap.size := by
  unfold placeAt
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, size_set!, ih]

/-- `placeAt` reads `values` inside the placed range and the heap outside. -/
theorem getD_placeAt (values heap : Array E) (pos n x : Nat) :
    (placeAt values heap pos n).getD x 0 =
      if pos ≤ x ∧ x < pos + n ∧ x < heap.size then values.getD (x - pos) 0 else heap.getD x 0 := by
  induction n with
  | zero =>
    unfold placeAt
    simp only [List.range_zero, List.foldl_nil]
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    have hs : placeAt values heap pos (n + 1) = (placeAt values heap pos n).set! (pos + n) (values.getD n 0) := by
      unfold placeAt
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hs, getD_set!, size_placeAt, ih]
    by_cases hx : pos + n = x
    · subst hx
      by_cases hl : pos + n < heap.size
      · simp [hl]
      · simp [hl]
    · rw [ite_eq_right (by tauto)]
      by_cases h1 : pos ≤ x ∧ x < pos + n ∧ x < heap.size
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]

/-! ## The tree -/

/-- One step of `treeLevels`: inner node `i` the product of its children. -/
def treeStep (heap : Array E) (i : Nat) : Array E :=
  if i = 0 then heap else heap.set! i (heap.getD (2 * i) 0 * heap.getD (2 * i + 1) 0)

theorem treeLevels_eq (h : Nat) (heap : Array E) :
    treeLevels h heap = ((List.range (2 ^ (h - 1))).foldr (fun i acc ↦ treeStep acc i) heap).set! 0 0 := by
  unfold treeLevels
  rw [List.foldl_reverse]
  rfl

theorem size_treeStep (heap : Array E) (i : Nat) : (treeStep heap i).size = heap.size := by
  unfold treeStep; split <;> simp

/-- The steps from `n - 1` down to `0`, from a heap right at every position `≥ n`, give a heap right everywhere. -/
theorem foldr_treeStep (h : Nat) (hh : 1 ≤ h) (leaf : Nat → E) :
    ∀ n, n ≤ 2 ^ (h - 1) → ∀ A : Array E, A.size = 2 ^ h →
      (∀ x, n ≤ x → 0 < x → x < 2 ^ h → A.getD x 0 = Heap.heapOf h leaf x) →
      ((List.range n).foldr (fun i acc ↦ treeStep acc i) A).size = 2 ^ h ∧
        ∀ x, 0 < x → x < 2 ^ h →
          ((List.range n).foldr (fun i acc ↦ treeStep acc i) A).getD x 0 = Heap.heapOf h leaf x
  | 0, _, A, hs, hA => ⟨hs, fun x hx0 hx ↦ hA x (Nat.zero_le x) hx0 hx⟩
  | n + 1, hn, A, hs, hA => by
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
    have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel hh]
    refine foldr_treeStep h hh leaf n (by omega) (treeStep A n) (by rw [size_treeStep, hs]) fun x hnx hx0 hx ↦ ?_
    unfold treeStep
    by_cases hn0 : n = 0
    · subst hn0
      rw [ite_eq_left rfl]
      exact hA x (by omega) hx0 hx
    · rw [ite_eq_right hn0, getD_set!]
      by_cases hxn : n = x
      · subst hxn
        rw [ite_eq_left ⟨rfl, by omega⟩, hA (2 * n) (by omega) (by omega) (by omega),
          hA (2 * n + 1) (by omega) (by omega) (by omega), Heap.heapOf_node leaf hn0 (by omega) hh]
      · rw [ite_eq_right (by tauto)]
        exact hA x (by omega) hx0 hx

/-- **`treeLevels` is the heap of its leaves**: on every position `1 ≤ x < 2^h`, `Heap.heapOf h` of the input's
values. -/
theorem treeLevels_getD (h : Nat) (hh : 1 ≤ h) (A : Array E) (hs : A.size = 2 ^ h) :
    (treeLevels h A).size = 2 ^ h ∧ (treeLevels h A).getD 0 0 = 0 ∧
      ∀ x, 0 < x → x < 2 ^ h → (treeLevels h A).getD x 0 = Heap.heapOf h (fun i ↦ A.getD i 0) x := by
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel hh]
  obtain ⟨hs', hB⟩ := foldr_treeStep h hh (fun i ↦ A.getD i 0) (2 ^ (h - 1)) le_rfl A hs fun x hx _ hx2 ↦
    (Heap.heapOf_leaf (fun i ↦ A.getD i 0) hx hx2 (by have := Nat.one_le_two_pow (n := h - 1); omega)).symm
  rw [treeLevels_eq]
  refine ⟨by rw [size_set!, hs'], ?_, fun x hx0 hx ↦ ?_⟩
  · rw [getD_set!, ite_eq_left ⟨rfl, by rw [hs']; exact Nat.two_pow_pos h⟩]
  · rw [getD_set!, ite_eq_right (by omega)]
    exact hB x hx0 hx

/-- **The leaves are kept.** -/
theorem treeLevels_leaf (h : Nat) (hh : 1 ≤ h) (A : Array E) (hs : A.size = 2 ^ h) {x : Nat}
    (h1 : 2 ^ (h - 1) ≤ x) (h2 : x < 2 ^ h) : (treeLevels h A).getD x 0 = A.getD x 0 := by
  rw [(treeLevels_getD h hh A hs).2.2 x (by have := Nat.one_le_two_pow (n := h - 1); omega) h2,
    Heap.heapOf_leaf _ h1 h2 (by have := Nat.one_le_two_pow (n := h - 1); omega)]

/-- **Every inner node is the product of its children.** -/
theorem treeLevels_node (h : Nat) (hh : 1 ≤ h) (A : Array E) (hs : A.size = 2 ^ h) {i : Nat} (h1 : 1 ≤ i)
    (h2 : i < 2 ^ (h - 1)) :
    (treeLevels h A).getD i 0 = (treeLevels h A).getD (2 * i) 0 * (treeLevels h A).getD (2 * i + 1) 0 := by
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ', Nat.sub_add_cancel hh]
  obtain ⟨-, -, hT⟩ := treeLevels_getD h hh A hs
  rw [hT i (by omega) (by omega), hT (2 * i) (by omega) (by omega), hT (2 * i + 1) (by omega) (by omega),
    Heap.heapOf_node _ (by omega) h2 hh]

/-- **The root is the product of the leaves.** -/
theorem treeLevels_root (h : Nat) (hh : 1 ≤ h) (A : Array E) (hs : A.size = 2 ^ h) :
    (treeLevels h A).getD 1 0 = ∏ x ∈ Ico (2 ^ (h - 1)) (2 ^ h), A.getD x 0 := by
  have h2 : 1 < 2 ^ h := Nat.one_lt_two_pow (by omega)
  rw [(treeLevels_getD h hh A hs).2.2 1 (by norm_num) h2,
    Heap.root_eq_prod_leaves hh (Heap.treeHolds_heapOf hh _)]
  refine prod_congr rfl fun x hx ↦ ?_
  rw [mem_Ico] at hx
  exact Heap.heapOf_leaf _ hx.1 hx.2 (by have := Nat.one_le_two_pow (n := h - 1); omega)

end Pi1.Complete.Core.HeapProof

end

/-- info: 'Pi1.Complete.Core.HeapProof.treeLevels_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.treeLevels_root

/-- info: 'Pi1.Complete.Core.HeapProof.treeLevels_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.treeLevels_node

/-- info: 'Pi1.Complete.Core.HeapProof.getD_placeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.getD_placeAt
