module

public import Spec.Verifier.Layout

/-! # The stacked offsets in closed form

`stackOffsets` sorts the blocks by size, largest first and ties by index, and lays them end to end. Block `i` thus
starts at the sum of the sizes of the blocks that come before it in that order (`stackOffsets_offset`). This offset is
a multiple of the block's size (`blockOffset_aligned`) and the block ends inside the stack (`blockOffset_fits`). In
groups of equal blocks, block `j` of a group starts at the group's offset plus `j` blocks (`stackOffsets_group`). The
log-size of the stack is the bit length of `total - 1` (`stackOffsets_log`). A bus side is such a stack
(`busLayout_closed`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Protocol.KeccakHash
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Parameters (keccakRC keccakRho keccakPi)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (BusBlock Placement busBlocks busLayout stackOffsets tables)

/-- The sum of the sizes `2 ^ sizes[j]` of the blocks that come before a block of log-size `size` and index `index`.
These are the larger blocks and the blocks of the same size with a smaller index. -/
def offsetAt (sizes : List Nat) (size index : Nat) : Nat :=
  (((List.range sizes.length).filter fun j =>
    decide (size < sizes.getD j 0) || (decide (sizes.getD j 0 = size) && decide (j < index))).map
      fun j => 2 ^ sizes.getD j 0).sum

/-- The offset of block `i` on the stack. -/
def blockOffset (sizes : List Nat) (i : Nat) : Nat := offsetAt sizes (sizes.getD i 0) i

private def order (sizes : List Nat) : List Nat :=
  (List.range sizes.length).mergeSort fun i j =>
    decide (sizes.getD j 0 < sizes.getD i 0) || (decide (sizes.getD i 0 = sizes.getD j 0) && decide (i ≤ j))

private def place (sizes : List Nat) (acc : List Nat × Nat) (i : Nat) : List Nat × Nat :=
  (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0)

private theorem stackOffsets_fold (sizes : List Nat) : stackOffsets sizes =
    (((order sizes).foldl (place sizes) (List.replicate sizes.length 0, 0)).1,
      log2Ceil ((order sizes).foldl (place sizes) (List.replicate sizes.length 0, 0)).2) := rfl

private theorem place_total (sizes l : List Nat) (acc : List Nat × Nat) :
    (l.foldl (place sizes) acc).2 = acc.2 + (l.map fun j => 2 ^ sizes.getD j 0).sum ∧
      (l.foldl (place sizes) acc).1.length = acc.1.length := by
  induction l generalizing acc with
  | nil => simp
  | cons j l ih =>
    obtain ⟨total, length⟩ := ih (place sizes acc j)
    rw [List.foldl_cons, total, length]
    refine ⟨?_, List.length_set⟩
    change acc.2 + 2 ^ sizes.getD j 0 + _ = _
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem place_keep (sizes l : List Nat) (acc : List Nat × Nat) (i : Nat) (out : i ∉ l) :
    (l.foldl (place sizes) acc).1.getD i 0 = acc.1.getD i 0 := by
  induction l generalizing acc with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at out
    simp only [List.foldl_cons]
    rw [ih _ out.2]
    simp only [place, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm out.1)]

private theorem order_sorted (sizes : List Nat) :
    (order sizes).Pairwise fun i j =>
      decide (sizes.getD j 0 < sizes.getD i 0) || (decide (sizes.getD i 0 = sizes.getD j 0) && decide (i ≤ j)) := by
  apply List.pairwise_mergeSort
  · intro a b c
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · intro a b
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

private theorem range_weights (sizes : List Nat) :
    (List.range sizes.length).map (fun j => 2 ^ sizes.getD j 0) = sizes.map (2 ^ ·) := by
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp at h₁
  simp [List.getD_eq_getElem?_getD, h₁]

private theorem order_total (sizes : List Nat) :
    ((order sizes).map fun j => 2 ^ sizes.getD j 0).sum = (sizes.map (2 ^ ·)).sum := by
  unfold order
  rw [((List.mergeSort_perm _ _).map _).sum_nat, range_weights]

/-- Block `i` starts at the sum of the sizes of the blocks before it. -/
theorem stackOffsets_offset (sizes : List Nat) (i : Nat) (hi : i < sizes.length) :
    (stackOffsets sizes).1.getD i 0 = blockOffset sizes i := by
  have mem : i ∈ order sizes := List.mem_mergeSort.mpr (List.mem_range.mpr hi)
  obtain ⟨pre, post, split⟩ := List.append_of_mem mem
  have nodup : (order sizes).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr List.nodup_range
  have sorted := order_sorted sizes
  rw [split] at nodup sorted
  rw [List.nodup_append] at nodup
  obtain ⟨preNodup, postNodup, disjoint⟩ := nodup
  rw [List.pairwise_append] at sorted
  obtain ⟨-, postSorted, cross⟩ := sorted
  have notPre : i ∉ pre := fun h => disjoint i h i List.mem_cons_self rfl
  have notPost : i ∉ post := (List.nodup_cons.mp postNodup).1
  -- The fold sets `i` once, to the sum over `pre`, and `post` keeps it.
  have value : (stackOffsets sizes).1.getD i 0 = (pre.map fun j => 2 ^ sizes.getD j 0).sum := by
    rw [stackOffsets_fold, split, List.foldl_append, List.foldl_cons, place_keep _ _ _ _ notPost]
    obtain ⟨total, length⟩ := place_total sizes pre (List.replicate sizes.length 0, 0)
    have inside : i < (pre.foldl (place sizes) (List.replicate sizes.length 0, 0)).1.length := by
      simpa [length] using hi
    simp only [place, total, List.getD_eq_getElem?_getD, List.getElem?_set_self inside, Option.getD_some,
      Nat.zero_add]
  rw [value, blockOffset, offsetAt]
  apply List.Perm.sum_nat
  apply List.Perm.map
  rw [List.perm_ext_iff_of_nodup preNodup (List.nodup_range.sublist List.filter_sublist)]
  intro j
  simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have before := cross j h i List.mem_cons_self
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at before
    have range : j < sizes.length := by
      have : j ∈ order sizes := split ▸ List.mem_append_left _ h
      simpa [order] using this
    have ne : j ≠ i := fun e => notPre (e ▸ h)
    omega
  · rintro ⟨range, before⟩
    have : j ∈ order sizes := List.mem_mergeSort.mpr (List.mem_range.mpr range)
    rw [split, List.mem_append, List.mem_cons] at this
    rcases this with h | rfl | h
    · exact h
    · omega
    · have after := (List.pairwise_cons.mp postSorted).1 j h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at after
      omega

private theorem offsetAt_cons (first : Nat) (sizes : List Nat) (size index : Nat) :
    offsetAt (first :: sizes) size index =
      (if size < first ∨ (first = size ∧ 0 < index) then 2 ^ first else 0) + offsetAt sizes size (index - 1) := by
  simp only [offsetAt, List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
    List.getD_cons_zero, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have shift : ((fun j => decide (size < (first :: sizes).getD j 0) ||
      decide ((first :: sizes).getD j 0 = size) && decide (j < index)) ∘ Nat.succ) =
        fun j => decide (size < sizes.getD j 0) || decide (sizes.getD j 0 = size) && decide (j < index - 1) := by
    funext j
    simp only [Function.comp_apply, List.getD_cons_succ]
    congr 2
    exact decide_eq_decide.mpr (by omega)
  rw [shift]
  split <;> simp [List.map_map, Function.comp_def]

/-- The blocks of `left ++ right` before a block are those of `left` and those of `right` with the index moved. -/
theorem offsetAt_append (left right : List Nat) (size index : Nat) :
    offsetAt (left ++ right) size index = offsetAt left size index + offsetAt right size (index - left.length) := by
  induction left generalizing index with
  | nil => simp [offsetAt]
  | cons first left ih =>
    rw [List.cons_append, offsetAt_cons, offsetAt_cons, ih, List.length_cons, Nat.add_assoc,
      show index - (left.length + 1) = index - 1 - left.length by omega]

/-- In a run of `count` blocks of log-size `first`, all come before a smaller block, as many as the index come
before a block of the same size, and none come before a larger block. -/
theorem offsetAt_replicate (count first size index : Nat) :
    offsetAt (List.replicate count first) size index =
      (if size < first then count else if first = size then min count index else 0) * 2 ^ first := by
  induction count generalizing index with
  | zero => simp [offsetAt]
  | succ count ih =>
    rw [List.replicate_succ, offsetAt_cons, ih]
    by_cases larger : size < first
    · simp only [larger, true_or, ite_true]
      rw [Nat.succ_mul, Nat.add_comm]
    · by_cases same : first = size
      · subst same
        by_cases positive : 0 < index
        · simp only [Nat.lt_irrefl, positive, true_and, or_true, ite_true, ite_false]
          rw [show min (count + 1) index = min count (index - 1) + 1 by omega, Nat.succ_mul, Nat.add_comm]
        · simp only [Nat.lt_irrefl, positive, and_false, or_false, ite_true, ite_false]
          rw [show min (count + 1) index = 0 by omega, show min count (index - 1) = 0 by omega, Nat.zero_add]
      · simp [larger, same]

/-- The blocks of `groups`, where group `(count, size)` is a run of `count` blocks of log-size `size`. -/
def groupSizes (groups : List (Nat × Nat)) : List Nat :=
  groups.flatMap fun group => List.replicate group.1 group.2

/-- The index of the first block of group `g`. -/
def groupStart (groups : List (Nat × Nat)) (g : Nat) : Nat :=
  ((groups.take g).map Prod.fst).sum

/-- The offset of group `g` on the stack. It is the sum of the sizes of the groups before it, which are the larger
groups and the groups of the same size with a smaller index. -/
def groupOffset (groups : List (Nat × Nat)) (g : Nat) : Nat :=
  (((List.range groups.length).filter fun h =>
    decide ((groups.getD g (0, 0)).2 < (groups.getD h (0, 0)).2) ||
      (decide ((groups.getD h (0, 0)).2 = (groups.getD g (0, 0)).2) && decide (h < g))).map
        fun h => (groups.getD h (0, 0)).1 * 2 ^ (groups.getD h (0, 0)).2).sum

private theorem sum_filter_map (l : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [h, ih]

private theorem sum_range_succ (n : Nat) (f : Nat → Nat) :
    ((List.range (n + 1)).map f).sum = f 0 + ((List.range n).map fun h => f (h + 1)).sum := by
  rw [List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

private theorem sum_add (l : List Nat) (f g : Nat → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_single (n g c : Nat) :
    ((List.range n).map fun h => if h = g then c else 0).sum = if g < n then c else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases below : g < n
    · simp [below, Nat.lt_succ_of_lt below, Nat.ne_of_gt below]
    · by_cases at_n : g = n
      · subst at_n; simp
      · simp [below, show ¬g < n + 1 by omega, Ne.symm at_n]

private theorem groupStart_cons (first : Nat × Nat) (groups : List (Nat × Nat)) (g : Nat) :
    groupStart (first :: groups) (g + 1) = first.1 + groupStart groups g := by
  simp [groupStart]

private theorem groupStart_mono (groups : List (Nat × Nat)) (h g : Nat) (before : h < g) :
    groupStart groups h + (groups.getD h (0, 0)).1 ≤ groupStart groups g := by
  induction groups generalizing h g with
  | nil => simp [groupStart]
  | cons first groups ih =>
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [groupStart_cons]
    cases h with
    | zero => simp [groupStart]
    | succ h =>
      rw [groupStart_cons]
      have := ih h g (by omega)
      simp only [List.getD_cons_succ] at this ⊢
      omega

private theorem offsetAt_groups (groups : List (Nat × Nat)) (size index : Nat) :
    offsetAt (groupSizes groups) size index = ((List.range groups.length).map fun h =>
      offsetAt (List.replicate (groups.getD h (0, 0)).1 (groups.getD h (0, 0)).2) size
        (index - groupStart groups h)).sum := by
  induction groups generalizing index with
  | nil => simp [groupSizes, offsetAt]
  | cons first groups ih =>
    have split : groupSizes (first :: groups) = List.replicate first.1 first.2 ++ groupSizes groups := by
      simp [groupSizes]
    rw [split, offsetAt_append, ih, List.length_replicate, List.length_cons, sum_range_succ]
    simp only [List.getD_cons_zero, List.getD_cons_succ, groupStart_cons, Nat.sub_add_eq]
    simp [groupStart]

/-- Block `j` of group `g` starts at the offset of its group plus `j` blocks of the group's size. -/
theorem offsetAt_group (groups : List (Nat × Nat)) (g j : Nat) (hg : g < groups.length)
    (hj : j < (groups.getD g (0, 0)).1) :
    offsetAt (groupSizes groups) (groups.getD g (0, 0)).2 (groupStart groups g + j) =
      groupOffset groups g + j * 2 ^ (groups.getD g (0, 0)).2 := by
  let size := (groups.getD g (0, 0)).2
  have each : ∀ h ∈ List.range groups.length,
      offsetAt (List.replicate (groups.getD h (0, 0)).1 (groups.getD h (0, 0)).2) size
        (groupStart groups g + j - groupStart groups h) =
      (if decide (size < (groups.getD h (0, 0)).2) ||
          (decide ((groups.getD h (0, 0)).2 = size) && decide (h < g)) then
        (groups.getD h (0, 0)).1 * 2 ^ (groups.getD h (0, 0)).2 else 0) +
      (if h = g then j * 2 ^ size else 0) := by
    intro h _
    rw [offsetAt_replicate]
    rcases Nat.lt_trichotomy h g with lt | rfl | gt
    · have := groupStart_mono groups h g lt
      generalize (groups.getD h (0, 0)).1 = n at this ⊢
      generalize (groups.getD h (0, 0)).2 = height
      rw [show min n (groupStart groups g + j - groupStart groups h) = n by omega]
      by_cases larger : size < height <;> by_cases same : height = size <;> simp [larger, same, lt, Nat.ne_of_lt lt]
    · rw [Nat.add_sub_cancel_left, Nat.min_eq_right (Nat.le_of_lt hj)]
      simp [size]
    · have := groupStart_mono groups g h gt
      rw [show groupStart groups g + j - groupStart groups h = 0 by omega]
      generalize (groups.getD h (0, 0)).1 = n
      generalize (groups.getD h (0, 0)).2 = height
      by_cases larger : size < height <;> simp [larger, Nat.ne_of_gt gt, show ¬h < g by omega]
  rw [offsetAt_groups, List.map_congr_left each, sum_add, sum_single, ite_eq_left_of_eq_true _ _ (eq_true hg),
    groupOffset, sum_filter_map]

private theorem le_sum_of_mem (l : List Nat) (x : Nat) (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact Nat.le_trans (ih h) (by simp)

private theorem dvd_sum_of (d : Nat) (l : List Nat) (h : ∀ x ∈ l, d ∣ x) : d ∣ l.sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.sum_cons]
    exact Nat.dvd_add (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Block `i` starts at a multiple of its own size. -/
theorem blockOffset_aligned (sizes : List Nat) (i : Nat) : 2 ^ sizes.getD i 0 ∣ blockOffset sizes i := by
  apply dvd_sum_of
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  simp only [List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
  exact Nat.pow_dvd_pow 2 (by omega)

/-- Block `i` ends inside the total of the blocks. -/
theorem blockOffset_fits (sizes : List Nat) (i : Nat) (hi : i < sizes.length) :
    blockOffset sizes i + 2 ^ sizes.getD i 0 ≤ (sizes.map (2 ^ ·)).sum := by
  let before := fun j => decide (sizes.getD i 0 < sizes.getD j 0) ||
    (decide (sizes.getD j 0 = sizes.getD i 0) && decide (j < i))
  let weight := fun j => 2 ^ sizes.getD j 0
  have split := ((List.filter_append_perm before (List.range sizes.length)).map weight).sum_nat
  rw [List.map_append, List.sum_append, range_weights] at split
  have rest : weight i ≤ (((List.range sizes.length).filter fun j => !before j).map weight).sum := by
    apply le_sum_of_mem
    apply List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp [before]⟩, rfl⟩
  change (((List.range sizes.length).filter before).map weight).sum + weight i ≤ _
  omega

private theorem le_two_pow_bitLength (v : Nat) : v + 1 ≤ 2 ^ bitLength v := by
  unfold bitLength
  split
  · omega
  · exact Nat.lt_log2_self

/-- The stack's log-size is the bit length of `total - 1`, and the total fits in the stack. -/
theorem stackOffsets_log (sizes : List Nat) :
    (stackOffsets sizes).2 = bitLength ((sizes.map (2 ^ ·)).sum - 1) ∧
      (sizes.map (2 ^ ·)).sum ≤ 2 ^ (stackOffsets sizes).2 := by
  have total : (stackOffsets sizes).2 = bitLength ((sizes.map (2 ^ ·)).sum - 1) := by
    rw [stackOffsets_fold, (place_total _ _ _).1, order_total, Nat.zero_add]
    rfl
  refine ⟨total, ?_⟩
  have := le_two_pow_bitLength ((sizes.map (2 ^ ·)).sum - 1)
  rw [total]
  omega

private theorem stackOffsets_length (sizes : List Nat) : (stackOffsets sizes).1.length = sizes.length := by
  rw [stackOffsets_fold, (place_total _ _ _).2, List.length_replicate]

/-- The offsets are the closed form of each block. -/
theorem stackOffsets_getElem? (sizes : List Nat) (i : Nat) (hi : i < sizes.length) :
    (stackOffsets sizes).1[i]? = some (blockOffset sizes i) := by
  rw [← stackOffsets_offset sizes i hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [stackOffsets_length]; exact hi), Option.getD_some]

/-- Block `j` of group `g` is block `groupStart groups g + j` of the stack, of the group's size. -/
theorem groupSizes_block (groups : List (Nat × Nat)) (g j : Nat) (hg : g < groups.length)
    (hj : j < (groups.getD g (0, 0)).1) :
    groupStart groups g + j < (groupSizes groups).length ∧
      (groupSizes groups).getD (groupStart groups g + j) 0 = (groups.getD g (0, 0)).2 := by
  induction groups generalizing g with
  | nil => simp at hg
  | cons first groups ih =>
    have split : groupSizes (first :: groups) = List.replicate first.1 first.2 ++ groupSizes groups := by
      simp [groupSizes]
    rw [split]
    cases g with
    | zero =>
      simp only [List.getD_cons_zero] at hj ⊢
      have left : j < (List.replicate first.1 first.2).length := by simpa using hj
      simp only [groupStart, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.length_append,
        List.getD_eq_getElem?_getD, List.getElem?_append_left left, List.getElem?_replicate, hj, ite_true,
        Option.getD_some]
      exact ⟨Nat.lt_of_lt_of_le left (Nat.le_add_right _ _), trivial⟩
    | succ g =>
      simp only [List.getD_cons_succ, List.length_cons] at hj hg ⊢
      obtain ⟨inside, value⟩ := ih g (by omega) hj
      rw [groupStart_cons, List.length_append, List.length_replicate, List.getD_eq_getElem?_getD,
        Nat.add_assoc, List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left,
        ← List.getD_eq_getElem?_getD, value]
      exact ⟨by omega, rfl⟩

/-- Block `j` of group `g` starts at the offset of its group plus `j` blocks of the group's size. -/
theorem stackOffsets_group (groups : List (Nat × Nat)) (g j : Nat) (hg : g < groups.length)
    (hj : j < (groups.getD g (0, 0)).1) :
    (stackOffsets (groupSizes groups)).1.getD (groupStart groups g + j) 0 =
      groupOffset groups g + j * 2 ^ (groups.getD g (0, 0)).2 := by
  obtain ⟨inside, value⟩ := groupSizes_block groups g j hg hj
  rw [stackOffsets_offset _ _ inside, blockOffset, value, offsetAt_group groups g j hg hj]

/-- A bus side's placements are its blocks, the framework blocks then the table blocks, each at its closed-form
offset, and its depth is the bit length of its total minus one. -/
theorem busLayout_closed (framework : List Nat) (blocks : List BusBlock) :
    let sizes := framework ++ blocks.map (·.logRows)
    (busLayout framework blocks).framework.length = framework.length ∧
    (busLayout framework blocks).framework ++ (busLayout framework blocks).tables =
      (List.range sizes.length).map (fun i => ({ variableCount := sizes.getD i 0, index := blockOffset sizes i } :
        Placement)) ∧
    (busLayout framework blocks).depth = bitLength ((sizes.map (2 ^ ·)).sum - 1) := by
  intro sizes
  have length := stackOffsets_length sizes
  refine ⟨?_, ?_, (stackOffsets_log sizes).1⟩
  · simp [busLayout, sizes, length]
  · simp only [busLayout, List.take_append_drop]
    apply List.ext_getElem (by simp [sizes, length])
    intro i h₁ h₂
    simp only [List.length_map, List.length_range] at h₂
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    have offset := stackOffsets_getElem? sizes i h₂
    rw [List.getElem?_eq_getElem (by rw [length]; exact h₂)] at offset
    rw [Option.some_inj.mp offset, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

/-- Each placement of a bus side is aligned to its size and lies inside the side's cube. -/
theorem busLayout_aligned (framework : List Nat) (blocks : List BusBlock) (p : Placement)
    (member : p ∈ (busLayout framework blocks).framework ++ (busLayout framework blocks).tables) :
    2 ^ p.variableCount ∣ p.index ∧ p.index + 2 ^ p.variableCount ≤ 2 ^ (busLayout framework blocks).depth := by
  have all := (busLayout_closed framework blocks).2.1
  rw [all] at member
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  refine ⟨blockOffset_aligned _ _, ?_⟩
  have total := (stackOffsets_log (framework ++ blocks.map (·.logRows))).2
  exact Nat.le_trans (blockOffset_fits _ _ (List.mem_range.mp hi)) total

private theorem zip_heights {α β : Type} (f : α → Nat → List β) (ts : List α) (hs ns : List Nat)
    (hn : hs.length ≤ ns.length) :
    (ts.zip (hs.zip ns)).flatMap (fun x => f x.1 x.2.1) = (ts.zip hs).flatMap fun x => f x.1 x.2 := by
  induction ts generalizing hs ns with
  | nil => rfl
  | cons t ts ih =>
    cases hs with
    | nil => rfl
    | cons h hs =>
      cases ns with
      | nil => simp at hn
      | cons n ns => simp [ih hs ns (by simpa using hn)]

/-- The table blocks of the three bus sides are groups of each table's pushes, pulls and count columns at its
height. -/
theorem busBlocks_groups (heights rows : List Nat) (hn : heights.length ≤ rows.length) :
    (busBlocks heights rows).1.map (·.logRows) =
        groupSizes ((tables.zip heights).map fun x => (x.1.flushes.push.length, x.2)) ∧
      (busBlocks heights rows).2.1.map (·.logRows) =
        groupSizes ((tables.zip heights).map fun x => (x.1.flushes.pull.length, x.2)) ∧
      (busBlocks heights rows).2.2.map (·.logRows) =
        groupSizes ((tables.zip heights).map fun x => (x.1.countColumns.length, x.2)) := by
  simp only [busBlocks, groupSizes, List.map_flatMap, List.map_map, Function.comp_def, List.map_const',
    List.flatMap_map]
  exact ⟨zip_heights (fun t h => List.replicate t.flushes.push.length h) tables heights rows hn,
    zip_heights (fun t h => List.replicate t.flushes.pull.length h) tables heights rows hn,
    zip_heights (fun t h => List.replicate t.countColumns.length h) tables heights rows hn⟩

end VerifierCircuit.Proof
