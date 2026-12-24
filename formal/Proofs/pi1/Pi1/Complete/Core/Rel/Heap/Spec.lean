-- New here: the honest prover's product heap (`Spec.Pi1.Prover.heapOf`) is made, and its tree, leaves and root are
-- the verifier's.
module

public import Pi1.Complete.Core.Rel.Heap.Leaves
public import Pi1.Complete.Core.Trace.Bus.Prints

/-!
# The honest heap

**`heapOf_spec`**: on a placed trace with its facts (`TraceFacts`) and a non-degenerate `β` (`¬ BadBeta`), the prover's
heap is made (`heapOf … = some heap`) and it satisfies `HeapFacts`:

* `2^h` positions (`h ≥ 1`), position `0` zero;
* every inner node `1 ≤ i < 2^(h-1)` is the product of its children `2i`, `2i + 1`;
* every block's leaf `i` (its position `position + i`, on the leaf level `[2^(h-1), 2^h)`) satisfies its identity
  `leaf · den = num` (`leafDen`, `leafNum`: a table row's pull and push fingerprints' products on an active row and
  `1` on a padding row, a memory cell's or an instruction's final and initial fingerprints, `1` and `1` in an unused
  block), its denominator nonzero;
* the root (position `1`) is `expectedRoot`, the state boundary's ratio `fp(final) / fp(initial)`: the leaves'
  product is the pushed tuples' fingerprints over the pulled ones', and the bus balances (`BusBalanced`).
-/

@[expose] public section

namespace Pi1.Complete.Core.HeapProof

open Finset
open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Complete.Core

/-! ## `heapOf`, unfolded -/

/-- **A block kind's leaves**, as the prover makes them (`#[]` if it makes none). -/
def leavesValues (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E) (l : Leaves) :
    Array E :=
  (leavesOf trace program weights beta (leafRows trace.shape.heap) l).getD #[]

/-- **The heap's leaf level before the tree**: every used block's leaves at its positions, `1` elsewhere. -/
def placedLeaves (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E) : Array E :=
  trace.shape.heap.blocks.foldl (placeStep (leavesValues trace program weights beta))
    (Array.replicate (2 ^ trace.shape.heap.h) 1)

theorem foldlM_place (F : Leaves → Option (Array E)) (V : Leaves → Array E) :
    ∀ (bs : List Block) (A : Array E), (∀ b ∈ bs, b.leaves ≠ .unused → F b.leaves = some (V b.leaves)) →
    bs.foldlM (fun heap (block : Block) ↦ (do
        if block.leaves = .unused then pure heap
        else
          let values ← F block.leaves
          pure ((List.range (2 ^ block.r)).foldl (fun heap i ↦ heap.set! (block.position + i) (values.getD i 0))
            heap) : Option (Array E))) A =
      some (bs.foldl (placeStep V) A)
  | [], _, _ => rfl
  | b :: bs, A, h => by
    rw [List.foldlM_cons, List.foldl_cons]
    by_cases hb : b.leaves = .unused
    · have hs : placeStep V A b = A := by simp [placeStep, hb]
      simp only [hb, ite_true, hs]
      exact foldlM_place F V bs A fun b' hb' ↦ h b' (by simp [hb'])
    · have hs : placeStep V A b = placeAt (V b.leaves) A b.position (2 ^ b.r) := by simp [placeStep, hb]
      simp only [hb, ite_false, h b (by simp) hb, hs]
      exact foldlM_place F V bs _ fun b' hb' ↦ h b' (by simp [hb'])

/-- **`heapOf`** is the tree of the placed leaves, when every used block's leaves are made. -/
theorem heapOf_eq (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E)
    (hV : ∀ b ∈ trace.shape.heap.blocks, b.leaves ≠ .unused →
      leavesOf trace program weights beta (leafRows trace.shape.heap) b.leaves =
        some (leavesValues trace program weights beta b.leaves)) :
    heapOf trace program weights beta =
      some (treeLevels trace.shape.heap.h (placedLeaves trace program weights beta)) := by
  unfold heapOf placedLeaves
  simp only [foldlM_place _ _ _ _ hV]
  rfl

theorem ofK_one : ofK (1 : K) = (1 : E) := rfl

/-! ## The used blocks -/

theorem blocksFrom_mem (base : Nat) : ∀ (used : List (Leaves × Nat)) (o : Nat), ∀ b ∈ blocksFrom base o used,
    (b.leaves, b.r) ∈ used ∧ base + o ≤ b.position ∧ b.position + 2 ^ b.r ≤ base + o + totalOf used
  | [], _, b, hb => by simp [blocksFrom] at hb
  | (l, r) :: rest, o, b, hb => by
    have ht : totalOf ((l, r) :: rest) = 2 ^ r + totalOf rest := by simp [totalOf]
    have := Nat.two_pow_pos r
    rw [ht]
    simp only [blocksFrom, List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp only [List.mem_cons, true_or, true_and]
      have := Nat.zero_le (totalOf rest)
      omega
    · obtain ⟨h1, h2, h3⟩ := blocksFrom_mem base rest (o + 2 ^ r) b hb
      have := Nat.two_pow_pos b.r
      exact ⟨List.mem_cons_of_mem _ h1, by omega, by omega⟩

/-- The heights of a valid shape: one a table. -/
theorem length_heights (s : Shape) (hv : s.validate = true) : s.heights.length = nTables := by
  unfold Shape.validate at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  simp [Shape.heights, hv.1.1.1]

/-- **The used blocks**: each its kind's size, a kind that has leaves, a table among the six. -/
theorem usedOf_mem (s : Shape) (hv : s.validate = true) :
    ∀ p ∈ usedOf s.logMemory s.logBytecode s.heights,
      p.2 = rOf s p.1 ∧ p.1 ≠ .unused ∧ ∀ t, p.1 = .table t → t < nTables := by
  intro p hp
  unfold usedOf at hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨⟨r, t⟩, hq, rfl⟩
  · exact ⟨rfl, by simp, by simp⟩
  · exact ⟨rfl, by simp, by simp⟩
  · obtain ⟨i, hi, hiq⟩ := List.mem_iff_getElem.mp hq
    rw [List.getElem_zipIdx] at hiq
    simp only [Prod.mk.injEq, zero_add] at hiq
    obtain ⟨rfl, rfl⟩ := hiq
    simp only [List.length_zipIdx] at hi
    refine ⟨?_, by simp, fun t' ht' ↦ ?_⟩
    · simp [rOf, List.getD_eq_getElem?_getD, hi]
    · cases ht'
      rw [← length_heights s hv]
      exact hi

/-! ## Products -/

/-- `∏` over `range n` as a list product. -/
theorem prod_range_eq (n : Nat) (f : Nat → E) : ∏ i ∈ range n, f i = ((List.range n).map f).prod := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, List.range_succ, List.map_append, List.prod_append]; simp

theorem prod_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → E) :
    ((l.flatMap g).map f).prod = (l.map fun x ↦ ((g x).map f).prod).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.prod_append, ih]

theorem prod_filter (l : List Nat) (p : Nat → Bool) (f : Nat → E) :
    ((l.filter p).map f).prod = (l.map fun x ↦ if p x then f x else 1).prod := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases h : p x <;> simp [h, ih]

theorem zipIdx_map_eq {α : Type} [Inhabited α] (l : List α) (g : Nat → α → E) :
    (l.zipIdx.map fun q ↦ g q.2 q.1) = (List.range l.length).map fun t ↦ g t (l.getD t default) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.length_map, List.length_zipIdx] at h1
  simp [List.getElem_zipIdx, List.getD_eq_getElem?_getD, h1]

/-- A kind's numerators' product. -/
def numProd (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E) (l : Leaves) : E :=
  ∏ i ∈ range (2 ^ rOf trace.shape l), leafNum trace program weights beta l i

/-- A kind's denominators' product. -/
def denProd (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E) (l : Leaves) : E :=
  ∏ i ∈ range (2 ^ rOf trace.shape l), leafDen trace program weights beta l i

/-- A table's numerators' (or denominators') product is its tuples' fingerprints' product on its active rows. -/
theorem prod_table (trace : Trace) (weights : Array E) (beta : E) (t : Nat) (side : Flushes → List (List Form)) :
    ∏ i ∈ range (2 ^ trace.shape.heights.getD t 0),
        (if isActive i (trace.shape.tableRows.getD t 0) (trace.shape.heights.getD t 0) then
          rowProduct trace t weights beta (side (KeccakVm.tables.getD t default).flushes) i else 1) =
      (((activeRows trace t).flatMap fun i ↦
        (side (KeccakVm.tables.getD t default).flushes).map fun tuple ↦ tupleAt tuple (rowValues trace t i)).map
          (fingerprint weights beta)).prod := by
  rw [prod_range_eq, prod_flatMap, activeRows, prod_filter]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  split
  · rw [rowProduct_eq, List.map_map]; rfl
  · rfl

/-- The tables' pushed tuples' fingerprints' product: the tables' numerators'. -/
theorem prod_tablePush (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E) :
    ((tableTuples trace (·.push)).map (fingerprint weights beta)).prod =
      ((List.range nTables).map fun t ↦ numProd trace program weights beta (.table t)).prod := by
  rw [tableTuples, prod_flatMap]
  congr 1
  exact List.map_congr_left fun t _ ↦ (prod_table trace weights beta t (·.push)).symm

/-- The tables' pulled tuples' fingerprints' product: the tables' denominators'. -/
theorem prod_tablePull (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E) :
    ((tableTuples trace (·.pull)).map (fingerprint weights beta)).prod =
      ((List.range nTables).map fun t ↦ denProd trace program weights beta (.table t)).prod := by
  rw [tableTuples, prod_flatMap]
  congr 1
  exact List.map_congr_left fun t _ ↦ (prod_table trace weights beta t (·.pull)).symm

/-- The used blocks' product of a function of their kind, kind by kind. -/
theorem prod_usedOf (trace : Trace) (hv : trace.shape.validate = true) (g : Leaves → E) :
    ((usedOf trace.shape.logMemory trace.shape.logBytecode trace.shape.heights).map (g ·.1)).prod =
      g .memory * (g .bytecode * ((List.range nTables).map fun t ↦ g (.table t)).prod) := by
  have hz : ((trace.shape.heights.zipIdx.map fun (r, t) ↦ ((.table t : Leaves), r)).map (g ·.1)) =
      (List.range nTables).map fun t ↦ g (.table t) := by
    rw [← length_heights _ hv]
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp [List.getElem_zipIdx]
  simp only [usedOf, List.cons_append, List.nil_append, List.map_cons, List.prod_cons]
  rw [hz]

/-- **The pushed tuples' product**: the numerators' and the initial state's. -/
theorem prod_pushed (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E)
    (hv : trace.shape.validate = true) :
    ((pushedTuples trace program).map (fingerprint weights beta)).prod =
      ((usedOf trace.shape.logMemory trace.shape.logBytecode trace.shape.heights).map
        (numProd trace program weights beta ·.1)).prod * fingerprint weights beta (stateTuple 1) := by
  have h1 : ((pushedTuples trace program).map (fingerprint weights beta)).prod =
      ((tableTuples trace (·.push)).map (fingerprint weights beta)).prod *
        (((List.range (2 ^ trace.shape.logMemory)).map fun i ↦ memoryTuple trace i 1).map
          (fingerprint weights beta)).prod *
        (((List.range (2 ^ trace.shape.logBytecode)).map fun i ↦ bytecodeTuple program i 1).map
          (fingerprint weights beta)).prod * fingerprint weights beta (stateTuple 1) := by
    simp only [pushedTuples, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
  have hm : (((List.range (2 ^ trace.shape.logMemory)).map fun i ↦ memoryTuple trace i 1).map
      (fingerprint weights beta)).prod = numProd trace program weights beta .memory := by
    rw [numProd, show rOf trace.shape .memory = trace.shape.logMemory from rfl, prod_range_eq, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    rw [Function.comp_apply, ← memoryPrint_eq, ofK_one]
    rfl
  have hb : (((List.range (2 ^ trace.shape.logBytecode)).map fun i ↦ bytecodeTuple program i 1).map
      (fingerprint weights beta)).prod = numProd trace program weights beta .bytecode := by
    rw [numProd, show rOf trace.shape .bytecode = trace.shape.logBytecode from rfl, prod_range_eq, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    rw [Function.comp_apply, ← bytecodePrint_eq]
    rfl
  rw [h1, hm, hb, prod_tablePush trace program, prod_usedOf trace hv]
  ring

/-- **The pulled tuples' product**: the denominators' and the final state's. -/
theorem prod_pulled (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E)
    (hv : trace.shape.validate = true) :
    ((pulledTuples trace program).map (fingerprint weights beta)).prod =
      ((usedOf trace.shape.logMemory trace.shape.logBytecode trace.shape.heights).map
        (denProd trace program weights beta ·.1)).prod *
          fingerprint weights beta (stateTuple (gpow (2 ^ trace.shape.logBytecode - 1))) := by
  have h1 : ((pulledTuples trace program).map (fingerprint weights beta)).prod =
      ((tableTuples trace (·.pull)).map (fingerprint weights beta)).prod *
        (((List.range (2 ^ trace.shape.logMemory)).map fun i ↦ memoryTuple trace i (trace.memoryCell 3 i)).map
          (fingerprint weights beta)).prod *
        (((List.range (2 ^ trace.shape.logBytecode)).map fun i ↦
          bytecodeTuple program i (trace.bytecodeFinal.getD i 0)).map (fingerprint weights beta)).prod *
        fingerprint weights beta (stateTuple (gpow (2 ^ trace.shape.logBytecode - 1))) := by
    simp only [pulledTuples, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
  have hm : (((List.range (2 ^ trace.shape.logMemory)).map fun i ↦ memoryTuple trace i (trace.memoryCell 3 i)).map
      (fingerprint weights beta)).prod = denProd trace program weights beta .memory := by
    rw [denProd, show rOf trace.shape .memory = trace.shape.logMemory from rfl, prod_range_eq, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    rw [Function.comp_apply, ← memoryPrint_eq]
    rfl
  have hb : (((List.range (2 ^ trace.shape.logBytecode)).map fun i ↦
      bytecodeTuple program i (trace.bytecodeFinal.getD i 0)).map (fingerprint weights beta)).prod =
        denProd trace program weights beta .bytecode := by
    rw [denProd, show rOf trace.shape .bytecode = trace.shape.logBytecode from rfl, prod_range_eq, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    rw [Function.comp_apply, ← bytecodePrint_eq]
    rfl
  rw [h1, hm, hb, prod_tablePull trace program, prod_usedOf trace hv]
  ring

/-! ## The heap's facts -/

/-- **The honest heap's facts** (see the module's documentation). -/
structure HeapFacts (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E)
    (heap : Array E) : Prop where
  depth : 1 ≤ trace.shape.heap.h
  size : heap.size = 2 ^ trace.shape.heap.h
  zero : heap.getD 0 0 = 0
  node : ∀ i, 1 ≤ i → i < 2 ^ (trace.shape.heap.h - 1) →
    heap.getD i 0 = heap.getD (2 * i) 0 * heap.getD (2 * i + 1) 0
  leafLevel : ∀ b ∈ trace.shape.heap.blocks,
    2 ^ (trace.shape.heap.h - 1) ≤ b.position ∧ b.position + 2 ^ b.r ≤ 2 ^ trace.shape.heap.h
  leaf : ∀ b ∈ trace.shape.heap.blocks, ∀ i < 2 ^ b.r,
    heap.getD (b.position + i) 0 * leafDen trace program weights beta b.leaves i =
      leafNum trace program weights beta b.leaves i
  den_ne : ∀ b ∈ trace.shape.heap.blocks, ∀ i < 2 ^ b.r, leafDen trace program weights beta b.leaves i ≠ 0
  root : heap.getD 1 0 = expectedRoot weights beta trace.shape.logBytecode

theorem fp_ne_of_not_bad {trace : Trace} {program : Spec.KeccakVm.Program} {alphas : List E} {beta : E}
    (hb : ¬ BadBeta trace program alphas beta) {u : List E} (hu : u ∈ stateTuple 1 :: pulledTuples trace program) :
    fingerprint (eqTableE alphas) beta u ≠ 0 := fun h0 ↦ hb ⟨u, hu, h0⟩

/-- **The honest heap is made and right** off a degenerate `β`. -/
theorem heapOf_spec (trace : Trace) (program : Spec.KeccakVm.Program) (publicInput : Bytes)
    (hF : TraceFacts trace program publicInput) (alphas : List E) (beta : E)
    (hb : ¬ BadBeta trace program alphas beta) :
    ∃ heap, heapOf trace program (eqTableE alphas) beta = some heap ∧
      HeapFacts trace program (eqTableE alphas) beta heap := by
  set weights := eqTableE alphas
  set s := trace.shape
  have hv := hF.valid
  have hU := usedOf_mem s hv
  have hS : ∀ p ∈ heapSorted s, p.2 = rOf s p.1 ∧ p.1 ≠ .unused ∧ ∀ t, p.1 = .table t → t < nTables :=
    fun p hp ↦ hU p ((sortedOf_perm _ _ _).subset hp)
  -- The leaves of every used kind.
  have hL : ∀ l : Leaves, l ≠ .unused → (∀ t, l = .table t → t < nTables) →
      leavesOf trace program weights beta (leafRows s.heap) l = some (leavesValues trace program weights beta l) ∧
      ∀ i < 2 ^ rOf s l, (leavesValues trace program weights beta l).getD i 0 *
        leafDen trace program weights beta l i = leafNum trace program weights beta l i := by
    intro l hl ht
    obtain ⟨V, hV, -, hVi⟩ := leavesOf_spec trace program weights beta (leafRows s.heap) l hl
      (leafDen_ne trace program alphas beta hb l ht)
    have : leavesValues trace program weights beta l = V := by
      show (leavesOf trace program weights beta (leafRows s.heap) l).getD #[] = V
      rw [hV]; rfl
    rw [this]
    exact ⟨hV, hVi⟩
  -- The layout.
  have hHe := heap_eq s
  set base := heapBase s
  set total := heapTotal s
  have htb : total ≤ base := heapTotal_le s
  have hh : s.heap.h = log2Ceil total + 1 := by rw [hHe]
  have hblocks : s.heap.blocks = blocksFrom base 0 (heapSorted s) ++ unusedBlocks base (base + 1) total := by
    rw [hHe]
  have hpow1 : 2 ^ (s.heap.h - 1) = base := by rw [hh, Nat.add_sub_cancel]; rfl
  have hpow : 2 ^ s.heap.h = 2 * base := by rw [hh, pow_succ, mul_comm]; rfl
  have hdepth : 1 ≤ s.heap.h := by rw [hh]; omega
  have hused : ∀ b ∈ s.heap.blocks, b.leaves ≠ .unused → b ∈ blocksFrom base 0 (heapSorted s) := by
    intro b hb' hu
    rw [hblocks, List.mem_append] at hb'
    rcases hb' with h | h
    · exact h
    · exact absurd (unusedBlocks_mem base _ _ b h).1 hu
  have hmade : ∀ b ∈ s.heap.blocks, b.leaves ≠ .unused →
      leavesOf trace program weights beta (leafRows s.heap) b.leaves =
        some (leavesValues trace program weights beta b.leaves) := by
    intro b hb' hu
    obtain ⟨hm, -, -⟩ := blocksFrom_mem base (heapSorted s) 0 b (hused b hb' hu)
    exact (hL b.leaves hu (hS _ hm).2.2).1
  -- The placed leaves.
  set V := leavesValues trace program weights beta
  set A : Array E := Array.replicate (2 ^ s.heap.h) 1
  have hplaced : placedLeaves trace program weights beta = (blocksFrom base 0 (heapSorted s)).foldl (placeStep V) A := by
    unfold placedLeaves
    rw [hblocks, List.foldl_append, fold_unused V _ _ fun b hb' ↦ (unusedBlocks_mem base _ _ b hb').1]
  have hAs : A.size = 2 ^ s.heap.h := by simp [A]
  have hfit : base + 0 + totalOf (heapSorted s) ≤ A.size := by rw [hAs, hpow]; change base + 0 + total ≤ _; omega
  have hPs : (placedLeaves trace program weights beta).size = 2 ^ s.heap.h := by rw [hplaced, size_fold, hAs]
  have hnu : ∀ p ∈ heapSorted s, p.1 ≠ .unused := fun p hp ↦ (hS p hp).2.1
  refine ⟨_, heapOf_eq trace program weights beta hmade, ?_⟩
  obtain ⟨hTs, hT0, -⟩ := treeLevels_getD s.heap.h hdepth _ hPs
  -- Every block on the leaf level, every block's leaves.
  have hlevel : ∀ b ∈ s.heap.blocks, base ≤ b.position ∧ b.position + 2 ^ b.r ≤ 2 * base := by
    intro b hb'
    rw [hblocks, List.mem_append] at hb'
    rcases hb' with h | h
    · obtain ⟨-, h1, h2⟩ := blocksFrom_mem base (heapSorted s) 0 b h
      change b.position + 2 ^ b.r ≤ base + 0 + total at h2
      omega
    · obtain ⟨-, h1, h2⟩ := unusedBlocks_mem base _ _ b h
      omega
  have hden : ∀ b ∈ s.heap.blocks, ∀ i < 2 ^ b.r, leafDen trace program weights beta b.leaves i ≠ 0 := by
    intro b hb' i hi
    by_cases hu : b.leaves = .unused
    · rw [hu]; exact one_ne_zero
    · obtain ⟨hm, -, -⟩ := blocksFrom_mem base (heapSorted s) 0 b (hused b hb' hu)
      obtain ⟨hr, -, ht⟩ := hS _ hm
      have hr' : b.r = rOf trace.shape b.leaves := hr
      exact leafDen_ne trace program alphas beta hb b.leaves ht i (hr' ▸ hi)
  refine ⟨hdepth, hTs, hT0, fun i h1 h2 ↦ treeLevels_node _ hdepth _ hPs h1 h2,
    fun b hb' ↦ by rw [hpow1, hpow]; exact hlevel b hb', fun b hb' i hi ↦ ?_, hden, ?_⟩
  · -- A block's leaf.
    obtain ⟨hl1, hl2⟩ := hlevel b hb'
    rw [treeLevels_leaf _ hdepth _ hPs (by rw [hpow1]; omega) (by rw [hpow]; omega)]
    by_cases hu : b.leaves = .unused
    · rw [hu, hplaced]
      simp only [leafDen, leafNum, mul_one]
      have hbu : b ∈ unusedBlocks base (base + 1) total := by
        rw [hblocks, List.mem_append] at hb'
        rcases hb' with h | h
        · exact absurd ((hS _ (blocksFrom_mem base _ 0 b h).1).2.1) (by simpa using hu)
        · exact h
      have := (unusedBlocks_mem base _ _ b hbu).2.1
      rw [fold_high V base (heapSorted s) 0 A _ (by change base + 0 + total ≤ _; omega)]
      exact getD_replicate _ _ _ (by rw [hpow]; omega)
    · have hbu := hused b hb' hu
      obtain ⟨hm, -, -⟩ := blocksFrom_mem base (heapSorted s) 0 b hbu
      obtain ⟨hr, -, ht⟩ := hS _ hm
      have hr' : b.r = rOf trace.shape b.leaves := hr
      rw [hplaced, fold_inBlock V base _ 0 A hnu hfit b hbu i hi]
      exact (hL b.leaves hu ht).2 i (hr' ▸ hi)
  · -- The root.
    rw [treeLevels_root _ hdepth _ hPs, hpow1, hpow, ← prod_Ico_consecutive _ (Nat.le_add_right base total)
      (by omega)]
    have hrest : ∏ x ∈ Ico (base + total) (2 * base), (placedLeaves trace program weights beta).getD x 0 = 1 := by
      refine prod_eq_one fun x hx ↦ ?_
      rw [mem_Ico] at hx
      rw [hplaced, fold_high V base (heapSorted s) 0 A _ (by change base + 0 + total ≤ _; omega)]
      exact getD_replicate _ _ _ (by rw [hpow]; omega)
    rw [hrest, mul_one, hplaced]
    have hprod := fold_prod V base (heapSorted s) 0 A hnu hfit
    simp only [Nat.add_zero] at hprod
    change ∏ x ∈ Ico base (base + totalOf (heapSorted s)), _ = _
    rw [hprod]
    -- The sorted blocks' product is the used blocks' product.
    have hperm := (sortedOf_perm s.logMemory s.logBytecode s.heights).map
      fun p ↦ ∏ i ∈ range (2 ^ p.2), (V p.1).getD i 0
    rw [show heapSorted s = sortedOf s.logMemory s.logBytecode s.heights from rfl, hperm.prod_eq]
    set used := usedOf s.logMemory s.logBytecode s.heights
    -- Each used kind: its leaves times its denominators is its numerators.
    have hkind : ∀ p ∈ used, (∏ i ∈ range (2 ^ p.2), (V p.1).getD i 0) * denProd trace program weights beta p.1 =
        numProd trace program weights beta p.1 := by
      intro p hp
      obtain ⟨hr, hu, ht⟩ := hU p hp
      rw [numProd, denProd, ← hr, ← prod_mul_distrib]
      refine prod_congr rfl fun i hi ↦ ?_
      rw [mem_range] at hi
      exact (hL p.1 hu ht).2 i (by rwa [← hr])
    have hNum : (used.map fun p ↦ ∏ i ∈ range (2 ^ p.2), (V p.1).getD i 0).prod *
        (used.map (denProd trace program weights beta ·.1)).prod =
          (used.map (numProd trace program weights beta ·.1)).prod := by
      rw [← List.prod_map_mul]
      congr 1
      exact List.map_congr_left hkind
    have hDen : (used.map (denProd trace program weights beta ·.1)).prod ≠ 0 := by
      refine prod_ne_zero_of_mem fun x hx ↦ ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hr, hu, ht⟩ := hU p hp
      exact prod_ne_zero_iff.mpr fun i hi ↦
        leafDen_ne trace program alphas beta hb p.1 ht i (mem_range.mp hi)
    have hbus := hF.bus.prod_eq weights beta
    rw [prod_pushed trace program weights beta hv, prod_pulled trace program weights beta hv] at hbus
    have hs1 : fingerprint weights beta (stateTuple 1) ≠ 0 := fp_ne_of_not_bad hb (List.mem_cons_self ..)
    unfold expectedRoot
    rw [statePrint_eq, statePrint_eq, eq_mul_inv_iff_mul_eq₀ hs1]
    apply mul_left_cancel₀ hDen
    rw [← mul_assoc, mul_comm (used.map (denProd trace program weights beta ·.1)).prod, hNum, hbus]

/-- **`c2Of`'s root check passes** on the honest heap off a degenerate `β`. -/
theorem heapOf_check (trace : Trace) (program : Spec.KeccakVm.Program) (publicInput : Bytes)
    (hF : TraceFacts trace program publicInput) (alphas : List E) (beta : E)
    (hb : ¬ BadBeta trace program alphas beta) :
    ∃ heap, heapOf trace program (eqTableE alphas) beta = some heap ∧
      (heap.getD 1 0 == expectedRoot (eqTableE alphas) beta trace.shape.logBytecode) = true ∧
      HeapFacts trace program (eqTableE alphas) beta heap := by
  obtain ⟨heap, h1, h2⟩ := heapOf_spec trace program publicInput hF alphas beta hb
  exact ⟨heap, h1, by rw [h2.root]; exact beq_self_eq_true _, h2⟩

end Pi1.Complete.Core.HeapProof

end

/-- info: 'Pi1.Complete.Core.HeapProof.heapOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.heapOf_spec

/-- info: 'Pi1.Complete.Core.HeapProof.heapOf_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.heapOf_check
