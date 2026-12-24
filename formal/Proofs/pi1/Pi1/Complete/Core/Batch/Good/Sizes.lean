-- New here: the prover's three stacks have their layouts' sizes.
module

public import Pi1.Complete.Core.Batch.Weights
public import Pi1.Complete.TraceShape
public import Pi1.Sound.Link.Shapes

/-!
# The prover's stacks have their layouts' sizes

`batch_sync` and `batchEnd_honest` (and `finish_of_reads`) take each stack of `2^vars` words, `vars` its
layout's at π1's layouts (`layoutsOf`). The prover's stacks (`proverStacks`: `C1`'s and the setup's committed words,
`C2`'s from `c2Of`) are so at a deployment in scope (**`proverStacks_size`**):

* π1's layouts depend on a shape's memory and bytecode sizes and heights only (`layoutsOf_congr`), which the placed
  trace keeps (`Pi1.Complete.traceOf_shape`);
* `c2Of`'s `C2` has the verifier's constraint chunks and leaf chunks (`c2Of_spec`, the leaf counts at the reference
  shapes' heaps: `leafChunks_shapes`), its words `2^vars` of its layout.
-/

@[expose] public section

namespace Pi1.Complete.Good

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Ids Pi1.Sound.Code

/-- **The prover's stacks** (`proveWith`'s `stacks`): `C1`'s and the setup's committed words, `C2`'s words. -/
def proverStacks {s1 sf : LeanPcs.Shape} (c1 : LeanPcs.Prover.Committed s1) (f : LeanPcs.Prover.Committed sf)
    (c2 : C2Data) : Commitment → Array K
  | .c1 => c1.words.toArray
  | .c2 => c2.words
  | .setup => f.words.toArray

/-! ## The layouts depend on the sizes and heights only -/

/-- The heap depends only on the memory and bytecode sizes and the heights. -/
theorem heap_congr {s s' : Shape} (h1 : s.logMemory = s'.logMemory) (h2 : s.logBytecode = s'.logBytecode)
    (h3 : s.heights = s'.heights) : s.heap = s'.heap := by
  unfold Shape.heap; rw [h1, h2, h3]

/-- `constraintCount` depends only on the memory size and the heights. -/
theorem constraintCount_congr {s s' : Shape} (h1 : s.logMemory = s'.logMemory) (h3 : s.heights = s'.heights) :
    constraintCount s = constraintCount s' := by
  unfold constraintCount; rw [h1, h3]

/-- **π1's layouts** depend on a shape's memory and bytecode sizes and heights only. -/
theorem layoutsOf_congr {s s' : Shape} (h1 : s.logMemory = s'.logMemory) (h2 : s.logBytecode = s'.logBytecode)
    (h3 : s.heights = s'.heights) : layoutsOf s = layoutsOf s' := by
  unfold layoutsOf stackLayouts
  rw [leafChunksOf_code, leafChunksOf_code, Pi1.Sound.Code.leafChunksOf_eq, Pi1.Sound.Code.leafChunksOf_eq,
    heap_congr h1 h2 h3, constraintCount_congr h1 h3]
  unfold c1Columns setupColumns
  rw [h1, h2, h3]

/-! ## `C2` -/

/-- A leaf block's quotient's coefficients' count, as `c2Of` takes it. -/
def leafCountOf (b : Block) : ℕ :=
  match b.leaves with
  | .memory => 2 ^ b.r - 1
  | .bytecode => 2 ^ b.r - 1
  | .table t => tableLeafCount (Spec.KeccakVm.tables.getD t default) b.r
  | .unused => 0

theorem foldl_set_size {α : Type} (f : α → ℕ) (g : α → K) :
    ∀ (l : List α) (w : Array K), (l.foldl (fun w k ↦ w.set! (f k) (g k)) w).size = w.size
  | [], _ => rfl
  | k :: l, w => by rw [List.foldl_cons, foldl_set_size f g l]; simp

theorem memoryLeafQuotient_count (lm : ℕ) (memory : List (Array K)) (address : Array K) (rNovel : Array E)
    (weights : Array E) (beta : E) (count : ℕ) :
    (memoryLeafQuotient lm memory address rNovel weights beta count).count = count := rfl

theorem bytecodeLeafQuotient_count (lb : ℕ) (slots : ℕ → Array K) (final : Array K) (rNovel : Array E)
    (weights : Array E) (beta : E) (count : ℕ) :
    (bytecodeLeafQuotient lb slots final rNovel weights beta count).count = count := rfl

theorem tableLeafQuotient_count (trace : Trace) (t : ℕ) (columns : Array (Array K)) (rNovel : Array E)
    (weights : Array E) (beta : E) (count : ℕ) :
    (tableLeafQuotient trace t columns rNovel weights beta count).count = count := rfl

theorem sumParts_count (parts : List Quot) (count : ℕ) : (sumParts parts count).count = count := rfl

theorem foldl_size {α : Type} (l : List α) (step : Array K → α → Array K) (h : ∀ w x, (step w x).size = w.size)
    (w : Array K) : (l.foldl step w).size = w.size := by
  induction l generalizing w with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, h]

theorem placeLimb_size (layout : StackLayout) (column : Column) (limb : ℕ) (novel w : Array K) :
    (placeLimb layout column limb novel w).size = w.size := by
  unfold placeLimb
  split
  · rfl
  · exact foldl_set_size _ _ _ _

theorem placeE_size (layout : StackLayout) (column : Column) (novel : Array E) (w : Array K) :
    (placeE layout column novel w).size = w.size := by
  unfold placeE
  generalize (limbArrays novel).zipIdx = l
  induction l generalizing w with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, placeLimb_size]

/-- **`c2Of`'s `C2`**: the constraint quotient's chunks the verifier's, each used block's leaf chunks, its words
`2^vars` of its layout. -/
theorem c2Of_spec {trace : Trace} {program : Spec.KeccakVm.Program} {z : Array K} {alphas : List E} {beta gamma : E}
    {c2 : C2Data} (h : c2Of trace program z alphas beta gamma = some c2) :
    c2.constraintChunks = chunks (constraintCount trace.shape) ∧
      c2.leafChunks = (trace.shape.heap.blocks.zipIdx.filter fun bi ↦ bi.1.leaves ≠ .unused).map
        (fun bi ↦ (bi.2, chunks (leafCountOf bi.1))) ∧
      c2.words.size = 2 ^ (StackLayout.new (c2Columns trace.shape.heap.h c2.constraintChunks c2.leafChunks)).vars := by
  unfold c2Of at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨heap, -, -, -, -, -, h⟩ := h
  rw [← h]
  dsimp only
  refine ⟨by rw [sumParts_count], ?_, ?_⟩
  · rw [List.map_map]
    refine List.map_congr_left fun x _ ↦ ?_
    obtain ⟨b, i⟩ := x
    simp only [Function.comp_apply, leafCountOf]
    cases b.leaves
    · rw [memoryLeafQuotient_count]
    · rw [bytecodeLeafQuotient_count]
    · rw [tableLeafQuotient_count]
    · rfl
  · simp only [foldl_size, placeE_size, Array.size_replicate, implies_true]

/-- A used block's leaf chunks are the verifier's when its memory or bytecode block has at least one variable. -/
theorem leafChunks_eq (L : List (Block × ℕ))
    (hL : ∀ bi ∈ L, (bi.1.leaves = .memory ∨ bi.1.leaves = .bytecode) → 1 ≤ bi.1.r) :
    (L.filter fun bi ↦ bi.1.leaves ≠ .unused).map (fun bi ↦ (bi.2, chunks (leafCountOf bi.1))) =
      L.filterMap leafChunkOf := by
  induction L with
  | nil => rfl
  | cons bi L ih =>
    have ih := ih fun bi' h ↦ hL bi' (List.mem_cons_of_mem _ h)
    obtain ⟨b, i⟩ := bi
    have hr := hL (b, i) (List.mem_cons_self ..)
    have hpow : ∀ r, 1 ≤ r → degree (2 * (2 ^ r - 1)) (2 ^ r) + 1 = 2 ^ r - 1 := by
      intro r hr1
      have : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
      unfold degree
      omega
    by_cases hu : b.leaves = .unused
    · have hd : decide ((b, i).1.leaves ≠ .unused) = false := by simp [hu]
      rw [List.filter_cons, ite_eq_right (by rw [hd]; decide), ih, List.filterMap_cons]
      simp only [leafChunkOf, hu]
    · have hd : decide ((b, i).1.leaves ≠ .unused) = true := by simpa using hu
      rw [List.filter_cons, ite_eq_left hd, List.map_cons, ih, List.filterMap_cons]
      rcases hb : b.leaves with _ | _ | t | _
      · simp only [leafChunkOf, leafCountOf, hb, hpow b.r (hr (Or.inl hb))]
      · simp only [leafChunkOf, leafCountOf, hb, hpow b.r (hr (Or.inr hb))]
      · simp only [leafChunkOf, leafCountOf, hb]
      · exact absurd hb hu

set_option maxRecDepth 100000 in
/-- At the reference shapes the memory's and the bytecode's heap blocks have at least one variable. -/
theorem blocks_r_shapes (S : Shape) (hS : S ∈ Security.Pi1.shapes) :
    ∀ bi ∈ S.heap.blocks.zipIdx, (bi.1.leaves = .memory ∨ bi.1.leaves = .bytecode) → 1 ≤ bi.1.r := by
  rcases (by simpa [Security.Pi1.shapes] using hS : S = Data.reference ∨ S = Data.bench8) with rfl | rfl
  · rw [Pi1.Sound.Link.heap_reference]; decide +kernel
  · rw [Pi1.Sound.Link.heap_bench8]; decide +kernel

/-- The layout of `C1` is `StackLayout.new` of `c1Columns`. -/
theorem layoutOf_layoutsOf_c1 (S : Shape) :
    Pi1.Complete.layoutOf (layoutsOf S) .c1 = StackLayout.new (c1Columns S) := rfl

theorem layoutOf_layoutsOf_c2 (S : Shape) :
    Pi1.Complete.layoutOf (layoutsOf S) .c2 =
      StackLayout.new (c2Columns S.heap.h (chunks (constraintCount S)) (Pi1.Ids.leafChunksOf S)) := rfl

/-- The layout of the setup commitment is `StackLayout.new` of `setupColumns`. -/
theorem layoutOf_layoutsOf_setup (S : Shape) :
    Pi1.Complete.layoutOf (layoutsOf S) .setup = StackLayout.new (setupColumns S) := rfl

/-- **The prover's stacks have their layouts' sizes**, at a deployment in scope: `2^vars` words each. -/
theorem proverStacks_size {shape : Shape} (hS : shape ∈ Security.Pi1.shapes) {program : Spec.KeccakVm.Program}
    {publicInput : Bytes} {witness : Spec.KeccakVm.Witness} {trace : Trace}
    (htr : traceOf shape program publicInput witness = some trace) (c1 : LeanPcs.Prover.Committed (c1Shape trace.shape))
    (f : LeanPcs.Prover.Committed (setupShape shape)) {z : Array K} {alphas : List E} {beta gamma : E} {c2 : C2Data}
    (hc2 : c2Of trace program z alphas beta gamma = some c2) (c : Commitment) :
    (proverStacks c1 f c2 c).size = 2 ^ (Pi1.Complete.layoutOf (layoutsOf shape) c).vars := by
  obtain ⟨h1, h2, h3⟩ := Pi1.Complete.traceOf_shape htr
  cases c
  · simp only [proverStacks, Vector.size_toArray, layoutOf_layoutsOf_c1]
    rw [Pi1.Complete.c1Shape_traceOf htr]
    rfl
  · obtain ⟨hcc, hlc, hw⟩ := c2Of_spec hc2
    simp only [proverStacks, layoutOf_layoutsOf_c2]
    rw [hw, hcc, hlc, heap_congr h1 h2 h3, constraintCount_congr h1 h3,
      leafChunks_eq _ (blocks_r_shapes shape hS), leafChunksOf_code, Pi1.Sound.Code.leafChunksOf_eq]
  · simp only [proverStacks, Vector.size_toArray, layoutOf_layoutsOf_setup]
    rfl

end Pi1.Complete.Good

end

/-- info: 'Pi1.Complete.Good.proverStacks_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Good.proverStacks_size
