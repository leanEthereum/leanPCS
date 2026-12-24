-- New here: what `c2Of` makes, named (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Read

/-!
# `C2`, its parts named

`Spec.Pi1.Prover.c2Of` computes, from the heap, the tree quotient (`c2Tree`), each used block's leaf quotient
(`c2Leaves`), the constraint quotient (`c2Constraint`), and places their chunks and the heap's limbs in `C2`'s stack
(`c2Placements`). **`c2Of_eq`**: given the heap, its root checked and every quotient fitting (`c2Fits`), `c2Of` is
`c2Data`, whose words are the placements (**`c2Data_words`**).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm

section Parts

variable (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E) (beta gamma : E)
  (heap : Array E)

/-- `C1`'s tables' novel coefficients (`c2Of`'s `tableNovel`). -/
def c2TableNovel : Array (Array (Array K)) := (Array.range nTables).map fun t ↦
  (trace.tables.getD t #[]).map (novelK (trace.shape.heights.getD t 0))

/-- The counters' inverses' novel coefficients (`c2Of`'s `inverses`). -/
def c2Inverses : Array (Array K) := (Array.range nTables).map fun t ↦
  let r := trace.shape.heights.getD t 0
  let counters := (KeccakVm.tables.getD t default).countColumns
  novelK r (Array.ofFn (n := 2 ^ r) fun i ↦ (counters.foldl (fun acc c ↦ acc * trace.cell t c i.val) 1)⁻¹)

/-- The memory's novel coefficients. -/
def c2Memory : List (Array K) := (List.range 4).map fun k ↦ novelK trace.shape.logMemory (trace.memory.getD k #[])

/-- The addresses' novel coefficients. -/
def c2Address : Array K :=
  novelK trace.shape.logMemory (Array.ofFn (n := 2 ^ trace.shape.logMemory) fun i ↦ KeccakVm.gk i.val)

/-- The bytecode's slots' novel coefficients. -/
def c2Slots : Array (Array K) := Array.ofFn (n := 16) fun s ↦
  novelK trace.shape.logBytecode (Array.ofFn (n := 2 ^ trace.shape.logBytecode) fun i ↦
    tupleSlotOf program.tuples s.val i.val)

/-- The bytecode's final counts' novel coefficients. -/
def c2Final : Array K := novelK trace.shape.logBytecode trace.bytecodeFinal

/-- **The heap's novel coefficients.** -/
def c2HeapNovel : Array E := coefficientsE trace.shape.heap.h 0 heap

/-- **The tree quotient.** -/
def c2Tree : Quot := treeQuotient trace.shape.heap.h (c2HeapNovel trace heap)

/-- **A used block's leaf quotient.** -/
def c2Leaf (block : Block) : Quot :=
  let rNovel := coefficientsE block.r 0 (heap.extract block.position (block.position + 2 ^ block.r))
  let n := 2 ^ block.r
  match block.leaves with
  | .memory => memoryLeafQuotient trace.shape.logMemory (c2Memory trace) (c2Address trace) rNovel (eqTableE alphas)
      beta (n - 1)
  | .bytecode => bytecodeLeafQuotient trace.shape.logBytecode ((c2Slots trace program).getD · #[]) (c2Final trace)
      rNovel (eqTableE alphas) beta (n - 1)
  | .table t => tableLeafQuotient trace t ((c2TableNovel trace).getD t #[]) rNovel (eqTableE alphas) beta
      (tableLeafCount (KeccakVm.tables.getD t default) block.r)
  | .unused => default

/-- **The used blocks' leaf quotients**, with their blocks' indices. -/
def c2Leaves : List (Nat × Quot) :=
  (trace.shape.heap.blocks.zipIdx.filter fun (b, _) ↦ b.leaves ≠ .unused).map fun (block, index) ↦
    (index, c2Leaf trace program alphas beta heap block)

/-- **The constraint quotient `Q_W`.** -/
def c2Constraint : Quot :=
  let (parts, publics) := constraintParts trace.shape gamma
  let tableParts := parts.map fun part ↦
    constraintPartQuotient part ((c2TableNovel trace).getD part.t #[]) ((c2Inverses trace).getD part.t #[]) z
  let words := (List.range 4).map fun k ↦ beWord ((trace.publicInput.drop (8 * k)).take 8)
  let lines := [(K.ofLane (words.getD 0 0), K.ofLane (words.getD 2 0)),
    (K.ofLane (words.getD 1 0), K.ofLane (words.getD 3 0)), (0, 0)]
  let publicPart := publicQuotient trace.shape.logMemory ((c2Memory trace).take 3) publics lines
  sumParts (tableParts ++ [publicPart]) (constraintCount trace.shape)

/-- **Every quotient fits** (`c2Of`'s last check). -/
def c2Fits : Bool :=
  (c2Tree trace heap).fits && (c2Leaves trace program alphas beta heap).all (·.2.fits) &&
    (c2Constraint trace z gamma).fits

/-- The constraint quotient's chunks. -/
def c2ConstraintChunks : List Nat := chunks (c2Constraint trace z gamma).count

/-- The used blocks' chunks. -/
def c2LeafChunks : List (Nat × List Nat) :=
  (c2Leaves trace program alphas beta heap).map fun (index, q) ↦ (index, chunks q.count)

/-- `C2`'s columns. -/
def c2Cols : List (Column × Nat × Bool) :=
  c2Columns trace.shape.heap.h (c2ConstraintChunks trace z gamma) (c2LeafChunks trace program alphas beta heap)

/-- **What `c2Of` places**, in its order: the heap, the tree quotient's two chunks, the constraint quotient's
chunks, each used block's leaf quotient's chunks. -/
def c2Placements : List (Column × Array E) :=
  [(.heap, c2HeapNovel trace heap)] ++
    [trace.shape.heap.h, 0].zipIdx.map (fun (_, c) ↦
      (.treeQuotient c, chunkNovel (c2Tree trace heap).novel [trace.shape.heap.h, 0] c)) ++
    (c2ConstraintChunks trace z gamma).zipIdx.map (fun (_, c) ↦
      (.constraintQuotient c, chunkNovel (c2Constraint trace z gamma).novel (c2ConstraintChunks trace z gamma) c)) ++
    ((c2Leaves trace program alphas beta heap).zip (c2LeafChunks trace program alphas beta heap)).flatMap
      fun ((index, q), (_, sizes)) ↦ sizes.zipIdx.map fun (_, c) ↦ (.leafQuotient index c, chunkNovel q.novel sizes c)

/-- **`C2`**, as `c2Of` makes it from the heap. -/
def c2Data : C2Data :=
  ⟨c2ConstraintChunks trace z gamma, c2LeafChunks trace program alphas beta heap,
    placeAll (StackLayout.new (c2Cols trace program z alphas beta gamma heap))
      (c2Placements trace program z alphas beta gamma heap)
      (Array.replicate (2 ^ (StackLayout.new (c2Cols trace program z alphas beta gamma heap)).vars) 0)⟩

end Parts

/-! ## `c2Of` -/

theorem foldl_pairs_placeAll (L : StackLayout) (col : Nat → Column) (nov : Nat → Array E) :
    ∀ (l : List (Nat × Nat)) (w : Array K),
      l.foldl (fun w (x : Nat × Nat) ↦ match x with | (_, c) => placeE L (col c) (nov c) w) w =
        placeAll L (l.map fun (_, c) ↦ (col c, nov c)) w
  | [], _ => rfl
  | (_, c) :: l, w => by
    rw [List.foldl_cons, List.map_cons, placeAll_cons]
    exact foldl_pairs_placeAll L col nov l _

theorem foldl_leaves_placeAll (L : StackLayout) :
    ∀ (l : List ((Nat × Quot) × (Nat × List Nat))) (w : Array K),
      l.foldl (fun w (x : (Nat × Quot) × (Nat × List Nat)) ↦ match x with
        | ((index, q), (_, sizes)) => sizes.zipIdx.foldl (fun w (y : Nat × Nat) ↦ match y with
          | (_, c) => placeE L (.leafQuotient index c) (chunkNovel q.novel sizes c) w) w) w =
        placeAll L (l.flatMap fun ((index, q), (_, sizes)) ↦
          sizes.zipIdx.map fun (_, c) ↦ (.leafQuotient index c, chunkNovel q.novel sizes c)) w
  | [], _ => rfl
  | ((index, q), (_, sizes)) :: l, w => by
    rw [List.foldl_cons, List.flatMap_cons, placeAll_append]
    dsimp only
    rw [foldl_pairs_placeAll]
    exact foldl_leaves_placeAll L l _

/-- **`C2` as `c2Of` writes it**, its folds as they are. -/
def c2DataRaw (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E) (beta gamma : E)
    (heap : Array E) : C2Data :=
  let h := trace.shape.heap.h
  let tree := c2Tree trace heap
  let leaves := c2Leaves trace program alphas beta heap
  let constraint := c2Constraint trace z gamma
  let constraintChunks := chunks constraint.count
  let leafChunks := leaves.map fun (index, q) ↦ (index, chunks q.count)
  let c2Layout := StackLayout.new (c2Columns h constraintChunks leafChunks)
  let words : Array K := Array.replicate (2 ^ c2Layout.vars) 0
  let words := placeE c2Layout .heap (c2HeapNovel trace heap) words
  let words := [h, 0].zipIdx.foldl (fun w (_, c) ↦
    placeE c2Layout (.treeQuotient c) (chunkNovel tree.novel [h, 0] c) w) words
  let words := constraintChunks.zipIdx.foldl (fun w (_, c) ↦
    placeE c2Layout (.constraintQuotient c) (chunkNovel constraint.novel constraintChunks c) w) words
  let words := (leaves.zip leafChunks).foldl (fun w ((index, q), (_, sizes)) ↦
    sizes.zipIdx.foldl (fun w (_, c) ↦ placeE c2Layout (.leafQuotient index c) (chunkNovel q.novel sizes c) w) w)
    words
  ⟨constraintChunks, leafChunks, words⟩

/-- **`c2Of` from its heap**: the heap made, its root checked, every quotient fitting, then the stack placed. -/
theorem c2Of_eq_do (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E)
    (beta gamma : E) : c2Of trace program z alphas beta gamma = (do
      let heap ← heapOf trace program (eqTableE alphas) beta
      guard (heap.getD 1 0 == expectedRoot (eqTableE alphas) beta trace.shape.logBytecode)
      guard (c2Fits trace program z alphas beta gamma heap)
      pure (c2DataRaw trace program z alphas beta gamma heap)) := rfl

/-- `c2DataRaw`'s folds are the placements. -/
theorem c2DataRaw_eq (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E)
    (beta gamma : E) (heap : Array E) :
    c2DataRaw trace program z alphas beta gamma heap = c2Data trace program z alphas beta gamma heap := by
  unfold c2DataRaw c2Data c2Placements
  simp only [placeAll_append, placeAll_cons]
  rw [foldl_leaves_placeAll, foldl_pairs_placeAll, foldl_pairs_placeAll]
  rfl

/-- **`c2Of` is `c2Data`** when the heap is made, its root checks and every quotient fits. -/
theorem c2Of_eq (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E) (beta gamma : E)
    {heap : Array E} (hheap : heapOf trace program (eqTableE alphas) beta = some heap)
    (hroot : (heap.getD 1 0 == expectedRoot (eqTableE alphas) beta trace.shape.logBytecode) = true)
    (hfit : c2Fits trace program z alphas beta gamma heap = true) :
    c2Of trace program z alphas beta gamma = some (c2Data trace program z alphas beta gamma heap) := by
  rw [c2Of_eq_do, hheap, ← c2DataRaw_eq]
  simp only [bind, Option.bind, guard, hroot, hfit, ↓reduceIte, pure]

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.c2Of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.c2Of_eq
