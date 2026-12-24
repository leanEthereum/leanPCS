-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/Ids/Model.lean (`c1ValK`, `tableBlockKK`, `memTupleKK`, `bcTupleKK`,
-- `blockKK`, `finKK`, `hdK`) and b928045d:formal/legacy/UniSound/UniSound/Ids/Bridges.lean (`HeapGood`), on `Pi1.Stack`'s
-- reading of `C1` (`kvColumn`) and the instance's flushes and boundary (`KeccakVm.keccakIsaInstance`).
module

public import Pi1.Ids.Points
public import Pi1.Ids.BusRel
public import Pi1.Sound.Link.Shapes
public import KeccakVmProofs.Tables

@[expose] public section

/-!
# The heap the verifier reads off `C1`

The verifier's heap identities (`treeP`, `rootP`, `blockP`; `crates/leanvm/univariate/src/verifier.rs`, the heap's
tree, root and leaf identities) speak of the heap of `C2` at `(α, β)`; the tuples its leaves push and pull are read
off `C1`, the setup and the shape (**`hdOf D s c`**, a `Heap.HeapData`):

* a table block (`tableBlockK`): `C1`'s row `y` of the table, when the row is one of the count's active rows
  (`rowActive`: the cosets of the count's set bits, `active_vanishing_from_bits`), pushes and pulls the instance's
  flushes of its side at the row (`rowTuplesK`), else nothing;
* the memory block: cell `x` pushes `(SEP_MEM, g^x, 1, v_0, v_1, v_2)` and pulls it with its final count;
* the bytecode block: instruction `x` pushes its setup tuple with `1` in slot `2`, pulls it with its final count;
* the state boundary: push `(SEP_STATE, 1, 1)`, pull `(SEP_STATE, g^(2^lb − 1), 1)`.

**`HeapGood S`**: the heap's blocks laid end to end from the first leaf, each aligned, filling the leaves, one block
each for the memory, the bytecode and the six tables, at their sizes (evaluated at both reference shapes,
`heapGood_of`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Stack
open Lv42.Protocol (Side)

/-! ## `C1`'s values -/

/-- **A `C1` column's value at row `x`** (`vars` variables), as `kvColumn` reads it. -/
def c1Val (S : Shape) (c : Stk) (column : Column) (vars x : ℕ) : K :=
  basisValue (c1Block (c1Layout S) c column) vars x

/-- Table `o`'s row `x` of `C1`: column `i`'s value. -/
def c1Row (S : Shape) (c : Stk) (o x : ℕ) : ℕ → K := fun i ↦ c1Val S c (.table o i) (S.heights.getD o 0) x

/-- **`C1`'s active rows** of a table of `2^r` rows with `count` executed (`active_vanishing_from_bits`): all of them
at `count = 2^r`, else the coset `[2^r − 2^(b+1), 2^r − 2^b)` of each set bit `b < r` of the count. -/
def rowActive (count r y : ℕ) : Bool :=
  count == 2 ^ r || (List.range r).any fun b ↦ count.testBit b && y >>> b == 2 ^ (r - b) - 2

/-- **Table `j`'s tuples of a side on a row of `K`**: the instance's flushes of that side, in order. -/
noncomputable def rowTuplesK (j : Fin 6) (side : Side) (R : ℕ → K) : List (Vector K 16) :=
  ((KeccakVm.KeccakIsa.flushes (Lv42.Protocol.LeanIsa.opIdx j)).filter fun f ↦ decide (f.1 = side)).map
    fun f ↦ f.2.map fun p ↦ p.eval fun i ↦ R i.val

/-- **A table's block of leaves on `C1`**: its active rows with their flushes' tuples. -/
noncomputable def tableBlockK (S : Shape) (counts : List ℕ) (c : Stk) (r t : ℕ) : Heap.LeafBlock (Vector K 16) :=
  if h : t < 6 then
    { r := r
      push := fun y ↦ if rowActive (counts.getD t 0) r y then rowTuplesK ⟨t, h⟩ .push (c1Row S c t y) else []
      pull := fun y ↦ if rowActive (counts.getD t 0) r y then rowTuplesK ⟨t, h⟩ .pull (c1Row S c t y) else [] }
  else Heap.LeafBlock.unused r

/-- The state separator (the instance's `channelSep` of the state channel). -/
def sepStateK : K := Lv42.Arithmetization.channelSep Lv42.Arithmetization.StatePush.toRaw

/-- The memory separator. -/
def sepMemK : K := Lv42.Arithmetization.channelSep Lv42.Arithmetization.MemPush.toRaw

/-- **The memory's tuple of cell `x` with count `cnt`**: `(SEP_MEM, g^x, cnt, v_0, v_1, v_2)`. -/
def memTupleK (S : Shape) (c : Stk) (cnt : K) (x : ℕ) : Vector K 16 :=
  Vector.ofFn fun s ↦
    if s.val = 0 then sepMemK
    else if s.val = 1 then g ^ x
    else if s.val = 2 then cnt
    else if s.val < 6 then c1Val S c (.memory (s.val - 3)) S.logMemory x
    else 0

/-- **The bytecode's tuple of instruction `x` with count `cnt`**: the setup's slots, the count added in slot `2`. -/
def bcTupleK (D : Dep) (cnt : K) (x : ℕ) : Vector K 16 :=
  Vector.ofFn fun s ↦ tupleSlot D.program s.val x + if s.val = 2 then cnt else 0

/-- The state boundary's push `(SEP_STATE, 1, 1)`. -/
def initK : Vector K 16 := Vector.ofFn fun s ↦ if s.val = 0 then sepStateK else if s.val < 3 then 1 else 0

/-- The state boundary's pull `(SEP_STATE, g^(2^lb − 1), 1)`. -/
def finK (S : Shape) : Vector K 16 :=
  Vector.ofFn fun s ↦ if s.val = 0 then sepStateK else if s.val = 1 then g ^ (2 ^ S.logBytecode - 1)
    else if s.val = 2 then 1 else 0

/-- **A heap block's leaves read off `C1`** (and the setup). -/
noncomputable def blockOfK (D : Dep) (counts : List ℕ) (c : Stk) (b : Block) : Heap.LeafBlock (Vector K 16) :=
  match b.leaves with
  | .memory => Heap.LeafBlock.pair b.r (memTupleK D.shape c 1)
      (fun x ↦ memTupleK D.shape c (c1Val D.shape c (.memory 3) D.shape.logMemory x) x)
  | .bytecode => Heap.LeafBlock.pair b.r (bcTupleK D 1)
      (fun x ↦ bcTupleK D (c1Val D.shape c .bytecodeFinal D.shape.logBytecode x) x)
  | .table t => tableBlockK D.shape counts c b.r t
  | .unused => Heap.LeafBlock.unused b.r

/-- **The heap the verifier reads off `C1`** (`BusModelG.hd`). -/
noncomputable def hdOf (D : Dep) (s : St4) (c : Stk) : Heap.HeapData :=
  ⟨D.shape.heap.h, D.shape.heap.blocks.map (blockOfK D (countsNat s) c), initK, finK D.shape⟩

/-! ## The heap's layout -/

/-- Blocks laid end to end from position `o`, each aligned. -/
def laidFrom : ℕ → List Block → Bool
  | _, [] => true
  | o, b :: bs => b.position == o && o % 2 ^ b.r == 0 && laidFrom (o + 2 ^ b.r) bs

/-- The used blocks' kinds and sizes. -/
def blockKinds (S : Shape) : List (Leaves × ℕ) :=
  (S.heap.blocks.filter fun b ↦ b.leaves != .unused).map fun b ↦ (b.leaves, b.r)

/-- The kinds and sizes the shape names: the memory, the bytecode, the six tables. -/
def shapeKinds (S : Shape) : List (Leaves × ℕ) :=
  [(.memory, S.logMemory), (.bytecode, S.logBytecode)] ++ (List.range 6).map fun t ↦ (.table t, S.heights.getD t 0)

/-- **The heap's layout is good**: depth at least one and at most `32`, the blocks laid end to end from the first leaf
`2^(h-1)` and aligned, filling the leaves, one block each for the memory, the bytecode and the six tables. -/
structure HeapGood (S : Shape) : Prop where
  depth : 1 ≤ S.heap.h
  depth32 : S.heap.h ≤ 32
  laid : laidFrom (2 ^ (S.heap.h - 1)) S.heap.blocks = true
  fills : (S.heap.blocks.map fun b ↦ 2 ^ b.r).sum = 2 ^ (S.heap.h - 1)
  kinds : (blockKinds S).Perm (shapeKinds S)

set_option maxRecDepth 100000 in
theorem heapGood_reference : HeapGood Data.reference := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold blockKinds) <;> rw [Pi1.Sound.Link.heap_reference] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem heapGood_bench8 : HeapGood Data.bench8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold blockKinds) <;> rw [Pi1.Sound.Link.heap_bench8] <;> decide +kernel

theorem heapGood_of {S : Shape} (hs : S ∈ Security.Pi1.shapes) : HeapGood S := by
  rcases Pi1.Sound.Inst.shape_cases hs with rfl | rfl
  · exact heapGood_reference
  · exact heapGood_bench8

/-! ## The heap is well formed -/

theorem size_blockOfK (D : Dep) (counts : List ℕ) (c : Stk) (b : Block) : (blockOfK D counts c b).r = b.r := by
  unfold blockOfK
  split
  · rfl
  · rfl
  · unfold tableBlockK; split <;> rfl
  · rfl

theorem total_map_blockOfK (D : Dep) (counts : List ℕ) (c : Stk) (bs : List Block) :
    Heap.total (bs.map (blockOfK D counts c)) = (bs.map fun b ↦ 2 ^ b.r).sum := by
  unfold Heap.total
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun b _ ↦ by simp [Heap.LeafBlock.size, size_blockOfK]

/-- **`wf`**: the heap read off `C1` is well formed. -/
theorem hdOf_wf (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) (s : St4) (c : Stk) : (hdOf D s c).WellFormed := by
  have hg := heapGood_of hs
  exact ⟨hg.depth, by unfold hdOf; dsimp only; rw [total_map_blockOfK]; exact hg.fills⟩

end Pi1.Ids

end

/-- info: 'Pi1.Ids.hdOf_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.hdOf_wf
