module

public import Spec.Pi1.Prover.Columns

/-!
# π1-rec4's prover: the bus and its product heap

`crates/leanvm/univariate/src/prover/{bus,fingerprint}.rs` (`Bus::new`, `Bus::memory`, `Bus::bytecode`,
`Bus::state`, `Fingerprint`, `leaf_chunks`, `heap_of`, `tree_levels`, `expected_root`) and `crate::domain::is_active`:
every heap leaf (a table's active row: its push products over its pull products; a padding row: `1`; a memory cell
or an instruction: its initial over its final fingerprint), the inner nodes the products of their children, position
`0` zero; the root the state boundary requires.

Leaves are made in chunks of `leafRows` rows, each chunk's quotients by one inversion (Montgomery's trick, `0⁻¹ = 0`):
a memory or bytecode chunk with a vanishing denominator is all zero, and a table's vanishing pull product on an
active row stops the prover (`none`).
-/

@[expose] public section

namespace Spec.Pi1.Prover

open LeanVM.Parameters LeanVM.Semantics Spec.KeccakVm

/-- **`eq_table(r)`**, least significant variable first: entry `k` is `Π_l (r_l if bit l of k else 1 + r_l)`. -/
def eqTableE (r : List E) : Array E :=
  r.foldl (fun acc x ↦ Array.ofFn (n := 2 * acc.size) fun k ↦
    if k.val < acc.size then acc.getD k.val 0 * (1 + x) else acc.getD (k.val - acc.size) 0 * x) #[1]

/-- A form's value at a row whose columns `col` reads (`Form::evaluate`). -/
def formAt (f : Form) (col : Nat → E) : E :=
  f.terms.foldl (fun acc (m, c) ↦ acc + m.foldl (fun x i ↦ x * col i) c) 0

/-- **A tuple's fingerprint** `β + Σ_s weights[s] · tuple[s]` at a row (`Fingerprint::new(tuple, weights, β).at`). -/
def fingerprintAt (tuple : List Form) (weights : Array E) (beta : E) (col : Nat → E) : E :=
  tuple.zipIdx.foldl (fun acc (f, s) ↦ if s < weights.size then acc + weights.getD s 0 * formAt f col else acc) beta

/-- **`Bus::memory(address, count, limbs)`**: `β + w_0 SEP_MEM + w_1 a + w_2 c + Σ_k w_(3+k) limb_k`. -/
def memoryPrint (weights : Array E) (beta : E) (address count : E) (limbs : List E) : E :=
  let w := weights.getD
  limbs.zipIdx.foldl (fun acc (l, k) ↦ acc + w (3 + k) 0 * l)
    (beta + w 0 0 * sepMem + w 1 0 * address + w 2 0 * count)

/-- **`Bus::bytecode(slots)`**: `β + Σ_s w_s slot_s` over the 16 slots. -/
def bytecodePrint (weights : Array E) (beta : E) (slot : Nat → E) : E :=
  (List.range 16).foldl (fun acc s ↦ acc + weights.getD s 0 * slot s) beta

/-- **`Bus::state(pc)`**: `β + w_0 SEP_STATE + w_1 pc + w_2`. -/
def statePrint (weights : Array E) (beta pc : E) : E :=
  beta + weights.getD 0 0 * sepState + weights.getD 1 0 * pc + weights.getD 2 0

/-- **`expected_root`**: `fp(final) / fp(initial)`, the final pc `g^(2^lb − 1)`. -/
def expectedRoot (weights : Array E) (beta : E) (logBytecode : Nat) : E :=
  statePrint weights beta (gpow (2 ^ logBytecode - 1)) * (statePrint weights beta 1)⁻¹

/-- **`is_active(i, rows, r)`**: row `i` of a height-`r` table of `rows` active rows lies in an active coset. -/
def isActive (i rows r : Nat) : Bool :=
  if rows = 2 ^ r then true
  else
    let gap := 2 ^ r - i
    2 ≤ gap && rows.testBit (Nat.log2 (gap - 1))

/-- The slot `s` of instruction `i` from the program's tuples (`tupleSlot`, its tuples computed once). -/
def tupleSlotOf (tuples : Array (Array K)) (s i : Nat) : K :=
  if s = 0 then sepBytecode
  else if s = 1 then KeccakVm.gk i
  else if s = 2 then 0
  else (tuples.getD i #[]).getD s 0

/-- A placed table's column value (`0` past its end). -/
def Trace.cell (trace : Trace) (t c i : Nat) : K := ((trace.tables.getD t #[]).getD c #[]).getD i 0

/-- A memory column's value (`0` past its end): the limbs `0, 1, 2`, the final counts `3`. -/
def Trace.memoryCell (trace : Trace) (k i : Nat) : K := (trace.memory.getD k #[]).getD i 0

/-- The chunks' length of `leaf_chunks` in `heap_of`: `LEAF_ROWS = 2^10`, at most a block's rows and half the heap. -/
def leafRows (layout : HeapLayout) : Nat :=
  let heights := (layout.blocks.filter (·.leaves ≠ .unused)).map (·.r)
  min (min (2 ^ 10) (2 ^ (heights.foldl min (heights.headD 0)))) (2 ^ layout.h / 2)

/-- **A block's leaves from its denominators and numerators** (`leaf_chunks`' last step): `num / den` on active rows,
`1` on the others; a chunk of `rows` rows with a vanishing denominator is zero (one inversion a chunk, `0⁻¹ = 0`). -/
def leafRatios (rows : Nat) (den num : Array E) (active : Nat → Bool) : Array E :=
  let zeroChunk : Array Bool := Array.ofFn (n := den.size / rows) fun c ↦
    (List.range rows).any fun i ↦ den.getD (c.val * rows + i) 0 == 0
  Array.ofFn (n := den.size) fun i ↦
    if !active i.val then 1
    else if zeroChunk.getD (i.val / rows) false then 0
    else num.getD i.val 0 * (den.getD i.val 0)⁻¹

/-- **The memory's leaves** `D_init / D_fin`: cell `i` at address `g^i`, its limbs, its final count. -/
def memoryLeaves (trace : Trace) (weights : Array E) (beta : E) (rows : Nat) : Array E :=
  let n := 2 ^ trace.shape.logMemory
  let limbs := fun (i : Nat) ↦ (List.range 3).map fun k ↦ ofK (trace.memoryCell k i)
  let den := Array.ofFn (n := n) fun i ↦
    memoryPrint weights beta (ofK (KeccakVm.gk i.val)) (ofK (trace.memoryCell 3 i.val)) (limbs i.val)
  let num := Array.ofFn (n := n) fun i ↦ memoryPrint weights beta (ofK (KeccakVm.gk i.val)) 1 (limbs i.val)
  leafRatios rows den num fun _ ↦ true

/-- **The bytecode's leaves** `D_init / D_fin`: instruction `i`'s 16 slots, slot `2` its final count or `1`. -/
def bytecodeLeaves (trace : Trace) (program : KeccakVm.Program) (weights : Array E) (beta : E) (rows : Nat) :
    Array E :=
  let n := 2 ^ trace.shape.logBytecode
  let tuples := program.tuples
  let slot := fun (i : Nat) (count : K) (s : Nat) ↦ ofK (if s = 2 then count else tupleSlotOf tuples s i)
  let den := Array.ofFn (n := n) fun i ↦ bytecodePrint weights beta (slot i.val (trace.bytecodeFinal.getD i.val 0))
  let num := Array.ofFn (n := n) fun i ↦ bytecodePrint weights beta (slot i.val 1)
  leafRatios rows den num fun _ ↦ true

/-- **Table `t`'s leaves**: on an active row its push products over its pull products, `1` elsewhere; `none` if a
pull product vanishes on an active row. -/
def tableLeaves (trace : Trace) (t : Nat) (weights : Array E) (beta : E) (rows : Nat) : Option (Array E) :=
  let table := KeccakVm.tables.getD t default
  let r := trace.shape.heights.getD t 0
  let count := trace.shape.tableRows.getD t 0
  let n := 2 ^ r
  let active := fun i ↦ isActive i count r
  let product := fun (tuples : List (List Form)) (i : Nat) ↦
    tuples.foldl (fun acc f ↦ acc * fingerprintAt f weights beta fun c ↦ ofK (trace.cell t c i)) 1
  let den := Array.ofFn (n := n) fun i ↦ if active i.val then product table.flushes.pull i.val else 1
  let num := Array.ofFn (n := n) fun i ↦ if active i.val then product table.flushes.push i.val else 1
  if (List.range n).any fun i ↦ active i && den.getD i 0 == 0 then none
  else some (leafRatios rows den num active)

/-- **The heap's leaves of a block kind**, `2^r` of them. -/
def leavesOf (trace : Trace) (program : KeccakVm.Program) (weights : Array E) (beta : E) (rows : Nat) :
    Leaves → Option (Array E)
  | .memory => some (memoryLeaves trace weights beta rows)
  | .bytecode => some (bytecodeLeaves trace program weights beta rows)
  | .table t => tableLeaves trace t weights beta rows
  | .unused => some #[]

/-- **`tree_levels`**: every inner node the product of its children (from the leaves up), position `0` zero. -/
def treeLevels (h : Nat) (heap : Array E) : Array E :=
  let heap := (List.range (2 ^ (h - 1))).reverse.foldl (fun heap i ↦
    if i = 0 then heap else heap.set! i (heap.getD (2 * i) 0 * heap.getD (2 * i + 1) 0)) heap
  heap.set! 0 0

/-- **`heap_of`**: the heap of `2^h` positions, each block's leaves at its positions, the unused blocks' `1`, the inner
nodes; `none` if a table's pull product vanishes on an active row. -/
def heapOf (trace : Trace) (program : KeccakVm.Program) (weights : Array E) (beta : E) : Option (Array E) := do
  let layout := trace.shape.heap
  let rows := leafRows layout
  let leaves ← layout.blocks.foldlM (fun heap block ↦ do
    if block.leaves = .unused then pure heap
    else
      let values ← leavesOf trace program weights beta rows block.leaves
      pure ((List.range (2 ^ block.r)).foldl (fun heap i ↦
        heap.set! (block.position + i) (values.getD i 0)) heap)) (Array.replicate (2 ^ layout.h) (1 : E))
  pure (treeLevels layout.h leaves)

end Spec.Pi1.Prover

end
