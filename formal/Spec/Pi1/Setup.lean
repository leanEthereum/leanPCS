-- Transcribed from `crates/leanvm/rec_1/src/{setup,wiring,layout}.rs` and `prover/tables.rs`.
module

public import Spec.Pi1.Domain
public import Spec.Pi1.Layout
public import Spec.Membership.Domain
public import Spec.VerifierCircuit.Circuit

/-!
# π1's setup

`crates/leanvm/rec_1/src/setup.rs` (`Setup::new`, `serialized`), `wiring.rs` (`Nodes`, `packed`), `layout.rs`
(`bits`, `place`, `stack_vars`) and `prover/tables.rs` (`ordinals`), the compile of a circuit to the layout of
π1. It is one function here, in the Rust's order of operations. A node is a value that a copy
cycle carries. Each use of a node is a position of a copy block, and `σ` takes each position to the next use of its
node. The setup holds the layout, the words of the fixed stack `F`, the chain's initial value `IV_π1` and the tables
that the prover keeps.

The commitment to `F` is not here, and `Setup.new` takes the root of `F` as an argument. The values on the cosets
(`to_cosets`) and the memory mode are not here either. `fixed` holds all `2^stacks[f]` words of `F`, and the Rust
keeps only the leading lanes that hold its columns. A map of the Rust that is only read by key is a list here.

The Rust stops at these places.
* `Setup::new` asserts that the bytecode has `2^L` words, that the circuit has `4 + 3 (L + 1)` public cells and that
  the two lists of each shuffle have one length. `Setup.new` gives `none` there.
* `packed` panics at a cell past `circuit.cells`. Here such a cell is not shared.
* `Setup::ordinals` panics at a record cell past the witness. Here the word of such a cell is zero.
* `Nodes::node`, the height of the gate table, the count of the copy blocks and the matches of `Setup::ordinals` have
  an `expect` or an `assert` that does not fail. Here they take a default value or have no check.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters

/-- **Values to novel coefficients** (`Column::from_values`: `quotient::ntt::coefficients_from(values, novel, 0)`, the
additive transform `domain::coefficients` at offset `0`, `Spec.Membership.coefficients`) of a column of `2^m` values at
`ω_0 … ω_(2^m − 1)`. -/
def novelCoefficients (m : Nat) (values : Array K) : Array K := Spec.Membership.coefficients m 0 values

/-- **Novel to `B` coefficients** (`subset_sums_from`: `b_k = Σ_(j ⊆ k) a_j`), one variable `l` at a time. -/
def subsetSums (m : Nat) (d : Array K) : Array K :=
  (List.range m).foldl (fun a l ↦ Array.ofFn (n := a.size) fun k ↦
    if k.val.testBit l then a.getD k.val 0 + a.getD (k.val - 2 ^ l) 0 else a.getD k.val 0) d

/-- **A column's `B` coefficients** (`Column::from_values(values).b`) of `2^m` values. -/
def bCoefficients (m : Nat) (values : Array K) : Array K := subsetSums m (novelCoefficients m values)

end Spec.Pi1

namespace Spec.Pi1

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit Ext Record Gate Permutation)
open Spec.Pi1 (bCoefficients)
open Spec.Scalar (log2Ceil)

/-- The main table is the largest power of two of packs at or below the calls in packs of 16, with at least 16 packs.
The rest goes to a second table of a quarter of its packs, then to that table's nested packs, else the main table is
twice as large (`Packs::for_calls` of `packed_chi`). -/
def Keccak.Packs.forCalls (calls : Nat) : Keccak.Packs :=
  let packs := (calls + Keccak.pack - 1) / Keccak.pack
  let mainLog := Nat.log2 (max packs 16)
  let main := 2 ^ mainLog
  let rest := packs - main
  if rest = 0 then ⟨mainLog, false, false⟩
  else if mainLog ≥ 6 ∧ rest ≤ main / 4 + main / 64 then ⟨mainLog + 1, true, decide (rest > main / 4)⟩
  else ⟨mainLog + 1, false, false⟩

/-- The variables of a table of `count` rows (`bits`). -/
def bits (count : Nat) : Nat := log2Ceil count

/-- Columns of `2^sizes[i]` words of stack `stack` from `start` on, the largest first, each aligned to its size, and
the end (`place`). Columns of one size are in the order of their index. -/
def place (stack start : Nat) (sizes : List Nat) : List Column × Nat :=
  let sizes := sizes.toArray
  let order := (List.range sizes.size).mergeSort fun i j ↦ sizes[j]! ≤ sizes[i]!
  let (columns, offset) := order.foldl (fun (columns, offset) i ↦
    let size := 2 ^ sizes[i]!
    let offset := (offset + size - 1) / size * size
    (columns.set! i ⟨stack, offset, sizes[i]!⟩, offset + size)) (Array.replicate sizes.size ⟨stack, 0, 0⟩, start)
  (columns.toList, offset)

/-- The variables of a stack of `stackEnd` words (`stack_vars`). -/
def stackVars (stackEnd : Nat) : Nat := max (bits stackEnd) Spec.LeanPcs.minVariables

/-! ## Nodes -/

/-- A value that a copy cycle carries (`Node`). It is a word cell, a constant of three words, or the element of `E`
at an index of `Nodes.triples`. -/
inductive Node where
  | word (cell : Nat)
  | constant (value : Vector UInt64 3)
  | element (index : Nat)
  deriving DecidableEq

/-- The pinned cells and the elements in the order of registration (`Nodes`). The index of an element in `triples`
is its value in the Rust map `elements`. -/
structure Nodes where
  /-- The pins of the circuit, the last pin of a cell first, as the Rust map keeps the last one. -/
  pinned : List (Nat × UInt64)
  triples : Array Ext

/-- The node of a word cell, a constant for a pinned cell (`Nodes::word`). -/
def Nodes.word (nodes : Nodes) (cell : Nat) : Node :=
  match nodes.pinned.lookup cell with
  | some word => .constant #v[word, 0, 0]
  | none => .word cell

/-- A constant, the word of a word operand `(c, 0, 0)` of a gate, or an element, and `none` for an element that is not
registered yet (`Nodes::operand`). -/
def Nodes.operand (nodes : Nodes) (x : Ext) (gate : Bool) : Option Node :=
  let pinned := x.toList.map (nodes.pinned.lookup ·)
  if let [some a, some b, some c] := pinned then some (.constant #v[a, b, c])
  else if gate && pinned.drop 1 == [some 0, some 0] then some (nodes.word x[0])
  else (nodes.triples.findIdx? (· == x)).map .element

/-- The node of a registered operand (`Nodes::node`). -/
def Nodes.node (nodes : Nodes) (x : Ext) (gate : Bool) : Node := (nodes.operand x gate).getD (.element 0)

/-- `nodes` with `x` as a new element if it is not a node yet (`Nodes::register`). -/
def Nodes.register (nodes : Nodes) (x : Ext) (gate : Bool) : Nodes :=
  if (nodes.operand x gate).isSome then nodes else { nodes with triples := nodes.triples.push x }

/-- What `packed` knows of a cell, the Rust `NONE`, `SHARED`, `WORD` and `3 e + j`. -/
inductive Slot where
  | unused
  | shared
  | word
  | limb (index : Nat)
  deriving DecidableEq

/-- The packed elements, those with a cell that has another use, in the order of registration (`packed`). -/
def packed (circuit : Circuit) (nodes : Nodes) : List Nat :=
  let mark (slot : Array Slot) (cell : Nat) (s : Slot) : Array Slot :=
    slot.modify cell fun x ↦ if x == .unused || x == s then s else .shared
  let calls := circuit.permutations.toList.flatMap fun call ↦ call.input.toList ++ call.output.toList
  let gateWords := circuit.gates.toList.flatMap fun g ↦ [g.a, g.b, g.c, g.d].filterMap fun x ↦
    if let some (.word cell) := nodes.operand x true then some cell else none
  let words := calls ++ circuit.ports.toList.take inputPorts ++ circuit.constants.toList.map (·.1) ++ gateWords
  let slot := words.foldl (fun slot cell ↦ mark slot cell .word) (Array.replicate circuit.cells .unused)
  let slot := nodes.triples.toList.zipIdx.foldl (fun slot (triple, e) ↦
    triple.toList.zipIdx.foldl (fun slot (cell, j) ↦ mark slot cell (.limb (3 * e + j))) slot) slot
  (List.range nodes.triples.size).filter fun e ↦ nodes.triples[e]!.toList.any fun cell ↦ slot[cell]? == some .shared

/-- The circuit's words for its digest, the counts and then each part, eight bytes each with the low byte first
(`serialized`). -/
def serialized (circuit : Circuit) : Bytes :=
  let counts := [circuit.cells, circuit.permutations.size, circuit.gates.size, circuit.shuffles.size,
    circuit.constants.size, circuit.ports.size]
  let calls := circuit.permutations.toList.flatMap fun call ↦ call.input.toList ++ call.output.toList
  let gates := circuit.gates.toList.flatMap fun g ↦ [g.a, g.b, g.c, g.d].flatMap (·.toList)
  let record (r : Record) : List Nat := r.1.toList ++ r.2.toList
  let shuffles := circuit.shuffles.toList.flatMap fun s ↦ s.src.length :: (s.src ++ s.dst).flatMap record
  let pins := circuit.constants.toList.flatMap fun (cell, word) ↦ [cell, word.toNat]
  (counts ++ calls ++ gates ++ shuffles ++ pins ++ circuit.ports.toList).flatMap (LeanVM.Protocol.KeccakHash.wordBytes
      ·.toUInt64)

/-! ## The setup -/

/-- A setup, the compiled circuit and its layout (`Setup`). -/
structure Setup where
  layout : Layout
  /-- The chain's initial value `IV_π1`. -/
  iv : Bytes
  /-- The words of `F`, `2^stacks[f]` of them. -/
  fixed : Array K
  /-- The packed elements, one a row of the pack table. -/
  packed : List Ext
  /-- The rows of the record table, a padding row empty. -/
  records : List (Option Record)
  /-- The shuffle number of each row of the record table. -/
  levels : List Nat
  /-- The tags of `σ` of each copy block on `V_r`. -/
  sigma : List (List K)

/-- Compiles `circuit` with the stacked bytecode of the program (`2^L` words), where `root` is the root of the
commitment to the words of `F` (`Setup::new`). `shape` is the bytes of the shape, which the chain's initial value
binds with the root and the circuit. -/
def Setup.new (circuit : Circuit) (bytecode : List UInt64) (shape root : Bytes) : Option Setup := do
  let bytecodeVars := bits bytecode.length
  guard (bytecode.length = 2 ^ bytecodeVars)
  guard (circuit.ports.size = inputPorts + 3 * (bytecodeVars + 1))
  guard (circuit.shuffles.all fun s ↦ s.src.length = s.dst.length)
  let packs := Keccak.Packs.forCalls circuit.permutations.size
  let h := packs.callVars

  -- The record table, shuffle `ℓ` at the rows `o_ℓ … o_ℓ + n_ℓ` of each half.
  let shuffles := circuit.shuffles.toList
  let m := max (bits (shuffles.map (·.src.length)).sum) 1
  let half := 2 ^ m
  let records := (shuffles.flatMap (·.src.map some)).rightpad half none ++
    (shuffles.flatMap (·.dst.map some)).rightpad half none
  let levels := (shuffles.zipIdx.flatMap fun (s, level) ↦ List.replicate s.src.length level).rightpad half
    shuffles.length
  let levels := levels ++ levels

  -- The least `g` with `(h - 2) 2^(h - 1) < 2^g`, at least the variables of the gates.
  let gateFloor := max (bits circuit.gates.size) (Nat.log2 packs.laneDegree + 1)

  -- The nodes, and the packed elements, those with a cell that has another use.
  let operand (g : Gate) (x : Nat) : Ext := [g.a, g.b, g.c, g.d][x]!
  let elementCells : List Ext := (List.range ((circuit.ports.size - inputPorts) / 3)).map fun e ↦
    Vector.ofFn fun j ↦ circuit.ports[inputPorts + 3 * e + j]!
  let nodes : Nodes := ⟨circuit.constants.toList.reverse, #[]⟩
  let nodes := circuit.gates.foldl (fun nodes g ↦
    (List.range 4).foldl (fun nodes x ↦ nodes.register (operand g x) true) nodes) nodes
  let nodes := records.foldl (fun nodes record ↦
    match record with
    | some (a, b) => (nodes.register a false).register b false
    | none => nodes) nodes
  let nodes := elementCells.foldl (fun nodes x ↦ nodes.register x false) nodes
  let packedIds := Pi1.packed circuit nodes
  let packed := packedIds.map fun e ↦ nodes.triples[e]!
  let p := max (bits packed.length) 1

  -- Each block's nodes, a row each, in the order of the identities. The constants' block waits for every constant.
  let rows (vars : Nat) (node : Nat → Option Node) : Nat × List (Option Node) :=
    (vars, (List.range (2 ^ vars)).map node)
  let lane (call : Permutation) (l : Nat) : Nat := if l < 25 then call.input[l]! else call.output[l - 25]!
  let lists := (List.range 4).map (fun x ↦ rows gateFloor fun i ↦
      circuit.gates[i]?.map fun g ↦ nodes.node (operand g x) true) ++
    (List.range Pi1.ports).map (fun l ↦ rows h fun i ↦
      circuit.permutations[i]?.map fun call ↦ nodes.word (lane call l)) ++
    (List.range 3).map (fun j ↦ rows p fun r ↦ packed[r]?.map fun t ↦ nodes.word t[j]!) ++
    [rows p fun r ↦ packedIds[r]?.map .element]
  let recordLists := (List.range 2).map fun k ↦ rows (m + 1) fun x ↦
    (records.getD x none).map fun (a, b) ↦ nodes.node (if k = 0 then a else b) false
  let ports := (circuit.ports.toList.take inputPorts).map nodes.word ++ elementCells.map (nodes.node · false)
  let constants := ((lists ++ recordLists).flatMap (·.2.filterMap id) ++ ports).foldl (fun constants node ↦
    match node with
    | .constant value => if constants.contains value then constants else constants ++ [value]
    | _ => constants) []
  let kappa := max (bits constants.length) 1
  -- The gate table is at least as high as the pack table and the constants' block. Empty rows fill it past the gates.
  let gateVars := max (max gateFloor p) kappa
  let lists := (lists.take 4).map (fun (_, nodes) ↦ (gateVars, nodes.rightpad (2 ^ gateVars) none)) ++
    lists.drop 4 ++ [rows kappa fun r ↦ constants[r]?.map .constant] ++ recordLists
  let copyBlocks := lists.length
  let lists := lists ++ [(m, List.replicate half none), rows (bits ports.length) fun j ↦ ports[j]?]
  let publicBlock := copyBlocks + 1

  -- The positions, the largest block first, and `σ` by increasing position.
  let (blockColumns, positions) := place 0 0 (lists.map (·.1))
  let offsets := blockColumns.map (·.offset)
  let order := (List.range lists.length).mergeSort fun a b ↦ offsets[a]! ≤ offsets[b]!
  let uses := order.flatMap fun b ↦ lists[b]!.2.zipIdx.filterMap fun (node, i) ↦ node.map (offsets[b]! + i, ·)
  let (sigma, ends) := uses.foldl (fun (sigma, ends) (position, node) ↦
    match ends.lookup node with
    | some (first, last) =>
      (sigma.set! last position, ends.map fun e ↦ if e.1 == node then (node, first, position) else e)
    | none => (sigma, ends ++ [(node, position, position)])) (Array.range positions, ([] : List (Node × Nat × Nat)))
  let sigma := ends.foldl (fun sigma (_, first, last) ↦ sigma.set! last first) sigma
  let shuffleOffset := offsets[copyBlocks]!

  -- The columns, `C1` after `B` and the raw lanes, `C2` and `F`.
  let raw := (List.range Pi1.ports).map fun l ↦ (⟨Pi1.c1, packs.bWords + (l <<< h), h⟩ : Column)
  let c1Sizes := List.replicate Pi1.ports h ++ List.replicate 12 gateVars ++ List.replicate 3 p ++
    List.replicate 6 (m + 1) ++ [m]
  let (c1, c1End) := place Pi1.c1 (packs.bWords + (1 <<< (h + 6))) c1Sizes
  let limbs (columns : List Column) (at_ : Nat) : Limbs := (columns.drop at_).take 3
  let lanes := c1.take Pi1.ports
  let operands := (List.range 4).map fun x ↦ limbs c1 (Pi1.ports + 3 * x)
  let pack := limbs c1 (Pi1.ports + 12)
  let fields := [limbs c1 (Pi1.ports + 15), limbs c1 (Pi1.ports + 18)]
  let ord := c1[Pi1.ports + 21]!
  let blockVars := (lists.take copyBlocks).map (·.1)
  let c2Sizes := blockVars.flatMap (List.replicate 6) ++ List.replicate 6 m ++ List.replicate 3 gateVars
  let (c2, c2End) := place Pi1.c2 0 c2Sizes
  let fSizes := blockVars ++ List.replicate 3 kappa ++ List.replicate 4 gateVars ++ [m + 1, bytecodeVars]
  let (f, fEnd) := place Pi1.f 0 fSizes
  let blocksCount := blockVars.length
  let constantLimbs := limbs f blocksCount
  let values := operands ++ lanes.map ([·]) ++ pack.map ([·]) ++ [pack, constantLimbs, fields[0]!, fields[1]!]
  let blocks := (List.range blocksCount).map fun x ↦ ({
    offset := offsets[x]!, vars := blockVars[x]!, value := values[x]!, sigma := f[x]!
    b := limbs c2 (6 * x), q := limbs c2 (6 * x + 3) } : Block)
  let masks := (List.range 4).map fun x ↦ f[blocksCount + 3 + x]!
  let (lev, bytecodeColumn) := (f[blocksCount + 7]!, f[blocksCount + 8]!)

  -- The words of `F`.
  let fixedVars := stackVars fEnd
  let write (words : Array K) (column : Column) (values : List K) : Array K :=
    (bCoefficients column.vars values.toArray).zipIdx.foldl (fun words (w, i) ↦ words.set! (column.offset + i) w)
      words
  let sigmaValues := blocks.map fun block ↦ (List.range (2 ^ block.vars)).map fun i ↦ tag sigma[block.offset + i]!
  let words := (blocks.zip sigmaValues).foldl (fun words (block, tags) ↦ write words block.sigma tags)
    (Array.replicate (2 ^ fixedVars) 0)
  let words := constantLimbs.zipIdx.foldl (fun words (column, j) ↦ write words column
    ((List.range (2 ^ kappa)).map fun r ↦ K.ofLane ((constants[r]?.map (·[j]!)).getD 0))) words
  let maskValues := (List.range 4).map fun x ↦ (List.range (2 ^ gateVars)).map fun i ↦
    K.ofLane (if let some (.word _) := lists[x]!.2[i]! then 1 else 0)
  let words := (maskValues.zip masks).foldl (fun words (values, column) ↦ write words column values) words
  let words := write words lev (levels.map fun l ↦ K.ofLane l.toUInt64)
  let words := bytecode.zipIdx.foldl (fun words (b, i) ↦ words.set! (bytecodeColumn.offset + i) (K.ofLane b)) words

  let «public» := offsets[publicBlock]!
  let layout : Layout := {
    packs, gateVars, operands, pack, masks
    quotient := limbs c2 (c2Sizes.length - 3)
    lanes, raw, blocks
    records := {
      vars := m, lev, fields, ord, offset := shuffleOffset
      b := limbs c2 (6 * blocksCount), q := limbs c2 (6 * blocksCount + 3) }
    «public»
    ports := (List.range ports.length).map fun j ↦ tag sigma[«public» + j]!
    bytecode := bytecodeColumn
    stacks := [stackVars c1End, stackVars c2End, fixedVars]
    fixed := root }
  let iv := Id.run (Spec.Chain.chainStateWith keccakPerm
    (ascii "leanVM-middle-iv" ++ root ++ shape ++ keccak256 (serialized circuit)))
  pure { layout, iv, fixed := words, packed, records, levels, sigma := sigmaValues }

/-- The ordinals of the second half of the record table (`Setup::ordinals`). Each is the tag of the first free
first-half record of its value, and an unmatched one is the tag of an unmatched first-half record, the lowest first. -/
def Setup.ordinals (setup : Setup) (witness : Array UInt64) : List K :=
  let half := setup.records.length / 2
  let value (row : Nat) : Nat × List UInt64 :=
    (setup.levels.getD row 0, match setup.records.getD row none with
      | some (a, b) => (a.toList ++ b.toList).map (witness.getD · 0)
      | none => List.replicate 6 0)
  let values := (List.range (2 * half)).toArray.map value
  let (matched, free) := (List.range half).foldl (fun (matched, open_) i ↦
    match open_.find? (values[·]! == values[half + i]!) with
    | some row => (matched.push (some row), open_.erase row)
    | none => (matched.push none, open_)) (#[], List.range half)
  let (rows, _) := matched.foldl (fun (rows, free) row ↦
    match row, free with
    | some row, _ => (rows.push row, free)
    | none, next :: free => (rows.push next, free)
    | none, [] => (rows.push 0, [])) (#[], free)
  rows.toList.map fun row ↦ tag (setup.layout.records.offset + row)

end Spec.Pi1

end
