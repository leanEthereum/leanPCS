module

public import Pi1.Proof.Parts.Setup
public import Pi1.Statement.Verifier

/-!
# π1's extractor and its decoder of the cells

π1's extractor (`extractor`) reads the root of `C1` off the stream, extracts the words of `C1` under it from the calls
with a commitment extractor, decodes the cells and serializes them. Its decoder reads the cells' witness off the words
of the stacks (`witnessOf`). The values that the copy cycles carry are the nodes (`nodesOf`), and the positions of the
copy blocks and of the ports hold their uses (`usesOf`), as `Spec.Pi1.Setup.new` lays them out. A limb of an element
is the limb of the element's value, a pinned cell its pin, and any other cell the value of its word node at one of its
uses (`cellWord`). A position's value is read off its block's value columns, or off the public values for a port
(`positionValue`).
-/

@[expose] public section

namespace Pi1.Statement

open LeanVM.Parameters Spec.Pi1
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit Ext Record Gate Permutation words)

section Extractor

open Spec Security Security.Pi1

/-- The ports of a run, the public input's words, then the bytecode's point and value that the stream sends after the
root of `C1`. -/
def portsOf (layout : Layout) (i : Input) (stream : Bytes) : List E :=
  Spec.Record.publicWords i.toList ++
    (List.range (layout.bytecode.vars + 1)).map fun k ↦ Spec.Chain.scalarOfBytes ((stream.drop (40 + 24 * k)).take 24)

/-- The commitment of `C1`, the stream's first 40 bytes. -/
def c1Commitment (stream : Bytes) : Root := ⟨Spec.LeanPcs.digestOfBytes (stream.take 40)⟩

/-- The words of the three stacks, `W1` in `C1`, zero words in `C2` and the setup's words in `F`. -/
def stacksOf (s : Setup) (W1 : ℕ → K) (g : ℕ) : ℕ → K :=
  if g = c1 then W1 else if g = c2 then fun _ ↦ 0 else fun x ↦ s.fixed.getD x 0

/-- A decoder of the cells from the words of the stacks and the ports. -/
abbrev Decode : Type := Layout → (ℕ → ℕ → K) → List E → Array UInt64

/-- **π1's extractor.** At the root `root` of `F` it takes the setup of the circuit, extracts the words of `C1` under
the root that the stream names with `pcs`, decodes the cells with `decode` and serializes them. -/
def extractor (pcs : Security.LeanPcs.CommitmentExtractor) (c : Circuit) (bytecode : List UInt64) (shape : Bytes)
    (serialize : Array UInt64 → Option (Bytes × LeanVM.Protocol.Verifier.BytecodeClaim)) (decode : Decode) : Extractor
        :=
  fun root i stream log ↦ do
    let s ← Setup.new c bytecode shape (Spec.LeanPcs.digestBytes root.root)
    let W1 ← pcs (stackShape s.layout c1) (c1Commitment stream) log
    let cells := decode s.layout (stacksOf s fun x ↦ W1.toList.getD x 0) (portsOf s.layout i stream)
    (serialize cells).map Prod.fst

end Extractor

section Nodes

variable (c : Circuit)

/-- The packs of the Keccak table. -/
def packsOf : Keccak.Packs := Keccak.Packs.forCalls c.permutations.size

/-- `m`, the variables of each half of the record table. -/
def recordVars : ℕ := max (bits (c.shuffles.toList.map (·.src.length)).sum) 1

/-- The rows of the record table, the sources and then the destinations, each half padded. -/
def recordsOf : List (Option Record) :=
  (c.shuffles.toList.flatMap (·.src.map some)).rightpad (2 ^ recordVars c) none ++
    (c.shuffles.toList.flatMap (·.dst.map some)).rightpad (2 ^ recordVars c) none

/-- The least variables of the gate table, those of the gates and of the lanes' degree. -/
def gateFloorOf : ℕ :=
  max (bits c.gates.size) (Nat.log2 (((packsOf c).log + 4 - 2) <<< ((packsOf c).log + 4 - 1)) + 1)

/-- Operand `x` of a gate. -/
def operandOf (g : Gate) (x : ℕ) : Ext := [g.a, g.b, g.c, g.d][x]!

/-- The cells of the element ports. -/
def elementCellsOf : List Ext :=
  (List.range ((c.ports.size - inputPorts) / 3)).map fun e ↦ Vector.ofFn fun j ↦ c.ports[inputPorts + 3 * e + j]!

/-- The nodes after the gates' operands, the records' fields and the element ports. -/
def nodesOf : Nodes :=
  let nodes : Nodes := ⟨c.constants.toList.reverse, #[]⟩
  let nodes := c.gates.foldl (fun nodes g ↦
    (List.range 4).foldl (fun nodes x ↦ nodes.register (operandOf g x) true) nodes) nodes
  let nodes := (recordsOf c).foldl (fun nodes record ↦
    match record with
    | some (a, b) => (nodes.register a false).register b false
    | none => nodes) nodes
  (elementCellsOf c).foldl (fun nodes x ↦ nodes.register x false) nodes

/-- The packed elements. -/
def packedIdsOf : List ℕ := packed c (nodesOf c)

/-- The triples of the packed elements. -/
def packedOf : List Ext := (packedIdsOf c).map fun e ↦ (nodesOf c).triples[e]!

/-- The variables of the pack table. -/
def packVars : ℕ := max (bits (packedOf c).length) 1

/-- A block of `2^vars` rows and the node of each row. -/
def rowsOf (vars : ℕ) (node : ℕ → Option Node) : ℕ × List (Option Node) := (vars, (List.range (2 ^ vars)).map node)

/-- Lane `l` of a call, its input lanes and then its output lanes. -/
def laneOf (call : Permutation) (l : ℕ) : ℕ := if l < 25 then call.input[l]! else call.output[l - 25]!

/-- The blocks of the gate operands at the least height of the gate table, the lanes and the pack table. -/
def nodeLists : List (ℕ × List (Option Node)) :=
  (List.range 4).map (fun x ↦ rowsOf (gateFloorOf c) fun i ↦
      c.gates[i]?.map fun g ↦ (nodesOf c).node (operandOf g x) true) ++
    (List.range Spec.Pi1.ports).map (fun l ↦ rowsOf ((packsOf c).log + 4) fun i ↦
      c.permutations[i]?.map fun call ↦ (nodesOf c).word (laneOf call l)) ++
    (List.range 3).map (fun j ↦ rowsOf (packVars c) fun r ↦ (packedOf c)[r]?.map fun t ↦ (nodesOf c).word t[j]!) ++
    [rowsOf (packVars c) fun r ↦ (packedIdsOf c)[r]?.map .element]

/-- The blocks of the two fields of the record table. -/
def recordLists : List (ℕ × List (Option Node)) :=
  (List.range 2).map fun k ↦ rowsOf (recordVars c + 1) fun x ↦
    ((recordsOf c).getD x none).map fun (a, b) ↦ (nodesOf c).node (if k = 0 then a else b) false

/-- The nodes of the public ports. -/
def portNodes : List Node :=
  (c.ports.toList.take inputPorts).map (nodesOf c).word ++ (elementCellsOf c).map ((nodesOf c).node · false)

/-- The constants, in the order of their first use. -/
def constantsOf : List (Vector UInt64 3) :=
  ((nodeLists c ++ recordLists c).flatMap (·.2.filterMap id) ++ portNodes c).foldl (fun constants node ↦
    match node with
    | .constant value => if constants.contains value then constants else constants ++ [value]
    | _ => constants) []

/-- The variables of the constants' block. -/
def constantVars : ℕ := max (bits (constantsOf c).length) 1

/-- The variables of the gate table, at least those of the pack table and of the constants' block. -/
def gateVarsOf : ℕ := max (max (gateFloorOf c) (packVars c)) (constantVars c)

/-- The copy blocks, the blocks of the gate operands with empty rows to the height of the gate table. -/
def copyLists : List (ℕ × List (Option Node)) :=
  ((nodeLists c).take 4).map (fun (_, nodes) ↦ (gateVarsOf c, nodes.rightpad (2 ^ gateVarsOf c) none)) ++
    (nodeLists c).drop 4 ++ [rowsOf (constantVars c) fun r ↦ (constantsOf c)[r]?.map .constant] ++ recordLists c

/-- The copy blocks, the shuffle's tags and the public ports. -/
def allLists : List (ℕ × List (Option Node)) :=
  copyLists c ++ [(recordVars c, List.replicate (2 ^ recordVars c) none),
    rowsOf (bits (portNodes c).length) fun j ↦ (portNodes c)[j]?]

/-- The blocks' columns of positions and their end. -/
def placed : List Column × ℕ := place 0 0 ((allLists c).map (·.1))

/-- The first position of each block. -/
def offsetsOf : List ℕ := (placed c).1.map (·.offset)

/-- The blocks by increasing first position. -/
def orderOf : List ℕ := (List.range (allLists c).length).mergeSort fun a b ↦ (offsetsOf c)[a]! ≤ (offsetsOf c)[b]!

/-- Each use of a node, its position and the node, by increasing position. -/
def usesOf : List (ℕ × Node) :=
  (orderOf c).flatMap fun b ↦ (allLists c)[b]!.2.zipIdx.filterMap fun (node, i) ↦ node.map ((offsetsOf c)[b]! + i, ·)

end Nodes

/-- The value at position `p`, with the public values `ports`. -/
def positionValue (layout : Layout) (S : ℕ → ℕ → E) (ports : List E) (p : ℕ) : E :=
  match layout.blocks.find? (fun block ↦ block.offset ≤ p ∧ p < block.offset + 2 ^ block.vars) with
  | some block => limbsAt S block.value (ofK (tag (p - block.offset)))
  | none => ports.getD (p - layout.«public») 0

variable (c : Circuit) (L : Layout) (W : ℕ → ℕ → K) (ports : List E)

open Classical in
/-- The value of a node at one of its uses. -/
noncomputable def nodeValue (n : Node) : E :=
  if h : ∃ p, (p, n) ∈ usesOf c then positionValue L (fun g x ↦ ofK (W g x)) ports (choose h) else 0

open Classical in
/-- **The witness of a cell.** A limb of an element is the limb of the element's value, a pinned cell its pin, and
any other cell the value of its word node. -/
noncomputable def cellWord (cell : ℕ) : UInt64 :=
  if h : ∃ ej : ℕ × ℕ, ej.1 < (nodesOf c).triples.size ∧ ej.2 < 3 ∧ ((nodesOf c).triples[ej.1]!)[ej.2]! = cell then
    (words (nodeValue c L W ports (.element (choose h).1)))[(choose h).2]!
  else
    match (nodesOf c).pinned.lookup cell with
    | some v => v
    | none => (nodeValue c L W ports (.word cell)).c0.lane

/-- The witness. -/
noncomputable def witnessOf : Array UInt64 := Array.ofFn (n := c.cells) fun i ↦ cellWord c L W ports i

end Pi1.Statement

end
