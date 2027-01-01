import LeanPCS.Spec.Middle.Setup
import Std.Data.HashMap

/-!
# A fast `Setup.new`

`Setup.newFast` is the text of `Spec.Middle.Setup.new` with three fast parts. `Registry` keeps the nodes with a map of
the pins and a map of the elements, so that a node is found in constant time and not by a search of a list.
`sigmaOf` keeps the first and the last use of each node in a map. The rows of the packed elements and of the masks are
read from arrays.

`Setup.new_eq_newFast` is a `csimp` lemma, so that each compiled call of `Setup.new` runs `Setup.newFast`.
-/

open LeanPCS

namespace LeanPCS.Spec.Middle

open Spec.Field
open LeanPCS.Spec.VerifierCircuit (Circuit Ext Record Gate Permutation)
open LeanPCS.Spec.Pi1 (bCoefficients)

instance {α : Type} {n : Nat} [Hashable α] : Hashable (Vector α n) := ⟨fun v ↦ hash v.toArray⟩

instance : Hashable Node where
  hash
    | .word cell => mixHash 0 (hash cell)
    | .constant value => mixHash 1 (hash value)
    | .element index => mixHash 2 (hash index)

/-! ## Nodes with maps -/

/-- `Nodes` with a map from each pinned cell to its word and a map from each element to its index. -/
structure Registry extends Nodes where
  pins : Std.HashMap Nat UInt64
  index : Std.HashMap Ext Nat
  pins_eq : ∀ cell, pins[cell]? = pinned.lookup cell
  index_eq : ∀ x, index[x]? = triples.findIdx? (· == x)

namespace Registry

theorem foldr_insert_eq_lookup (pinned : List (Nat × UInt64)) (cell : Nat) :
    (pinned.foldr (fun (cell, word) pins ↦ pins.insert cell word) (∅ : Std.HashMap Nat UInt64))[cell]? =
      pinned.lookup cell := by
  induction pinned with
  | nil => simp
  | cons p pinned ih =>
    obtain ⟨c, w⟩ := p
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, ih, List.lookup_cons]
    by_cases h : c = cell
    · simp [h]
    · simp [h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

/-- The pins and no element. -/
def new (pinned : List (Nat × UInt64)) : Registry where
  pinned
  triples := #[]
  pins := pinned.foldr (fun (cell, word) pins ↦ pins.insert cell word) ∅
  index := ∅
  pins_eq := foldr_insert_eq_lookup pinned
  index_eq _ := by simp

/-- `Nodes.word` with the map of the pins. -/
def word (nodes : Registry) (cell : Nat) : Node :=
  match nodes.pins[cell]? with
  | some word => .constant #v[word, 0, 0]
  | none => .word cell

/-- `Nodes.operand` with the maps. -/
def operand (nodes : Registry) (x : Ext) (gate : Bool) : Option Node :=
  let pinned := x.toList.map (nodes.pins[·]?)
  if let [some a, some b, some c] := pinned then some (.constant #v[a, b, c])
  else if gate && pinned.drop 1 == [some 0, some 0] then some (nodes.word x[0])
  else nodes.index[x]?.map .element

/-- `Nodes.node` with the maps. -/
def node (nodes : Registry) (x : Ext) (gate : Bool) : Node := (nodes.operand x gate).getD (.element 0)

theorem word_eq (nodes : Registry) : nodes.word = nodes.toNodes.word := by
  funext cell
  rw [word, nodes.pins_eq]
  rfl

theorem operand_eq (nodes : Registry) : nodes.operand = nodes.toNodes.operand := by
  funext x gate
  rw [operand, show (nodes.pins[·]?) = (nodes.pinned.lookup ·) from funext nodes.pins_eq, word_eq, nodes.index_eq]
  rfl

theorem node_eq (nodes : Registry) : nodes.node = nodes.toNodes.node := by
  funext x gate
  rw [node, operand_eq]
  rfl

theorem findIdx?_eq_none {nodes : Nodes} {x : Ext} {gate : Bool} (h : nodes.operand x gate = none) :
    nodes.triples.findIdx? (· == x) = none := by
  simp only [Nodes.operand] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simpa using h

/-- `Nodes.register` with the maps. -/
def register (nodes : Registry) (x : Ext) (gate : Bool) : Registry :=
  if h : (nodes.operand x gate).isSome then nodes else
  let index := nodes.index.insert x nodes.triples.size
  { nodes with
    triples := nodes.triples.push x
    index
    index_eq y := by
      have hx := findIdx?_eq_none (Option.not_isSome_iff_eq_none.mp (operand_eq nodes ▸ h))
      rw [Std.HashMap.getElem?_insert, Array.findIdx?_push, nodes.index_eq]
      by_cases hy : x = y
      · subst hy
        simp [hx]
      · simp [hy] }

theorem register_toNodes (nodes : Registry) (x : Ext) (gate : Bool) :
    (nodes.register x gate).toNodes = nodes.toNodes.register x gate := by
  unfold register Nodes.register
  rw [← operand_eq]
  split <;> simp [*]

theorem foldl_toNodes {β : Type} (l : List β) (f : Registry → β → Registry) (g : Nodes → β → Nodes)
    (h : ∀ nodes b, (f nodes b).toNodes = g nodes.toNodes b) (nodes : Registry) :
    (l.foldl f nodes).toNodes = l.foldl g nodes.toNodes := by
  induction l generalizing nodes <;> simp [*]

/-- The registration of `Setup.new`, the gates' operands, the records' fields and the element ports. -/
theorem registered (pinned : List (Nat × UInt64)) (gates : Array Gate) (records : List (Option Record))
    (elementCells : List Ext) :
    (elementCells.foldl (fun nodes x ↦ nodes.register x false) (records.foldl (fun nodes record ↦
      match record with
      | some (a, b) => (nodes.register a false).register b false
      | none => nodes) (gates.foldl (fun nodes g ↦
        (List.range 4).foldl (fun nodes x ↦ nodes.register ([g.a, g.b, g.c, g.d][x]!) true) nodes)
          (Registry.new pinned)))).toNodes =
    elementCells.foldl (fun nodes x ↦ nodes.register x false) (records.foldl (fun nodes record ↦
      match record with
      | some (a, b) => (nodes.register a false).register b false
      | none => nodes) (gates.foldl (fun nodes g ↦
        (List.range 4).foldl (fun nodes x ↦ nodes.register ([g.a, g.b, g.c, g.d][x]!) true) nodes)
          (⟨pinned, #[]⟩ : Nodes))) := by
  rw [foldl_toNodes _ _ (fun nodes x ↦ nodes.register x false) fun nodes x ↦ register_toNodes nodes x false,
    foldl_toNodes _ _ (fun nodes record ↦
      match record with
      | some (a, b) => (nodes.register a false).register b false
      | none => nodes) fun nodes record ↦ by cases record <;> simp [register_toNodes],
    ← Array.foldl_toList, ← Array.foldl_toList, foldl_toNodes _ _ (fun nodes g ↦
      (List.range 4).foldl (fun nodes x ↦ nodes.register ([g.a, g.b, g.c, g.d][x]!) true) nodes)
      fun nodes g ↦ foldl_toNodes _ _ (fun nodes x ↦ nodes.register ([g.a, g.b, g.c, g.d][x]!) true)
        (fun nodes x ↦ register_toNodes nodes _ true) nodes]
  rfl

/-- `Middle.packed` with the maps. -/
def packed (circuit : Circuit) (nodes : Registry) : List Nat :=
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

theorem packed_eq (circuit : Circuit) (nodes : Registry) :
    nodes.packed circuit = Middle.packed circuit nodes.toNodes := by
  rw [packed, operand_eq]
  rfl

end Registry

/-! ## `σ` -/

/-- `σ` of the uses, each use to the next use of its node and the last use of a node to its first use. The map holds
the first and the last use of each node, `order` the nodes in the order of their first use. -/
def sigmaOf (positions : Nat) (uses : List (Nat × Node)) : Array Nat :=
  let (sigma, ends, order) := uses.foldl (fun (sigma, ends, order) (position, node) ↦
    match ends[node]? with
    | some (first, last) => (sigma.set! last position, ends.insert node (first, position), order)
    | none => (sigma, ends.insert node (position, position), order.push node))
    (Array.range positions, (∅ : Std.HashMap Node (Nat × Nat)), (#[] : Array Node))
  order.foldl (fun sigma node ↦ let (first, last) := ends.getD node (0, 0); sigma.set! last first) sigma

theorem lookup_map_pair {α β : Type} [BEq α] [LawfulBEq α] (l : List α) (g : α → β) (a : α) :
    (l.map fun n ↦ (n, g n)).lookup a = if a ∈ l then some (g a) else none := by
  induction l with
  | nil => simp
  | cons n l ih =>
    rw [List.map_cons, List.lookup_cons, ih]
    by_cases h : a = n
    · simp [h]
    · simp [h, beq_eq_false_iff_ne.mpr h]

/-- The `σ` loop of `Setup.new`. -/
theorem sigmaOf_eq (positions : Nat) (uses : List (Nat × Node)) : sigmaOf positions uses =
    let (sigma, ends) := uses.foldl (fun (sigma, ends) (position, node) ↦
      match ends.lookup node with
      | some (first, last) =>
        (sigma.set! last position, ends.map fun e ↦ if e.1 == node then (node, first, position) else e)
      | none => (sigma, ends ++ [(node, position, position)])) (Array.range positions, ([] : List (Node × Nat × Nat)))
    ends.foldl (fun sigma (_, first, last) ↦ sigma.set! last first) sigma := by
  let pair (ends : Std.HashMap Node (Nat × Nat)) (n : Node) : Node × Nat × Nat := (n, ends.getD n (0, 0))
  have lookup (ends : Std.HashMap Node (Nat × Nat)) (order : Array Node) (h : ∀ n, n ∈ ends ↔ n ∈ order) (n : Node) :
      (order.toList.map (pair ends)).lookup n = ends[n]? := by
    rw [lookup_map_pair]
    split <;> rename_i hn <;> rw [Array.mem_toList_iff, ← h] at hn
    · exact (Std.HashMap.getElem?_eq_some_getD hn).symm
    · exact (Std.HashMap.getElem?_eq_none hn).symm
  simp only [sigmaOf]
  generalize hs : List.foldl _ (Array.range positions, ([] : List (Node × Nat × Nat))) uses = s
  generalize ht : List.foldl _ (Array.range positions, (∅ : Std.HashMap Node (Nat × Nat)), (#[] : Array Node)) uses = t
  let Rel (s : Array Nat × List (Node × Nat × Nat)) (t : Array Nat × Std.HashMap Node (Nat × Nat) × Array Node) :=
    s.1 = t.1 ∧ s.2 = t.2.2.toList.map (pair t.2.1) ∧ ∀ n, n ∈ t.2.1 ↔ n ∈ t.2.2
  have loop : Rel s t := by
    subst hs ht
    refine List.foldl_rel (r := Rel) ⟨rfl, rfl, by simp⟩ ?_
    rintro ⟨position, node⟩ - ⟨sigma, ends⟩ ⟨sigma', map, order⟩ ⟨h1, h2, h⟩
    dsimp only at h1 h2 h ⊢
    subst h1 h2
    rw [lookup map order h node]
    cases hm : map[node]? with
    | some v =>
      obtain ⟨first, last⟩ := v
      have hmem : node ∈ map := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hm])
      refine ⟨rfl, ?_, fun n ↦ ?_⟩ <;> dsimp only
      · rw [List.map_map]
        refine List.map_congr_left fun n _ ↦ ?_
        by_cases hn : n = node
        · subst hn
          simp [pair]
        · simp [pair, hn, Std.HashMap.getD_insert, Ne.symm hn]
      · rw [Std.HashMap.mem_insert, ← h]
        by_cases hn : node = n
        · subst hn
          simp [hmem]
        · simp [hn]
    | none =>
      have hmem : node ∉ order := by
        rw [← h]
        simpa using hm
      refine ⟨rfl, ?_, fun n ↦ ?_⟩ <;> dsimp only
      · rw [Array.toList_push, List.map_append]
        congr 1
        · refine List.map_congr_left fun n hn ↦ ?_
          have : node ≠ n := fun e ↦ hmem (e ▸ Array.mem_toList_iff.mp hn)
          simp [pair, Std.HashMap.getD_insert, this]
        · simp [pair]
      · rw [Std.HashMap.mem_insert, Array.mem_push, h, beq_iff_eq, eq_comm, or_comm]
  obtain ⟨sigma, ends⟩ := s
  obtain ⟨sigma', map, order⟩ := t
  obtain ⟨h1, h2, -⟩ := loop
  dsimp only at h1 h2 ⊢
  subst h1 h2
  rw [List.foldl_map, Array.foldl_toList]

/-! ## The setup -/

/-- `Setup.new` with `Registry`, `Registry.packed` and `sigmaOf`, and the rows of the packed elements and of the
masks in arrays. -/
def Setup.newFast (circuit : Circuit) (bytecode : List UInt64) (shape root : Bytes) : Option Setup := do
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
  let nodes := Registry.new circuit.constants.toList.reverse
  let nodes := circuit.gates.foldl (fun nodes g ↦
    (List.range 4).foldl (fun nodes x ↦ nodes.register (operand g x) true) nodes) nodes
  let nodes := records.foldl (fun nodes record ↦
    match record with
    | some (a, b) => (nodes.register a false).register b false
    | none => nodes) nodes
  let nodes := elementCells.foldl (fun nodes x ↦ nodes.register x false) nodes
  let packedIds := nodes.packed circuit
  let packed := packedIds.map fun e ↦ nodes.triples[e]!
  let p := max (bits packed.length) 1

  -- Each block's nodes, a row each, in the order of the identities. The constants' block waits for every constant.
  let rows (vars : Nat) (node : Nat → Option Node) : Nat × List (Option Node) :=
    (vars, (List.range (2 ^ vars)).map node)
  let lane (call : Permutation) (l : Nat) : Nat := if l < 25 then call.input[l]! else call.output[l - 25]!
  let (packedRows, idRows) := (packed.toArray, packedIds.toArray)
  let lists := (List.range 4).map (fun x ↦ rows gateFloor fun i ↦
      circuit.gates[i]?.map fun g ↦ nodes.node (operand g x) true) ++
    (List.range Middle.ports).map (fun l ↦ rows h fun i ↦
      circuit.permutations[i]?.map fun call ↦ nodes.word (lane call l)) ++
    (List.range 3).map (fun j ↦ rows p fun r ↦ packedRows[r]?.map fun t ↦ nodes.word t[j]!) ++
    [rows p fun r ↦ idRows[r]?.map .element]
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
  let sigma := sigmaOf positions uses
  let shuffleOffset := offsets[copyBlocks]!

  -- The columns, `C1` after `B` and the raw lanes, `C2` and `F`.
  let raw := (List.range Middle.ports).map fun l ↦ (⟨Middle.c1, packs.bWords + (l <<< h), h⟩ : Column)
  let c1Sizes := List.replicate Middle.ports h ++ List.replicate 12 gateVars ++ List.replicate 3 p ++
    List.replicate 6 (m + 1) ++ [m]
  let (c1, c1End) := place Middle.c1 (packs.bWords + (1 <<< (h + 6))) c1Sizes
  let limbs (columns : List Column) (at_ : Nat) : Limbs := (columns.drop at_).take 3
  let lanes := c1.take Middle.ports
  let operands := (List.range 4).map fun x ↦ limbs c1 (Middle.ports + 3 * x)
  let pack := limbs c1 (Middle.ports + 12)
  let fields := [limbs c1 (Middle.ports + 15), limbs c1 (Middle.ports + 18)]
  let ord := c1[Middle.ports + 21]!
  let blockVars := (lists.take copyBlocks).map (·.1)
  let c2Sizes := blockVars.flatMap (List.replicate 6) ++ List.replicate 6 m ++ List.replicate 3 gateVars
  let (c2, c2End) := place Middle.c2 0 c2Sizes
  let fSizes := blockVars ++ List.replicate 3 kappa ++ List.replicate 4 gateVars ++ [m + 1, bytecodeVars]
  let (f, fEnd) := place Middle.f 0 fSizes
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
  let maskValues := (List.range 4).map fun x ↦ let rows := lists[x]!.2.toArray
    (List.range (2 ^ gateVars)).map fun i ↦ K.ofLane (if let some (.word _) := rows[i]! then 1 else 0)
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

/-- **`Setup.newFast` is `Setup.new`.** -/
@[csimp] theorem Setup.new_eq_newFast : @Setup.new = @Setup.newFast := by
  funext circuit bytecode shape root
  simp only [Setup.newFast, Registry.word_eq, Registry.node_eq, Registry.packed_eq, Registry.registered, sigmaOf_eq,
    List.getElem!_toArray, List.getElem?_toArray]
  rfl

end LeanPCS.Spec.Middle

/-- info: 'LeanPCS.Spec.Middle.Setup.new_eq_newFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spec.Middle.Setup.new_eq_newFast
