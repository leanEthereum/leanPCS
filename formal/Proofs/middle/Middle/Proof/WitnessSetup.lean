module

public import Middle.Proof.Parts.Witness
public import Middle.Proof.Parts.Decode
public import Middle.Proof.PagesLayout

/-!
# The parts of M's setup

`Spec.Middle.Setup.new` is one long chain of definitions. Here each part has a name, a function of the circuit and the
bytecode (the nodes and their uses of `Middle.Proof.Parts.Decode`, and `sigmaOf`, `layoutOf`, `fixedOf`), and
**`setup_new`** says that a setup of the circuit is made of these parts.
-/

open LeanPCS

@[expose] public section

namespace Middle.Proof

open Spec.Field Spec.Middle Middle.Statement
open LeanPCS.Spec.VerifierCircuit (Circuit Ext Record Gate Permutation)
open LeanPCS.Spec.Pi1 (log2Ceil bCoefficients)

variable (c : Circuit) (bytecode : List UInt64)

/-- The shuffle number of each row of a half of the record table. -/
def halfLevels : List ℕ :=
  (c.shuffles.toList.zipIdx.flatMap fun (s, level) ↦ List.replicate s.src.length level).rightpad
    (2 ^ recordVars c) c.shuffles.toList.length

/-- `σ` on the uses so far, and the first and the last use of each node. -/
def chainOf : Array ℕ × List (Node × ℕ × ℕ) :=
  (usesOf c).foldl (fun (sigma, ends) (position, node) ↦
    match ends.lookup node with
    | some (first, last) =>
      (sigma.set! last position, ends.map fun e ↦ if e.1 == node then (node, first, position) else e)
    | none => (sigma, ends ++ [(node, position, position)])) (Array.range (placed c).2, ([] : List (Node × ℕ × ℕ)))

/-- `σ`, each use to the next use of its node. -/
def sigmaOf : Array ℕ := (chainOf c).2.foldl (fun sigma (_, first, last) ↦ sigma.set! last first) (chainOf c).1

/-- The raw lanes. -/
def rawOf : List Column :=
  (List.range Spec.Middle.ports).map fun l ↦
    (⟨Spec.Middle.c1, (packsOf c).bWords + (l <<< ((packsOf c).log + 4)), (packsOf c).log + 4⟩ : Column)

/-- The sizes of the columns of `C1`. -/
def c1Sizes : List ℕ :=
  List.replicate Spec.Middle.ports ((packsOf c).log + 4) ++ List.replicate 12 (gateVarsOf c) ++
    List.replicate 3 (packVars c) ++ List.replicate 6 (recordVars c + 1) ++ [recordVars c]

/-- The columns of `C1` and their end. -/
def c1Placed : List Column × ℕ :=
  place Spec.Middle.c1 ((packsOf c).bWords + (1 <<< ((packsOf c).log + 4 + 6))) (c1Sizes c)

/-- Three limb columns from `at_` on. -/
def limbsFrom (columns : List Column) (at_ : ℕ) : Limbs := (columns.drop at_).take 3

/-- The variables of each copy block. -/
def blockVars : List ℕ := ((allLists c).take (copyLists c).length).map (·.1)

/-- The sizes of the columns of `C2`. -/
def c2Sizes : List ℕ :=
  (blockVars c).flatMap (List.replicate 6) ++ List.replicate 6 (recordVars c) ++ List.replicate 3 (gateVarsOf c)

/-- The columns of `C2` and their end. -/
def c2Placed : List Column × ℕ := place Spec.Middle.c2 0 (c2Sizes c)

/-- The sizes of the columns of `F`. -/
def fSizes : List ℕ :=
  blockVars c ++ List.replicate 3 (constantVars c) ++ List.replicate 4 (gateVarsOf c) ++
    [recordVars c + 1, bits bytecode.length]

/-- The columns of `F` and their end. -/
def fPlaced : List Column × ℕ := place Spec.Middle.f 0 (fSizes c bytecode)

/-- The value columns of each copy block. -/
def valuesOf : List (List Column) :=
  let c1 := (c1Placed c).1
  (List.range 4).map (fun x ↦ limbsFrom c1 (Spec.Middle.ports + 3 * x)) ++ (c1.take Spec.Middle.ports).map ([·]) ++
    (limbsFrom c1 (Spec.Middle.ports + 12)).map ([·]) ++
    [limbsFrom c1 (Spec.Middle.ports + 12), limbsFrom (fPlaced c bytecode).1 (blockVars c).length,
      [limbsFrom c1 (Spec.Middle.ports + 15), limbsFrom c1 (Spec.Middle.ports + 18)][0]!,
      [limbsFrom c1 (Spec.Middle.ports + 15), limbsFrom c1 (Spec.Middle.ports + 18)][1]!]

/-- The copy blocks. -/
def blocksOf : List Block :=
  (List.range (blockVars c).length).map fun x ↦ ({
    offset := (offsetsOf c)[x]!, vars := (blockVars c)[x]!, value := (valuesOf c bytecode)[x]!,
    sigma := (fPlaced c bytecode).1[x]!
    b := limbsFrom (c2Placed c).1 (6 * x), q := limbsFrom (c2Placed c).1 (6 * x + 3) } : Block)

/-- Writes the coefficients in basis `B` of a column's values. -/
def writeColumn (words : Array K) (column : Column) (values : List K) : Array K :=
  (bCoefficients column.vars values.toArray).zipIdx.foldl (fun words (w, i) ↦ words.set! (column.offset + i) w) words

/-- The tags of `σ` of each copy block. -/
def sigmaValues : List (List K) :=
  (blocksOf c bytecode).map fun block ↦ (List.range (2 ^ block.vars)).map fun i ↦ tag (sigmaOf c)[block.offset + i]!

/-- The words of `F`. -/
def fixedOf : Array K :=
  let f := (fPlaced c bytecode).1
  let blocksCount := (blockVars c).length
  let constantLimbs := limbsFrom f blocksCount
  let masks := (List.range 4).map fun x ↦ f[blocksCount + 3 + x]!
  let (lev, bytecodeColumn) := (f[blocksCount + 7]!, f[blocksCount + 8]!)
  let words := ((blocksOf c bytecode).zip (sigmaValues c bytecode)).foldl
    (fun words (block, tags) ↦ writeColumn words block.sigma tags)
    (Array.replicate (2 ^ stackVars (fPlaced c bytecode).2) 0)
  let words := constantLimbs.zipIdx.foldl (fun words (column, j) ↦ writeColumn words column
    ((List.range (2 ^ constantVars c)).map fun r ↦ K.ofLane (((constantsOf c)[r]?.map (·[j]!)).getD 0))) words
  let maskValues := (List.range 4).map fun x ↦ (List.range (2 ^ gateVarsOf c)).map fun i ↦
    K.ofLane (if let some (.word _) := (allLists c)[x]!.2[i]! then 1 else 0)
  let words := (maskValues.zip masks).foldl (fun words (values, column) ↦ writeColumn words column values) words
  let words := writeColumn words lev (((halfLevels c) ++ (halfLevels c)).map fun l ↦ K.ofLane l.toUInt64)
  bytecode.zipIdx.foldl (fun words (b, i) ↦ words.set! (bytecodeColumn.offset + i) (K.ofLane b)) words

/-- The layout. -/
def layoutOf (root : Spec.Bytes) : Layout where
  packs := packsOf c
  gateVars := gateVarsOf c
  operands := (List.range 4).map fun x ↦ limbsFrom (c1Placed c).1 (Spec.Middle.ports + 3 * x)
  pack := limbsFrom (c1Placed c).1 (Spec.Middle.ports + 12)
  masks := (List.range 4).map fun x ↦ (fPlaced c bytecode).1[(blockVars c).length + 3 + x]!
  quotient := limbsFrom (c2Placed c).1 ((c2Sizes c).length - 3)
  lanes := (c1Placed c).1.take Spec.Middle.ports
  raw := rawOf c
  blocks := blocksOf c bytecode
  records := {
    vars := recordVars c, lev := (fPlaced c bytecode).1[(blockVars c).length + 7]!
    fields := [limbsFrom (c1Placed c).1 (Spec.Middle.ports + 15), limbsFrom (c1Placed c).1 (Spec.Middle.ports + 18)]
    ord := (c1Placed c).1[Spec.Middle.ports + 21]!, offset := (offsetsOf c)[(copyLists c).length]!
    b := limbsFrom (c2Placed c).1 (6 * (blockVars c).length)
    q := limbsFrom (c2Placed c).1 (6 * (blockVars c).length + 3) }
  «public» := (offsetsOf c)[(copyLists c).length + 1]!
  ports := (List.range (portNodes c).length).map fun j ↦ tag (sigmaOf c)[(offsetsOf c)[(copyLists c).length + 1]! + j]!
  bytecode := (fPlaced c bytecode).1[(blockVars c).length + 8]!
  «stacks» := [stackVars (c1Placed c).2, stackVars (c2Placed c).2, stackVars (fPlaced c bytecode).2]
  fixed := root

/-- The setup. -/
def setupOf (shape root : Spec.Bytes) : Setup :=
  { layout := layoutOf c bytecode root
    iv := Id.run (Spec.Chain.chainStateWith Spec.keccakPerm
      (Spec.ascii "leanVM-middle-iv" ++ root ++ shape ++ Spec.keccak256 (serialized c)))
    fixed := fixedOf c bytecode, packed := packedOf c, records := recordsOf c
    levels := halfLevels c ++ halfLevels c, sigma := sigmaValues c bytecode }

/-- `Setup.new` checks the bytecode's length, the ports and the shuffles, then gives `setupOf`. -/
theorem setup_new_eq (shape root : Spec.Bytes) :
    Setup.new c bytecode shape root =
      (do
        guard (bytecode.length = 2 ^ bits bytecode.length)
        guard (c.ports.size = inputPorts + 3 * (bits bytecode.length + 1))
        guard (c.shuffles.all fun s ↦ s.src.length = s.dst.length)
        pure (setupOf c bytecode shape root)) := rfl

/-- **A setup of `c` is made of its parts.** -/
theorem setup_new {shape root : Spec.Bytes} {s : Setup} (h : Setup.new c bytecode shape root = some s) :
    bytecode.length = 2 ^ bits bytecode.length ∧ c.ports.size = inputPorts + 3 * (bits bytecode.length + 1) ∧
      (c.shuffles.all fun s ↦ s.src.length = s.dst.length) ∧ s = setupOf c bytecode shape root := by
  rw [setup_new_eq] at h
  by_cases h1 : bytecode.length = 2 ^ bits bytecode.length
  · by_cases h2 : c.ports.size = inputPorts + 3 * (bits bytecode.length + 1)
    · by_cases h3 : (c.shuffles.all fun s ↦ s.src.length = s.dst.length) = true
      · simp only [guard, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3] at h
        exact ⟨h1, h2, h3, (Option.some.inj h).symm⟩
      · simp only [guard, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3] at h
        exact absurd h (by simp)
    · simp only [guard, ite_eq_left h1, ite_eq_right h2] at h
      exact absurd h (by simp)
  · simp only [guard, ite_eq_right h1] at h
    exact absurd h (by simp)

/-! ## The placed columns -/

/-- Two columns with disjoint words. -/
def ColumnsApart (a b : Column) : Prop := a.offset + 2 ^ a.vars ≤ b.offset ∨ b.offset + 2 ^ b.vars ≤ a.offset

/-- One step of `place`. -/
def placeStep (stack : ℕ) (sizes : Array ℕ) (state : Array Column × ℕ) (i : ℕ) : Array Column × ℕ :=
  let size := 2 ^ sizes[i]!
  let offset := (state.2 + size - 1) / size * size
  (state.1.set! i ⟨stack, offset, sizes[i]!⟩, offset + size)

theorem place_eq (stack start : ℕ) (sizes : List ℕ) : place stack start sizes =
    let r := ((List.range sizes.length).mergeSort fun i j ↦ sizes.toArray[j]! ≤ sizes.toArray[i]!).foldl
      (placeStep stack sizes.toArray) (Array.replicate sizes.length ⟨stack, 0, 0⟩, start)
    (r.1.toList, r.2) := rfl

theorem getElem!_set! {α : Type} [Inhabited α] (a : Array α) (i j : ℕ) (v : α) :
    (a.set! i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  simp only [Array.set!_eq_setIfInBounds, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; by_cases hi : i < a.size <;> simp [hi]
  · simp only [h, ↓reduceIte, false_and]

theorem toList_getElem! {α : Type} [Inhabited α] (a : Array α) (k : ℕ) : a.toList[k]! = a[k]! := by
  simp only [List.getElem!_eq_getElem?_getD, Array.getElem?_toList, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

/-- What the columns placed so far satisfy. -/
def Placed (stack n : ℕ) (sizes : Array ℕ) (done : List ℕ) (state : Array Column × ℕ) : Prop :=
  state.1.size = n ∧ (∀ k ∈ done, state.1[k]!.stack = stack ∧ state.1[k]!.vars = sizes[k]! ∧
    state.1[k]!.offset + 2 ^ sizes[k]! ≤ state.2) ∧
    ∀ k ∈ done, ∀ k' ∈ done, k ≠ k' → ColumnsApart state.1[k]! state.1[k']!

theorem placed_foldl (stack n : ℕ) (sizes : Array ℕ) :
    ∀ (todo done : List ℕ) (state : Array Column × ℕ), (done ++ todo).Nodup → (∀ k ∈ todo, k < n) →
      Placed stack n sizes done state → Placed stack n sizes (done ++ todo) (todo.foldl (placeStep stack sizes) state)
  | [], done, state, _, _, h => by simpa only [List.append_nil, List.foldl_nil] using h
  | i :: todo, done, state, hnd, hlt, ⟨hsize, hk, hap⟩ => by
    rw [List.foldl_cons, show done ++ i :: todo = (done ++ [i]) ++ todo by simp]
    refine placed_foldl stack n sizes todo _ _ (by simpa using hnd) (fun k hk ↦ hlt k (by simp [hk])) ?_
    have hi : i ∉ done := fun h ↦ (List.nodup_append.mp hnd).2.2 i h i List.mem_cons_self rfl
    have hin : i < n := hlt i (by simp only [List.mem_cons, true_or])
    have hround : state.2 ≤ (state.2 + 2 ^ sizes[i]! - 1) / 2 ^ sizes[i]! * 2 ^ sizes[i]! := by
      have := Nat.lt_div_mul_add (a := state.2 + 2 ^ sizes[i]! - 1) (Nat.two_pow_pos sizes[i]!)
      omega
    have hget : ∀ k, (placeStep stack sizes state i).1[k]! = if i = k then
        ⟨stack, (state.2 + 2 ^ sizes[i]! - 1) / 2 ^ sizes[i]! * 2 ^ sizes[i]!, sizes[i]!⟩ else state.1[k]! := by
      intro k
      unfold placeStep
      rw [getElem!_set!]
      simp only [hsize, hin, and_true]
    refine ⟨by simp [placeStep, hsize], fun k hk' ↦ ?_, fun k hk' k' hk'' hne ↦ ?_⟩
    · rw [hget]
      rcases List.mem_append.mp hk' with hk' | hk'
      · rw [ite_eq_right (fun (h : i = k) ↦ hi (h ▸ hk'))]
        obtain ⟨h1, h2, h3⟩ := hk k hk'
        exact ⟨h1, h2, (h3.trans hround).trans (Nat.le_add_right _ _)⟩
      · rw [List.mem_singleton] at hk'
        subst k
        rw [ite_eq_left rfl]
        exact ⟨rfl, rfl, le_rfl⟩
    · rw [hget, hget]
      rcases List.mem_append.mp hk' with hk' | hk' <;> rcases List.mem_append.mp hk'' with hk'' | hk''
      · rw [ite_eq_right (fun (h : i = k) ↦ hi (h ▸ hk')), ite_eq_right (fun (h : i = k') ↦ hi (h ▸ hk''))]
        exact hap k hk' k' hk'' hne
      · rw [List.mem_singleton] at hk''
        subst k'
        rw [ite_eq_right (fun (h : i = k) ↦ hi (h ▸ hk')), ite_eq_left rfl]
        obtain ⟨-, h2, h3⟩ := hk k hk'
        left
        rw [h2]
        exact h3.trans hround
      · rw [List.mem_singleton] at hk'
        subst k
        rw [ite_eq_left rfl, ite_eq_right (fun (h : i = k') ↦ hi (h ▸ hk''))]
        obtain ⟨-, h2, h3⟩ := hk k' hk''
        right
        rw [h2]
        exact h3.trans hround
      · rw [List.mem_singleton] at hk' hk''
        exact absurd (hk'.trans hk''.symm) hne

/-- **The placed columns** have their sizes, end before the end, and are apart. -/
theorem place_spec (stack start : ℕ) (sizes : List ℕ) :
    (place stack start sizes).1.length = sizes.length ∧
      (∀ k < sizes.length, (place stack start sizes).1[k]!.stack = stack ∧
        (place stack start sizes).1[k]!.vars = sizes[k]! ∧
        (place stack start sizes).1[k]!.offset + 2 ^ sizes[k]! ≤ (place stack start sizes).2) ∧
      ∀ k < sizes.length, ∀ k' < sizes.length, k ≠ k' →
        ColumnsApart (place stack start sizes).1[k]! (place stack start sizes).1[k']! := by
  rw [place_eq]
  dsimp only
  set order := (List.range sizes.length).mergeSort fun i j ↦ sizes.toArray[j]! ≤ sizes.toArray[i]!
  have hperm : order.Perm (List.range sizes.length) := List.mergeSort_perm _ _
  have hmem : ∀ k, k ∈ order ↔ k < sizes.length := fun k ↦ by rw [hperm.mem_iff, List.mem_range]
  obtain ⟨hsize, hk, hap⟩ := placed_foldl stack sizes.length sizes.toArray order []
    (Array.replicate sizes.length ⟨stack, 0, 0⟩, start) (by simpa using hperm.nodup_iff.mpr List.nodup_range)
    (fun k hk ↦ (hmem k).mp hk) ⟨by simp only [Array.size_replicate], by simp, by simp⟩
  set r := order.foldl (placeStep stack sizes.toArray) (Array.replicate sizes.length ⟨stack, 0, 0⟩, start)
  simp only [List.nil_append] at hk hap
  have htl : ∀ k, r.1.toList[k]! = r.1[k]! := fun k ↦ toList_getElem! r.1 k
  refine ⟨by simp only [Array.length_toList, hsize], fun k hlt ↦ ?_, fun k hlt k' hlt' hne ↦ ?_⟩
  · rw [htl]
    simpa only [List.getElem!_eq_getElem?_getD, Nat.default_eq_zero,
      List.getElem!_toArray] using hk k ((hmem k).mpr hlt)
  · rw [htl, htl]
    exact hap k ((hmem k).mpr hlt) k' ((hmem k').mpr hlt') hne

/-! ## The blocks of positions -/

/-- The variables of block `b`. -/
def varsAt (b : ℕ) : ℕ :=
  if b < 4 then gateVarsOf c else if b < 54 then (packsOf c).log + 4 else if b < 58 then packVars c
  else if b = 58 then constantVars c else if b < 61 then recordVars c + 1 else if b = 61 then recordVars c
  else bits (portNodes c).length

/-- The node of row `i` of block `b`. -/
def nodeAt (b i : ℕ) : Option Node :=
  if b < 4 then c.gates[i]?.map fun g ↦ (nodesOf c).node (operandOf g b) true
  else if b < 54 then c.permutations[i]?.map fun call ↦ (nodesOf c).word (laneOf call (b - 4))
  else if b < 57 then (packedOf c)[i]?.map fun t ↦ (nodesOf c).word t[b - 54]!
  else if b = 57 then (packedIdsOf c)[i]?.map .element
  else if b = 58 then (constantsOf c)[i]?.map .constant
  else if b < 61 then ((recordsOf c).getD i none).map fun (x, y) ↦ (nodesOf c).node (if b = 59 then x else y) false
  else if b = 61 then none
  else (portNodes c)[i]?

/-- The gates fit the least height of the gate table. -/
theorem gates_le_gateFloor : c.gates.size ≤ 2 ^ gateFloorOf c :=
  (le_two_pow_bits _).trans (Nat.pow_le_pow_right two_pos (le_max_left _ _))

/-- The gate table is at least as high as its least height. -/
theorem gateFloor_le_gateVars : gateFloorOf c ≤ gateVarsOf c := le_max_of_le_left (le_max_left _ _)

/-- The pack table is not higher than the gate table. -/
theorem packVars_le_gateVars : packVars c ≤ gateVarsOf c := le_max_of_le_left (le_max_right _ _)

/-- The constants' block is not higher than the gate table. -/
theorem constantVars_le_gateVars : constantVars c ≤ gateVarsOf c := le_max_right _ _

/-- Empty rows pad a block of `2^a` rows to `2^b` rows if its rows from `2^a` on are empty. -/
theorem rowsOf_rightpad {a b : ℕ} (hab : a ≤ b) {node : ℕ → Option Node} (hnode : ∀ i, 2 ^ a ≤ i → node i = none) :
    (rowsOf a node).2.rightpad (2 ^ b) none = (rowsOf b node).2 := by
  have hpow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right two_pos hab
  refine List.ext_getElem (by simp [rowsOf, hpow]) fun i h1 h2 ↦ ?_
  simp only [rowsOf, List.rightpad, List.getElem_append, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range, List.getElem_replicate]
  split_ifs with h
  · rfl
  · exact (hnode i (by omega)).symm

theorem nodeLists_length : (nodeLists c).length = 58 := by
  simp [nodeLists, Spec.Middle.ports]

theorem copyLists_length : (copyLists c).length = 61 := by
  simp [copyLists, nodeLists_length, recordLists]

/-- The blocks of the gate operands have the rows of the gates at the height of the gate table. -/
theorem copyLists_getElem?_gate {x : ℕ} (hx : x < 4) :
    (copyLists c)[x]? = some (rowsOf (gateVarsOf c) (nodeAt c x)) := by
  have hnode : (nodeLists c)[x]? = some (rowsOf (gateFloorOf c) (nodeAt c x)) := by
    simp [nodeLists, List.getElem?_append, hx, nodeAt, rowsOf]
  have hpad := rowsOf_rightpad (gateFloor_le_gateVars c) (node := nodeAt c x) fun i hi ↦ by
    have := gates_le_gateFloor c
    simp only [nodeAt, hx, ↓reduceIte, getElem?_neg c.gates i (by omega), Option.map_none]
  rw [copyLists, List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by simp only [List.length_map, List.length_take, nodeLists_length]; omega),
    List.getElem?_map, List.getElem?_take_of_lt hx, hnode, Option.map_some]
  exact congrArg some (Prod.ext rfl hpad)

/-- Past the blocks of the gate operands, the copy blocks are those of `nodeLists`, the constants' block and the
record table's blocks. -/
theorem copyLists_getElem?_of_le {b : ℕ} (hb : 4 ≤ b) (R : List (ℕ × List (Option Node))) : (copyLists c ++ R)[b]? =
    (nodeLists c ++ [rowsOf (constantVars c) fun r ↦ (constantsOf c)[r]?.map .constant] ++ recordLists c ++ R)[b]? := by
  have h4 : ((nodeLists c).take 4).length = 4 := by simp [nodeLists_length]
  conv_rhs => rw [← List.take_append_drop 4 (nodeLists c)]
  simp only [copyLists, List.append_assoc]
  rw [List.getElem?_append_right (by rw [List.length_map, h4]; exact hb), List.length_map]
  conv_rhs => rw [List.getElem?_append_right (by rw [h4]; exact hb)]

theorem allLists_length : (allLists c).length = 63 := by
  simp only [allLists, List.length_append, copyLists_length, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]

/-- **Block `b`** has `2^varsAt b` rows with the nodes `nodeAt b`. -/
theorem allLists_getElem? {b : ℕ} (hb : b < 63) :
    (allLists c)[b]? = some (rowsOf (varsAt c b) (nodeAt c b)) := by
  rcases lt_or_ge b 4 with h | h
  · rw [allLists, List.getElem?_append_left (by rw [copyLists_length]; omega),
      copyLists_getElem?_gate c h]
    simp only [varsAt, h, ↓reduceIte]
  rw [allLists, copyLists_getElem?_of_le c h]
  simp only [nodeLists, recordLists, List.getElem?_append, List.length_append, List.length_map,
    List.length_range, List.length_cons, List.length_nil, Spec.Middle.ports]
  rcases (show (4 ≤ b ∧ b < 54) ∨ (54 ≤ b ∧ b < 57) ∨ b = 57 ∨ b = 58 ∨ (59 ≤ b ∧ b < 61) ∨ b = 61 ∨
    b = 62 by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | ⟨h1, h2⟩ | rfl | rfl
  · obtain ⟨l, rfl⟩ : ∃ l, b = 4 + l := ⟨b - 4, by omega⟩
    simp only [Nat.reduceMul, Nat.reduceAdd, zero_add, show 4 + l < 61 by omega, ↓reduceIte, show 4 + l < 59 by omega,
      show 4 + l < 58 by omega, show 4 + l < 57 by omega, h2, add_lt_iff_neg_left, not_lt_zero, rowsOf,
      add_tsub_cancel_left, List.length_map, List.length_range, show l < 50 by omega, getElem?_pos, List.getElem_map,
      List.getElem_range, varsAt, Option.some.injEq, Prod.mk.injEq, List.map_inj_left, List.mem_range, nodeAt,
      implies_true, and_self]
  · obtain ⟨l, rfl⟩ : ∃ l, b = 54 + l := ⟨b - 54, by omega⟩
    simp only [Nat.reduceMul, Nat.reduceAdd, zero_add, show 54 + l < 61 by omega, ↓reduceIte, show 54 + l < 59 by omega,
      show 54 + l < 58 by omega, h2, show ¬54 + l < 54 by omega, rowsOf, add_tsub_cancel_left, List.length_map,
      List.length_range, show l < 3 by omega, getElem?_pos, List.getElem_map, List.getElem_range, getElem!_pos, varsAt,
      show ¬54 + l < 4 by omega, Option.some.injEq, Prod.mk.injEq, List.map_inj_left, List.mem_range, nodeAt,
      implies_true, and_self]
  · simp only [Nat.reduceMul, Nat.reduceAdd, zero_add, Nat.reduceLT, ↓reduceIte, Nat.lt_add_one, lt_self_iff_false,
      rowsOf, tsub_self, List.length_cons, List.length_nil, Order.lt_one_iff, getElem?_pos, List.getElem_cons_zero,
      varsAt, Option.some.injEq, Prod.mk.injEq, List.map_inj_left, List.mem_range, nodeAt, implies_true, and_self]
  · simp only [Nat.reduceMul, Nat.reduceAdd, zero_add, Nat.reduceLT, ↓reduceIte, Nat.lt_add_one, lt_self_iff_false,
      rowsOf, tsub_self, List.length_cons, List.length_nil, Order.lt_one_iff, getElem?_pos, List.getElem_cons_zero,
      varsAt, Option.some.injEq, Prod.mk.injEq, List.map_inj_left, List.mem_range, nodeAt, Nat.succ_ne_self,
      implies_true, and_self]
  · obtain ⟨l, rfl⟩ : ∃ l, b = 59 + l := ⟨b - 59, by omega⟩
    have hl2 : l < 2 := by omega
    interval_cases l <;> simp [varsAt, nodeAt, rowsOf]
  · simp only [varsAt, rowsOf]
    rw [show nodeAt c 61 = fun _ ↦ none from funext fun i ↦ by simp [nodeAt], List.map_const', List.length_range]
    simp only [Nat.reduceMul, Nat.reduceAdd, zero_add, lt_self_iff_false, ↓reduceIte, tsub_self, List.length_cons,
      List.length_nil, Order.lt_two_iff, zero_le, getElem?_pos, List.getElem_cons_zero, Nat.reduceLT, Nat.reduceEqDiff]
  · simp only [Nat.reduceMul, Nat.reduceAdd, zero_add, Nat.reduceLT, ↓reduceIte, rowsOf, Nat.reduceSub,
      List.length_cons, List.length_nil, Order.lt_two_iff, Std.le_refl, getElem?_pos, List.getElem_cons_succ,
      List.getElem_cons_zero, varsAt, Nat.reduceEqDiff, Nat.succ_ne_self, Option.some.injEq, Prod.mk.injEq,
      List.map_inj_left, List.mem_range, nodeAt, implies_true, and_self]

end Middle.Proof

end
