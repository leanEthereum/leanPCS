module

public import Pi1.Proof.WitnessRead

/-!
# The gates, the permutations, the pins and the ports

Each operand of a gate reads the gate table's value at its row (`gate_operand`), a word operand in `K` by its mask
(`word_operand`). Each lane of a call reads the raw lane of the Keccak table (`lane_read`). So the gates, the
permutations, the pins and the ports hold on the witness (**`gates_hold`**, **`permutations_hold`**, **`pins_hold`**,
**`ports_hold`**).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Pi1.Statement LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit Ext Record Gate Permutation readExt words)

theorem operand_some {y : Ext} {gate : Bool} {nodes : Nodes} (hy : HasNode y gate nodes) :
    nodes.operand y gate = some (nodes.node y gate) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hy
  simp only [hn, Nodes.node, Option.getD_some]

theorem gate_row {c : Circuit} {i : ℕ} (hi : i < c.gates.size) : i < 2 ^ gateVarsOf c :=
  lt_of_lt_of_le hi ((gates_le_gateFloor c).trans (Nat.pow_le_pow_right two_pos (gateFloor_le_gateVars c)))

theorem nodeAt_gate {c : Circuit} {i : ℕ} (hi : i < c.gates.size) {x : ℕ} (hx : x < 4) :
    nodeAt c x i = some ((nodesOf c).node (operandOf c.gates[i] x) true) := by
  simp only [nodeAt, hx, ↓reduceIte, hi, getElem?_pos, Option.map_some]

theorem allLists_row {c : Circuit} {b i : ℕ} (hb : b < 63) (hi : i < 2 ^ varsAt c b) :
    (allLists c)[b]!.2[i]! = nodeAt c b i := by
  have hrow : (allLists c)[b]! = rowsOf (varsAt c b) (nodeAt c b) := by
    simp only [List.getElem!_eq_getElem?_getD, allLists_getElem? c hb, Option.getD_some]
  simp only [hrow, rowsOf, List.length_map, List.length_range, hi, getElem!_pos, List.getElem_map, List.getElem_range]

theorem gate_word_packed {c : Circuit} {g : Gate} (hg : g ∈ c.gates) {x : ℕ} (hx : x < 4) {cell : ℕ}
    (hn : (nodesOf c).operand (operandOf g x) true = some (.word cell)) : cell ∈ packWords c (nodesOf c) := by
  simp only [packWords, List.mem_append, List.mem_flatMap, List.mem_filterMap]
  right
  exact ⟨g, by simpa only [Array.mem_toList_iff] using hg, operandOf g x, operandOf_mem hx, by simp only [hn]⟩

theorem calls_eq (c : Circuit) : (packsOf c).calls = 2 ^ ((packsOf c).log + 4) := by
  rw [Keccak.Packs.calls, Keccak.pack, pow_add, mul_comm]
  rfl

theorem permutations_le_tableCalls (c : Circuit) : c.permutations.size ≤ (packsOf c).tableCalls :=
  le_tableCalls_forCalls _

theorem permutations_le_calls (c : Circuit) : c.permutations.size ≤ (packsOf c).calls :=
  (permutations_le_tableCalls c).trans (tableCalls_le_calls _ (three_le_log_forCalls _))

theorem nodeAt_lane {c : Circuit} {i : ℕ} (hi : i < c.permutations.size) {l : ℕ} (hl : l < 50) :
    nodeAt c (4 + l) i = some ((nodesOf c).word (laneOf c.permutations[i] l)) := by
  simp only [nodeAt, add_lt_iff_neg_left, not_lt_zero, ↓reduceIte, show 4 + l < 54 by omega, add_tsub_cancel_left, hi,
    getElem?_pos, Option.map_some]

theorem lane_slot {c : Circuit} {call : Permutation} (hcall : call ∈ c.permutations) {l : ℕ} (hl : l < 50) :
    laneOf call l ∈ c.slots ∧ laneOf call l ∈ packWords c (nodesOf c) := by
  have hmem : laneOf call l ∈ call.input.toList ++ call.output.toList := by
    unfold laneOf
    split_ifs with h25
    · refine List.mem_append_left _ ?_
      rw [getElem!_pos _ l h25]
      exact Vector.mem_toList_iff.mpr (Vector.getElem_mem _)
    · refine List.mem_append_right _ ?_
      rw [getElem!_pos _ (l - 25) (by omega)]
      exact Vector.mem_toList_iff.mpr (Vector.getElem_mem _)
  have hcall' : call ∈ c.permutations.toList := by simpa only [Array.mem_toList_iff] using hcall
  constructor
  · simp only [Circuit.slots, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl (Or.inr ⟨call, hcall', List.mem_append.mp hmem⟩))
  · simp only [packWords, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl (Or.inl ⟨call, hcall', List.mem_append.mp hmem⟩))

/-- Raw lane `l` starts at row `l · calls` after the tables' words. -/
theorem raw_column (c : Circuit) {l : ℕ} (hl : l < 50) : (rawOf c).getD l default =
    ⟨Spec.Pi1.c1, (packsOf c).bWords + l * (packsOf c).calls, (packsOf c).log + 4⟩ := by
  simp only [rawOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show l < Spec.Pi1.ports by simp only [Spec.Pi1.ports, Nat.reduceMul]; omega),
    Option.map_some, Option.getD_some]
  rw [Nat.shiftLeft_eq, calls_eq]

/-- Row `t` of part `k` of a flattened list is its row `o_k + t`. -/
theorem flatMap_getElem? {α β : Type} (l : List β) (f : β → List α) {k t : ℕ} (hk : k < l.length)
    (ht : t < (f l[k]).length) : (l.flatMap f)[((l.take k).flatMap f).length + t]? = (f l[k])[t]? := by
  have hsplit : l.flatMap f = (l.take k).flatMap f ++ (f l[k] ++ (l.drop (k + 1)).flatMap f) := by
    rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons hk, ← List.flatMap_append, List.take_append_drop]
  rw [hsplit, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left ht]

/-- Row `3 e + t` of a flattened list of triples is row `t` of triple `e`. -/
theorem flatMap_three {α β : Type} (l : List β) (f : β → List α) (hf : ∀ b, (f b).length = 3) {e t : ℕ}
    (he : e < l.length) (ht : t < 3) : (l.flatMap f)[3 * e + t]? = (f l[e])[t]? := by
  have ho : ((l.take e).flatMap f).length = 3 * e := by
    simp only [List.length_flatMap, hf, List.map_take, List.map_const', List.take_replicate, he.le, inf_of_le_left,
      List.sum_replicate, smul_eq_mul, mul_comm]
  rw [← ho, flatMap_getElem? l f he (by rw [hf]; exact ht)]

theorem operand_false {nodes : Nodes} {x : Ext} {n : Node} (hn : nodes.operand x false = some n) (cell : ℕ) :
    n ≠ .word cell := by
  rcases operand_cases hn with ⟨v, rfl, -⟩ | ⟨-, h, -⟩ | ⟨e, rfl, -⟩ <;> simp_all

theorem portNodes_length {c : Circuit} {m : ℕ} (hsize : c.ports.size = inputPorts + 3 * m) :
    (portNodes c).length = inputPorts + m := by
  simp only [portNodes, inputPorts, List.map_take, elementCellsOf, hsize, add_tsub_cancel_left, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, mul_div_cancel_left₀, List.map_map, List.length_append, List.length_take,
    List.length_map, Array.length_toList, le_add_iff_nonneg_right, zero_le, inf_of_le_left, List.length_range]

theorem portNodes_input {c : Circuit} {j : ℕ} (hj : j < inputPorts) (hsize : inputPorts ≤ c.ports.size) :
    (portNodes c)[j]? = some ((nodesOf c).word c.ports[j]!) := by
  rw [portNodes, List.getElem?_append_left (by simp [hj]; omega)]
  simp only [List.map_take, List.length_take, List.length_map, Array.length_toList, lt_min_iff, hj,
    show j < c.ports.size by omega, and_self, getElem?_pos, List.getElem_take, List.getElem_map, Array.getElem_toList,
    getElem!_pos]

theorem portNodes_element {c : Circuit} {e : ℕ} (he : e < (elementCellsOf c).length) :
    (portNodes c)[inputPorts + e]? = some ((nodesOf c).node (elementCellsOf c)[e] false) := by
  have hle : inputPorts ≤ c.ports.size := by
    by_contra hlt
    simp only [elementCellsOf, show c.ports.size - inputPorts = 0 by omega, Nat.zero_div, List.range_zero, List.map_nil,
      List.length_nil, not_lt_zero] at he
  rw [portNodes, List.getElem?_append_right (by simp [inputPorts])]
  simp only [inputPorts, List.map_take, List.length_take, List.length_map, Array.length_toList,
    show min 4 c.ports.size = 4 by simp [inputPorts] at hle; omega, add_tsub_cancel_left, he, getElem?_pos,
    List.getElem_map]

variable {c : Circuit} {bytecode : List UInt64} {L : Layout} {W : ℕ → ℕ → K} {ports : List E} {σ : ℕ → ℕ}
  (h : Tables c bytecode L W ports σ)
include h

theorem tables_gateVars : L.gateVars = gateVarsOf c := by
  rw [h.layoutEq]
  unfold layoutOf
  dsimp only

theorem tables_operand {x : ℕ} (hx : x < 4) : L.operands.getD x [] = [(c1Placed c).1[Spec.Pi1.ports + 3 * x]!,
    (c1Placed c).1[Spec.Pi1.ports + 3 * x + 1]!, (c1Placed c).1[Spec.Pi1.ports + 3 * x + 2]!] := by
  rw [tables_operands h, ← limbsFrom_eq _ (by rw [c1Placed_length]; simp [Spec.Pi1.ports]; omega)]
  simp only [List.getD_eq_getElem?_getD, List.length_map, List.length_range, hx, getElem?_pos, List.getElem_map,
    List.getElem_range, Option.getD_some]

/-- **A word operand has a value in `K`.** Its mask is one, so its second and third limbs are zero. -/
theorem word_operand {i : ℕ} (hi : i < c.gates.size) {x : ℕ} (hx : x < 4) {cell : ℕ}
    (hn : (nodesOf c).node (operandOf c.gates[i] x) true = .word cell) :
    ∃ k, limbsAt (fun g x ↦ ofK (W g x)) (L.operands.getD x []) (ofK (tag i)) = ofK k := by
  have hi' := gate_row hi
  have hmask := (h.gateHolds i (by rw [tables_gateVars h]; exact hi')).2 x hx
  have hvars : (fPlaced c bytecode).1[64 + x]!.vars = gateVarsOf c := by
    rw [fPlaced_vars c bytecode (by omega)]
    simp only [show ¬64 + x < 61 by omega, ↓reduceIte, show ¬64 + x < 64 by omega, show 64 + x < 68 by omega]
  have hvx : varsAt c x = gateVarsOf c := by simp only [varsAt, hx, ↓reduceIte]
  have hone : polyAt (fun g x ↦ ofK (W g x)) (L.masks.getD x default) (ofK (tag i)) = 1 := by
    rw [tables_masks h]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx, Option.map_some, Option.getD_some]
    rw [polyAt_setupFixed c bytecode h.bytecodeSize W h.fixedWords (by omega) (fixed_vars h (by omega))
      (by rw [hvars]; exact hi')]
    simp only [fixedColumn, maskColumn, show ¬ 64 + x < 61 by omega, show ¬ 64 + x < 64 by omega,
      show 64 + x < 68 by omega, ite_false, ite_true, Nat.add_sub_cancel_left]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi', Option.map_some,
      Option.getD_some, allLists_row (show x < 63 by omega) (show i < 2 ^ varsAt c x by rw [hvx]; exact hi'),
      nodeAt_gate hi hx, hn]
    exact ofK_one
  dsimp only at hmask
  rw [tables_operand h hx] at hmask ⊢
  have h1 := hmask 1 (by simp only [List.mem_cons, OfNat.one_ne_ofNat, List.not_mem_nil, or_self, or_false])
  have h2 := hmask 2 (by simp only [List.mem_cons, OfNat.ofNat_ne_one, List.not_mem_nil, or_false, or_true])
  simp only [hone, one_mul, List.getD_cons_succ, List.getD_cons_zero, polyAt_ofK] at h1 h2
  rw [limbsAt_three, ofK_injective (h1.trans ofK_zero.symm), ofK_injective (h2.trans ofK_zero.symm)]
  exact ⟨_, rfl⟩

/-- **Operand `x` of gate `i` reads the gate table's value** of the operand at `ω_i`. -/
theorem gate_operand {i : ℕ} (hi : i < c.gates.size) {x : ℕ} (hx : x < 4) :
    readExt (fun k ↦ (witnessOf c L W ports).getD k 0) (operandOf c.gates[i] x) =
      limbsAt (fun g x ↦ ofK (W g x)) (L.operands.getD x []) (ofK (tag i)) := by
  have hg : c.gates[i] ∈ c.gates := Array.getElem_mem hi
  have hnode := operand_some (nodesOf_gate c hg hx)
  have hvx : varsAt c x = gateVarsOf c := by simp only [varsAt, hx, ↓reduceIte]
  have hi' : i < 2 ^ varsAt c x := by rw [hvx]; exact gate_row hi
  have hu := (mem_usesOf c).mpr ⟨x, by omega, i, hi', nodeAt_gate hi hx, rfl⟩
  have hV : positionValue L (fun g x ↦ ofK (W g x)) ports ((offsetsOf c)[x]! + i) =
      limbsAt (fun g x ↦ ofK (W g x)) (L.operands.getD x []) (ofK (tag i)) := by
    rw [value_block h (by omega) hi', valuesOf_gate c bytecode hx, tables_operands h]
    simp only [List.getD_eq_getElem?_getD, List.length_map, List.length_range, hx, getElem?_pos, List.getElem_map,
      List.getElem_range, Option.getD_some]
  rw [← hV]
  refine readExt_use h hnode hu (fun hw ↦ ⟨gate_word_packed hg hx (hw ▸ hnode), ?_⟩)
    fun j ↦ h.wellFormed.1 _ (List.mem_append_left _ (gate_cell_slot c hg hx
      (Vector.mem_toList_iff.mpr (Vector.getElem_mem j.isLt))))
  rw [hV]
  exact word_operand h hi hx hw

/-- **The gates hold** on the witness. -/
theorem gates_hold : ∀ g ∈ c.gates, g.Holds fun k ↦ (witnessOf c L W ports).getD k 0 := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hg
  have hgate := (h.gateHolds i (by rw [tables_gateVars h]; exact gate_row hi)).1
  simp only [← gate_operand h hi (show 0 < 4 by omega), ← gate_operand h hi (show 1 < 4 by omega),
    ← gate_operand h hi (show 2 < 4 by omega), ← gate_operand h hi (show 3 < 4 by omega)] at hgate
  exact (CharTwo.add_eq_zero.mp hgate).symm

/-- **Lane `l` of call `i` reads the raw lane** of the Keccak table. -/
theorem lane_read {i : ℕ} (hi : i < c.permutations.size) {l : ℕ} (hl : l < 50) :
    (witnessOf c L W ports).getD (laneOf c.permutations[i] l) 0 = (rawLane (packsOf c) (W c1) l i).lane := by
  obtain ⟨hslot, hpw⟩ := lane_slot (Array.getElem_mem hi) hl
  have hcell := h.wellFormed.1 _ (List.mem_append_left _ hslot)
  have hv : varsAt c (4 + l) = (packsOf c).log + 4 := by simp [varsAt, show 4 + l < 54 by omega]
  have hi' : i < 2 ^ ((packsOf c).log + 4) := calls_eq c ▸ lt_of_lt_of_le hi (permutations_le_calls c)
  have hu := (mem_usesOf c).mpr ⟨4 + l, by omega, i, by rw [hv]; exact hi', nodeAt_lane hi hl, rfl⟩
  have hlane := h.lanesHold l (by rw [tables_lanes h]; simp [c1Placed_length, Spec.Pi1.ports]; omega) i
    (by rw [tables_packs h]; exact hi')
  have hcol : L.lanes.getD l default = (c1Placed c).1[l]! := by
    rw [tables_lanes h]
    simp only [Spec.Pi1.ports, Nat.reduceMul, List.getD_eq_getElem?_getD, hl, List.getElem?_take_of_lt,
      List.getElem!_eq_getElem?_getD]
  rw [hcol, tables_raw h, raw_column c hl] at hlane
  rw [witnessOf_getD c L W ports hcell, cellWord_word h hcell hpw hu, value_block h (by omega) (by rw [hv]; exact hi'),
    valuesOf_lane c bytecode hl, limbsAt_one, hlane]
  rfl

/-- **The permutations hold** on the witness. -/
theorem permutations_hold : ∀ p ∈ c.permutations, p.Holds fun k ↦ (witnessOf c L W ports).getD k 0 := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hp
  have hin : c.permutations[i].input.map (fun k ↦ (witnessOf c L W ports).getD k 0) = input (packsOf c) (W c1) i := by
    ext l hl
    rw [Vector.getElem_map, input, Vector.getElem_ofFn, ← lane_read h hi (show l < 50 by omega)]
    simp only [Array.getD_eq_getD_getElem?, laneOf, hl, ↓reduceIte, getElem!_pos]
  have hout : c.permutations[i].output.map (fun k ↦ (witnessOf c L W ports).getD k 0) =
      output (packsOf c) (W c1) i := by
    ext l hl
    rw [Vector.getElem_map, output, Vector.getElem_ofFn, ← lane_read h hi (show 25 + l < 50 by omega)]
    simp only [Array.getD_eq_getD_getElem?, laneOf, add_lt_iff_neg_left, not_lt_zero, ↓reduceIte, add_tsub_cancel_left,
      hl, getElem!_pos]
  unfold Permutation.Holds
  rw [hin, hout]
  exact h.keccakHolds i (lt_of_lt_of_le hi (permutations_le_tableCalls c))

/-- **The pins hold** on the witness. -/
theorem pins_hold : ∀ pin ∈ c.constants, (witnessOf c L W ports).getD pin.1 0 = pin.2 := fun _ hpin ↦ by
  rw [witnessOf_getD c L W ports (pin_cell h hpin), cellWord_pin h hpin]

/-- **A node of a record field or an element port reads its value** at a use. -/
theorem read_false {x : Ext} (hx : HasNode x false (nodesOf c)) {p : ℕ}
    (hu : (p, (nodesOf c).node x false) ∈ usesOf c) (hcells : ∀ j : Fin 3, x[j] < c.cells) :
    readExt (fun k ↦ (witnessOf c L W ports).getD k 0) x = positionValue L (fun g x ↦ ofK (W g x)) ports p :=
  readExt_use h (operand_some hx) hu (fun hw ↦ absurd hw (operand_false (operand_some hx) _)) hcells

/-- **The public block holds the ports' values.** -/
theorem port_use {j : ℕ} (hj : j < (portNodes c).length) {n : Node} (hn : (portNodes c)[j]? = some n) :
    ((offsetsOf c)[62]! + j, n) ∈ usesOf c ∧
      positionValue L (fun g x ↦ ofK (W g x)) ports ((offsetsOf c)[62]! + j) = ports.getD j 0 := by
  refine ⟨(mem_usesOf c).mpr ⟨62, by omega, j, ?_, by simp [nodeAt, hn], rfl⟩, value_public h hj⟩
  rw [varsAt_public]
  exact lt_of_lt_of_le hj (le_two_pow_bits _)

/-- **The ports hold.** The witness has the ports' words as its public values. -/
theorem ports_hold : c.ports.map (fun k ↦ (witnessOf c L W ports).getD k 0) = portWords ports := by
  have hsize := h.portsSize
  have hnodes := portNodes_length hsize
  have hlen : ports.length = inputPorts + (bits bytecode.length + 1) := by
    rw [h.portsLength, tables_ports_length h, hnodes]
  have hslot : ∀ k < c.ports.size, c.ports[k]! < c.cells := by
    intro k hk
    refine h.wellFormed.1 _ (List.mem_append_left _ ?_)
    simp only [Circuit.slots, List.mem_append]
    refine Or.inr ?_
    rw [getElem!_pos _ k hk]
    exact Array.getElem_mem_toList hk
  have hin : ∀ j < inputPorts, (witnessOf c L W ports).getD c.ports[j]! 0 = (words (ports.getD j 0))[0] := by
    intro j hj
    obtain ⟨hu, hv⟩ := port_use h (by omega) (portNodes_input hj (by omega))
    have hpw : c.ports[j]! ∈ packWords c (nodesOf c) := by
      simp only [packWords, List.mem_append]
      refine Or.inl (Or.inl (Or.inr ?_))
      rw [getElem!_pos _ j (by omega)]
      exact List.mem_take_iff_getElem.mpr ⟨j, by simp [hj]; omega, by simp only [Array.getElem_toList]⟩
    rw [witnessOf_getD c L W ports (hslot j (by omega)), cellWord_word h (hslot j (by omega)) hpw hu, hv]
    rfl
  have hel : ∀ e < bits bytecode.length + 1, ∀ t < 3, (witnessOf c L W ports).getD c.ports[inputPorts + 3 * e + t]! 0 =
      (words (ports.getD (inputPorts + e) 0))[t]! := by
    intro e he t ht
    have he' : e < (elementCellsOf c).length := by simp [elementCellsOf, hsize]; omega
    have hx : (elementCellsOf c)[e] ∈ elementCellsOf c := List.getElem_mem he'
    obtain ⟨hu, hv⟩ := port_use h (by omega) (portNodes_element he')
    have hread := read_false h (nodesOf_element c hx) hu fun j ↦ h.wellFormed.1 _ (List.mem_append_left _
      (element_cell_slot c hx (Vector.mem_toList_iff.mpr (Vector.getElem_mem j.isLt))))
    rw [hv] at hread
    rw [← hread]
    interval_cases t <;> simp [readExt, words, elementCellsOf]
  apply Array.ext'
  rw [Array.toList_map, portWords, List.toList_toArray]
  apply List.ext_getElem (by simp [hsize, hlen, inputPorts]; omega)
  intro k h1 h2
  rw [List.getElem_map]
  by_cases hk : k < inputPorts
  · rw [List.getElem_append_left (by simp [hk, hlen])]
    simp only [List.getElem_map, List.getElem_take, Array.getElem_toList]
    rw [← getElem!_pos c.ports k (by omega), hin k hk, List.getD_eq_getElem]
  · obtain ⟨e, t, ht, rfl⟩ : ∃ e t, t < 3 ∧ k = inputPorts + 3 * e + t := ⟨(k - inputPorts) / 3, (k - inputPorts) % 3,
      Nat.mod_lt _ (by omega), by omega⟩
    have he : e < bits bytecode.length + 1 := by simp [hsize, inputPorts] at h1; omega
    rw [List.getElem_append_right (by simp [hlen, inputPorts]; omega)]
    simp only [List.length_map, List.length_take, show min inputPorts ports.length = inputPorts by omega,
      show inputPorts + 3 * e + t - inputPorts = 3 * e + t by omega, Array.getElem_toList]
    rw [← getElem!_pos c.ports _ (by omega), hel e he t ht, ← Option.some_inj, ← List.getElem?_eq_getElem,
      flatMap_three _ _ (fun _ ↦ Vector.length_toList) (by simp [hlen]; omega) ht]
    simp only [List.getD_eq_getElem?_getD, show inputPorts + e < ports.length by omega, getElem?_pos, Option.getD_some,
      ht, getElem!_pos, List.getElem_drop, Vector.length_toList, Vector.getElem_toList]

end Pi1.Proof

end
