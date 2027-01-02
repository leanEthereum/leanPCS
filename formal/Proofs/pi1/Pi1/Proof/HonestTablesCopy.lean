module

public import Pi1.Proof.HonestTablesWords
public import Pi1.Proof.WitnessGates

/-!
# The honest values of the uses

Each node has an honest value, the word of its cell, its constant, or the cells of its element (`honestValue`). The
pins of a witness give the cells of a constant its words, so an operand reads the honest value of its node
(`honestValue_operand`). In the honest tables each use of a node has the node's honest value (`value_use`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit Ext Gate Permutation)

variable (c : Circuit) (w : Array UInt64)

/-- The cells of an element read as an element of `E`. -/
def cellsValue (x : Ext) : E := E.ofLimbs (cell w x[0]) (cell w x[1]) (cell w x[2])

/-- **The honest value of a node**, the word of its cell, its constant or the cells of its element. -/
def honestValue : Node → E
  | .word i => ofK (cell w i)
  | .constant v => E.ofLimbs (K.ofLane v[0]) (K.ofLane v[1]) (K.ofLane v[2])
  | .element e => cellsValue w (nodesOf c).triples[e]!

theorem operand_eq (g : Gate) {x : ℕ} (hx : x < 4) : operand g x = operandOf g x := by
  interval_cases x <;> rfl

variable {c w} (hpins : ∀ pin ∈ c.constants, w.getD pin.1 0 = pin.2)
include hpins

theorem cell_pin {i : ℕ} {v : UInt64} (h : (nodesOf c).pinned.lookup i = some v) : cell w i = K.ofLane v :=
  congrArg K.ofLane (hpins _ (pin_of_lookup h))

/-- **A word node has the word of its cell.** -/
theorem honestValue_word (i : ℕ) : honestValue c w ((nodesOf c).word i) = ofK (cell w i) := by
  unfold Nodes.word
  split
  · next v hv =>
    rw [cell_pin hpins hv]
    rfl
  · rfl

/-- **An operand reads the honest value of its node.** -/
theorem honestValue_operand {y : Ext} {gate : Bool} {n : Node} (h : (nodesOf c).operand y gate = some n) :
    honestValue c w n = cellsValue w y := by
  rcases operand_cases h with ⟨v, rfl, hv⟩ | ⟨rfl, -, -, h1, h2⟩ | ⟨e, rfl, he, hy⟩
  · have h0 : cell w y[0] = K.ofLane v[0] := cell_pin hpins (hv 0)
    have h1 : cell w y[1] = K.ofLane v[1] := cell_pin hpins (hv 1)
    have h2 : cell w y[2] = K.ofLane v[2] := cell_pin hpins (hv 2)
    rw [cellsValue, h0, h1, h2]
    rfl
  · rw [cellsValue, cell_pin hpins h1, cell_pin hpins h2]
    rfl
  · rw [honestValue, getElem!_pos _ e he, hy]

omit hpins

/-! ## The honest tables -/

variable {bytecode : List UInt64} {shape root : Spec.Bytes} {s : Setup} (hs : s = setupOf c bytecode shape root)
include hs

/-- **A copy block has at most `36` variables** in a copy layout. -/
theorem block_vars_le {S : ℕ → ℕ → E} {σ : ℕ → ℕ} (hcl : CopyLayout s.layout S σ) {x : ℕ} (hx : x < 61) :
    varsAt c x ≤ 36 := by
  subst hs
  have hmem : ((blockAt c bytecode x).offset, (blockAt c bytecode x).offset + 2 ^ (blockAt c bytecode x).vars) ∈
      ranges (setupOf c bytecode shape root).layout := by
    rw [ranges, setupOf_layout, layoutOf_blocks]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, (mem_blocksOf c bytecode).mpr ⟨x, hx, rfl⟩, rfl⟩)
  have h := hcl.disjoint.2 _ hmem
  rw [blockAt_vars c bytecode hx] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by dsimp only at h; omega)

/-- The value of row `i` of copy block `x` is the block's value at its tag. -/
theorem value_row {S : ℕ → ℕ → E} {ports : List E} (hd : (ranges s.layout).Pairwise Pi1.Proof.Apart) {x i : ℕ}
    (hx : x < 61) (hi : i < 2 ^ varsAt c x) :
    positionValue s.layout S ports ((offsetsOf c)[x]! + i) = limbsAt S (valuesOf c bytecode)[x]! (ofK (tag i)) := by
  subst hs
  rw [setupOf_layout] at hd ⊢
  exact positionValue_block hd S ports (X := blockAt c bytecode x)
    (by rw [layoutOf_blocks]; exact (mem_blocksOf c bytecode).mpr ⟨x, hx, rfl⟩) (by rwa [blockAt_vars c bytecode hx])

/-- Three limb columns of `C1` with the values `g j` read the element of the values. -/
theorem limbsAt_c1Writes {limbs : Limbs} {g : ℕ → ℕ → K} (h3 : limbs.length = 3)
    (hmem : ∀ q ∈ limbs.zipIdx, basisWrite q.1 (g q.2) ∈ c1Writes s c w) {i : ℕ}
    (hv : ∀ col ∈ limbs, col.vars ≤ 36 ∧ i < 2 ^ col.vars) :
    limbsAt (baseStacks s (c1Words s c w)) limbs (ofK (tag i)) = E.ofLimbs (g 0 i) (g 1 i) (g 2 i) :=
  limbsAt_limbOf h3 fun q hq ↦ by
    obtain ⟨col, j⟩ := q
    have hv' := hv col (List.fst_mem_of_mem_zipIdx hq)
    rw [polyAt_c1Write w hs (hmem _ hq) hv'.1 hv'.2]
    have hj : j < 3 := by have := List.snd_lt_of_mem_zipIdx hq; dsimp only at this; omega
    interval_cases j <;> rfl

/-- A column of `F` takes the setup's values at the tags. -/
theorem polyAt_fixed (hb : bytecode.length = 2 ^ bits bytecode.length) (W1 : ℕ → K) {t i : ℕ} (ht : t < 69)
    (hv : (fPlaced c bytecode).1[t]!.vars ≤ 36) (hi : i < 2 ^ (fPlaced c bytecode).1[t]!.vars) :
    polyAt (baseStacks s W1) (fPlaced c bytecode).1[t]! (ofK (tag i)) = ofK (fixedColumn c t)[i]! := by
  subst hs
  exact polyAt_setupFixed c bytecode hb (baseWords _ W1)
    (fun x _ ↦ by show (fixedOf c bytecode).getD x 0 = _; rw [Array.getElem!_eq_getD]; rfl) ht hv hi

/-! ## The value of each use -/

omit hs in
/-- **A raw lane of the honest Keccak trace** is the word of the call's cell. -/
theorem keccak_lane (hperm : ∀ p ∈ c.permutations, p.Holds fun k ↦ w.getD k 0) {i l : ℕ}
    (hi : i < c.permutations.size) (hl : l < 50) :
    honestTrace (packsOf c) (inputsOf c w) ((packsOf c).bWords + l * (packsOf c).calls + i) =
      cell w (laneOf c.permutations[i] l) := by
  have hc := lt_of_lt_of_le hi (permutations_le_tableCalls c)
  have hv := three_le_log_forCalls c.permutations.size
  have hin : inputsOf c w i = c.permutations[i].input.map (w.getD · 0) := by
    simp only [inputsOf, getElem?_pos c.permutations i hi]
  change rawLane (packsOf c) (honestTrace (packsOf c) (inputsOf c w)) l i = _
  by_cases h25 : l < 25
  · have h := Vector.ext_iff.mp (input_honest (packsOf c) (inputsOf c w) hv hc) l h25
    rw [input, Vector.getElem_ofFn, hin, Vector.getElem_map] at h
    rw [laneOf, ite_eq_left h25, getElem!_pos _ l h25]
    exact congrArg K.ofLane h
  · obtain ⟨l, rfl⟩ : ∃ l', l = 25 + l' := ⟨l - 25, by omega⟩
    have hp : c.permutations[i].output.map (w.getD · 0) = LeanVM.Semantics.keccakF1600 (c.permutations[i].input.map
        (w.getD · 0)) := hperm _ (Array.getElem_mem hi)
    have h := Vector.ext_iff.mp (output_honest (packsOf c) (inputsOf c w) hv hc) l (by omega)
    rw [output, Vector.getElem_ofFn, hin, ← hp, Vector.getElem_map] at h
    rw [laneOf, ite_eq_right h25, Nat.add_sub_cancel_left, getElem!_pos _ l (by omega)]
    exact congrArg K.ofLane h

/-- **A lane of `C1`** takes the raw lane of the honest Keccak trace at the tags. -/
theorem polyAt_lane (h36 : (packsOf c).log + 4 ≤ 36) {l i : ℕ} (hl : l < 50) (hi : i < 2 ^ ((packsOf c).log + 4)) :
    polyAt (baseStacks s (c1Words s c w)) (c1Placed c).1[l]! (ofK (tag i)) = ofK (honestTrace (packsOf c)
      (inputsOf c w) ((packsOf c).bWords + l * (packsOf c).calls + i)) := by
  have h72 := c1Placed_length c
  have hp : ((c1Placed c).1[l]!, (rawOf c).getD l default) ∈ s.layout.lanes.zip s.layout.raw := by
    rw [hs, setupOf_layout, layoutOf_lanes, layoutOf_raw, List.mem_iff_getElem]
    refine ⟨l, by simp [rawOf, h72, ports_eq]; omega, ?_⟩
    have h1 := getElem!_pos (c1Placed c).1 l (by omega)
    simp [h1, List.getD_eq_getElem?_getD, rawOf, ports_eq, hl]
  have hmem := mem_c1Writes_lane s c w hp
  have hpacks : s.layout.packs = packsOf c := by rw [hs, setupOf_layout, layoutOf_packs]
  rw [raw_column c hl, hpacks] at hmem
  dsimp only at hmem
  rw [polyAt_c1Write w hs hmem (by rw [c1_vars_lane c hl]; exact h36) (by rw [c1_vars_lane c hl]; exact hi)]

theorem operands_zipIdx {x : ℕ} (hx : x < 4) :
    (limbsFrom (c1Placed c).1 (Spec.Pi1.ports + 3 * x), x) ∈ s.layout.operands.zipIdx := by
  rw [hs, setupOf_layout, layoutOf_operands, List.mk_mem_zipIdx_iff_getElem?]
  simp [hx]

/-- **An operand's limb column** reads the limb of the operand's cells at each row of the gate table. -/
theorem polyAt_operand (h36 : gateVarsOf c ≤ 36) {x j i : ℕ} (hx : x < 4) (hj : j < 3) (hi : i < 2 ^ gateVarsOf c) :
    polyAt (baseStacks s (c1Words s c w)) ((limbsFrom (c1Placed c).1 (Spec.Pi1.ports + 3 * x)).getD j default)
      (ofK (tag i)) = ofK (operandWord c w x j i) := by
  have h72 := c1Placed_length c
  have hlen : (limbsFrom (c1Placed c).1 (Spec.Pi1.ports + 3 * x)).length = 3 := by
    simp [limbsFrom, h72, ports_eq]; omega
  have hq : ((limbsFrom (c1Placed c).1 (Spec.Pi1.ports + 3 * x)).getD j default, j) ∈
      (limbsFrom (c1Placed c).1 (Spec.Pi1.ports + 3 * x)).zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  obtain ⟨k, hk, hcol⟩ := mem_limbsFrom (List.fst_mem_of_mem_zipIdx hq)
  dsimp only at hcol
  have hv : ((limbsFrom (c1Placed c).1 (Spec.Pi1.ports + 3 * x)).getD j default).vars = gateVarsOf c := by
    rw [hcol, c1_vars_gate c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega)]
  exact polyAt_c1Write w hs (mem_c1Writes_operand s c w (operands_zipIdx hs hx) hq) (hv ▸ h36) (hv ▸ hi)

/-- **An operand's limbs** read the operand's cells at each row of the gate table. -/
theorem limbsAt_operand (h36 : gateVarsOf c ≤ 36) {x i : ℕ} (hx : x < 4) (hi : i < 2 ^ gateVarsOf c) :
    limbsAt (baseStacks s (c1Words s c w)) (limbsFrom (c1Placed c).1 (Spec.Pi1.ports + 3 * x)) (ofK (tag i)) =
      E.ofLimbs (operandWord c w x 0 i) (operandWord c w x 1 i) (operandWord c w x 2 i) := by
  have h72 := c1Placed_length c
  refine limbsAt_c1Writes hs (by simp [limbsFrom, h72, ports_eq]; omega)
    (fun q hq ↦ mem_c1Writes_operand s c w (operands_zipIdx hs hx) hq) fun col hcol ↦ ?_
  obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hcol
  rw [c1_vars_gate c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega)]
  exact ⟨h36, hi⟩

variable (hd : (ranges s.layout).Pairwise Pi1.Proof.Apart)
include hd hpins

/-- **A row of the gate table** has the honest value of its operand's node. -/
theorem value_gate (h36 : varsAt c 0 ≤ 36) {x i : ℕ} (hx : x < 4) {g : Gate} (hg : c.gates[i]? = some g) :
    positionValue s.layout (baseStacks s (c1Words s c w)) (portsOf c w) ((offsetsOf c)[x]! + i) =
      honestValue c w ((nodesOf c).node (operandOf g x) true) := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hg
  have hG (x : ℕ) (hx : x < 4) : varsAt c x = gateVarsOf c := by simp only [varsAt, hx, ↓reduceIte]
  rw [value_row hs hd (by omega) (hG x hx ▸ gate_row hi), valuesOf_gate c bytecode hx,
    honestValue_operand hpins (operand_some (nodesOf_gate c (Array.getElem_mem hi) hx)),
    limbsAt_operand hs (hG 0 (by omega) ▸ h36) hx (gate_row hi)]
  simp only [cellsValue, operandWord, getElem?_pos c.gates i hi, Option.map_some, Option.getD_some,
    operand_eq _ hx, vector_toList, List.getD_cons_zero, List.getD_cons_succ]

/-- **A row of a lane's block** has the honest value of the lane's node. -/
theorem value_lane (hperm : ∀ p ∈ c.permutations, p.Holds fun k ↦ w.getD k 0) (h36 : varsAt c 4 ≤ 36) {l i : ℕ}
    (hl : l < 50) {call : Permutation} (hcall : c.permutations[i]? = some call) :
    positionValue s.layout (baseStacks s (c1Words s c w)) (portsOf c w) ((offsetsOf c)[4 + l]! + i) =
      honestValue c w ((nodesOf c).word (laneOf call l)) := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hcall
  have hv (l : ℕ) (hl : l < 50) : varsAt c (4 + l) = (packsOf c).log + 4 := by
    simp only [varsAt, add_lt_iff_neg_left, not_lt_zero, ↓reduceIte, show 4 + l < 54 by omega]
  have hi' : i < 2 ^ ((packsOf c).log + 4) := by
    rw [← calls_eq]; exact lt_of_lt_of_le hi (permutations_le_calls c)
  rw [value_row hs hd (by omega) (by rw [hv l hl]; exact hi'), valuesOf_lane c bytecode hl, limbsAt_one,
    honestValue_word hpins, polyAt_lane hs (hv 0 (by omega) ▸ h36) hl hi', keccak_lane hperm hi hl]

/-- **A row of a limb's block of the pack table** has the honest value of the limb's node. -/
theorem value_packLimb (h36 : varsAt c 54 ≤ 36) {j r : ℕ} (hj : j < 3) {t : Ext} (ht : (packedOf c)[r]? = some t) :
    positionValue s.layout (baseStacks s (c1Words s c w)) (portsOf c w) ((offsetsOf c)[54 + j]! + r) =
      honestValue c w ((nodesOf c).word t[j]!) := by
  have hv (j : ℕ) (hj : j < 3) : varsAt c (54 + j) = packVars c := by
    simp only [varsAt, show ¬54 + j < 4 by omega, ↓reduceIte, show ¬54 + j < 54 by omega, show 54 + j < 58 by omega]
  have hr : r < 2 ^ packVars c :=
    packVars_bound (by simpa [packedOf] using (List.getElem?_eq_some_iff.mp ht).1)
  have h72 := c1Placed_length c
  have hq : ((c1Placed c).1[Spec.Pi1.ports + 12 + j]!, j) ∈ s.layout.pack.zipIdx := by
    rw [hs, setupOf_layout, layoutOf_pack, limbsFrom_eq _ (by rw [h72]; simp [ports_eq]),
      List.mk_mem_zipIdx_iff_getElem?]
    interval_cases j <;> rfl
  have hpk : s.packed = packedOf c := by rw [hs]; rfl
  rw [value_row hs hd (by omega) (by rw [hv j hj]; exact hr), valuesOf_limb c bytecode hj, limbsAt_one,
    honestValue_word hpins, polyAt_c1Write w hs (mem_c1Writes_pack s c w hq)
      (by rw [c1_vars_pack c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega), ← hv 0 (by omega)]; exact h36)
      (by rw [c1_vars_pack c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega)]; exact hr),
    packWord, hpk, ht, Option.map_some, Option.getD_some, vector_toList]
  interval_cases j <;> rfl

omit hpins in
/-- **A row of the pack table** has the honest value of its element. -/
theorem value_packed (h36 : varsAt c 54 ≤ 36) {r e : ℕ} (he : (packedIdsOf c)[r]? = some e) :
    positionValue s.layout (baseStacks s (c1Words s c w)) (portsOf c w) ((offsetsOf c)[57]! + r) =
      honestValue c w (.element e) := by
  have hv : varsAt c 54 = packVars c := by simp only [varsAt, Nat.reduceLT, ↓reduceIte]
  have hv57 : varsAt c 57 = packVars c := by simp only [varsAt, Nat.reduceLT, ↓reduceIte]
  have hr : r < 2 ^ packVars c := packVars_bound (List.getElem?_eq_some_iff.mp he).1
  have h72 := c1Placed_length c
  have hpk : s.packed[r]? = some (nodesOf c).triples[e]! := by
    rw [hs]
    simp [setupOf, packedOf, he]
  rw [value_row hs hd (by omega) (by rw [hv57]; exact hr), show 57 = 57 + 0 from rfl,
    valuesOf_tail c bytecode (by omega), List.getElem!_cons_zero,
    limbsAt_c1Writes hs (g := packWord s w) (by simp [limbsFrom, h72, ports_eq])
      (fun q hq ↦ mem_c1Writes_pack s c w (by rwa [hs, setupOf_layout, layoutOf_pack])) (fun col hcol ↦ ?_)]
  · simp only [honestValue, cellsValue, packWord, hpk, Option.map_some, Option.getD_some, vector_toList,
      List.getD_cons_zero, List.getD_cons_succ]
  · obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hcol
    rw [c1_vars_pack c (by rw [ports_eq]; omega) (by rw [ports_eq]; omega)]
    exact ⟨hv ▸ h36, hr⟩

omit hpins in
/-- **A row of the constants' block** has the constant's honest value. -/
theorem value_constant (hb : bytecode.length = 2 ^ bits bytecode.length) (h36 : varsAt c 58 ≤ 36) {r : ℕ}
    {v : Vector UInt64 3} (hv : (constantsOf c)[r]? = some v) :
    positionValue s.layout (baseStacks s (c1Words s c w)) (portsOf c w) ((offsetsOf c)[58]! + r) =
      honestValue c w (.constant v) := by
  have h58 : varsAt c 58 = constantVars c := by simp only [varsAt, Nat.reduceLT, ↓reduceIte, lt_self_iff_false]
  have hr : r < 2 ^ constantVars c := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hv).1
    ((le_two_pow_bits _).trans (Nat.pow_le_pow_right two_pos (le_max_left _ _)))
  rw [value_row hs hd (by omega) (by rw [h58]; exact hr), show 58 = 57 + 1 from rfl,
    valuesOf_tail c bytecode (by omega), List.getElem!_cons_succ, List.getElem!_cons_zero]
  refine limbsAt_limbOf (by simp [limbsFrom, (fPlaced_spec c bytecode).1]) fun q hq ↦ ?_
  obtain ⟨j, hj, h1, h2⟩ := mem_constantStage c bytecode hq
  have hfv : (fPlaced c bytecode).1[61 + j]!.vars = constantVars c := by
    rw [fPlaced_vars c bytecode (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [h1, h2, polyAt_fixed hs hb _ (by omega) (by rw [hfv, ← h58]; exact h36) (by rw [hfv]; exact hr)]
  simp only [fixedColumn, show ¬61 + j < 61 by omega, show 61 + j < 64 by omega, ↓reduceIte, constantColumn,
    Nat.add_sub_cancel_left, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, hv,
    Option.map_some, Option.getD_some]
  interval_cases j <;> rfl

/-- **A row of a field's block of the record table** has the honest value of the field's node. -/
theorem value_field (h36 : varsAt c 59 ≤ 36) {b x : ℕ} (hb1 : 59 ≤ b) (hb2 : b < 61) (hx : x < 2 ^ (recordVars c + 1))
    {r : Spec.VerifierCircuit.Record} (hr : (recordsOf c).getD x none = some r) :
    positionValue s.layout (baseStacks s (c1Words s c w)) (portsOf c w) ((offsetsOf c)[b]! + x) =
      honestValue c w ((nodesOf c).node (if b = 59 then r.1 else r.2) false) := by
  obtain ⟨k, hk, rfl⟩ : ∃ k < 2, b = 59 + k := ⟨b - 59, by omega, by omega⟩
  have hv : varsAt c (59 + k) = recordVars c + 1 := by
    simp only [varsAt, show ¬59 + k < 4 by omega, ↓reduceIte, show ¬59 + k < 54 by omega, show ¬59 + k < 58 by omega,
      show 59 + k ≠ 58 by omega, show 59 + k < 61 by omega]
  have hmem : some r ∈ recordsOf c := by
    rw [List.getD_eq_getElem?_getD] at hr
    cases h : (recordsOf c)[x]? with
    | none => simp [h] at hr
    | some a => rw [h, Option.getD_some] at hr; exact hr ▸ List.mem_of_getElem? h
  obtain ⟨hn1, hn2⟩ := nodesOf_record c hmem
  have h72 := c1Placed_length c
  obtain ⟨hval, hq⟩ : (valuesOf c bytecode)[59 + k]! = limbsFrom (c1Placed c).1 (65 + 3 * k) ∧
      (limbsFrom (c1Placed c).1 (65 + 3 * k), k) ∈ s.layout.records.fields.zipIdx := by
    rw [hs, setupOf_layout, layoutOf_records, List.mk_mem_zipIdx_iff_getElem?]
    interval_cases k
    · exact ⟨by rw [show 59 + 0 = 57 + 2 from rfl, valuesOf_tail c bytecode (by omega)]; rfl, rfl⟩
    · exact ⟨by rw [show 59 + 1 = 57 + 3 from rfl, valuesOf_tail c bytecode (by omega)]; rfl, rfl⟩
  have hrec : s.records.getD x none = some r := by rw [hs]; exact hr
  rw [value_row hs hd (by omega) (by rw [hv]; exact hx), hval,
    honestValue_operand hpins (operand_some (by split_ifs; exacts [hn1, hn2])),
    limbsAt_c1Writes hs (g := fieldWord s w k) (by simp [limbsFrom, h72]; omega)
      (fun q hq' ↦ mem_c1Writes_field s c w hq hq') (fun col hcol ↦ ?_)]
  · simp only [fieldWord, hrec, Option.map_some, Option.getD_some, cellsValue, vector_toList, List.getD_cons_zero,
      List.getD_cons_succ, show (59 + k = 59) = (k = 0) by simp]
  · obtain ⟨j, hj, rfl⟩ := mem_limbsFrom hcol
    rw [c1_vars_record c (by omega) (by omega)]
    have : varsAt c 59 = recordVars c + 1 := by simp only [varsAt, Nat.reduceLT, ↓reduceIte, Nat.reduceEqDiff]
    exact ⟨this ▸ h36, hx⟩

/-- **A public port** has the honest value of its node. -/
theorem value_port (h2 : c.ports.size = inputPorts + 3 * (bits bytecode.length + 1)) {j : ℕ} {n : Node}
    (hn : (portNodes c)[j]? = some n) :
    positionValue s.layout (baseStacks s (c1Words s c w)) (portsOf c w) ((offsetsOf c)[62]! + j) =
      honestValue c w n := by
  have hj : j < (portNodes c).length := (List.getElem?_eq_some_iff.mp hn).1
  have hpub : s.layout.«public» = (offsetsOf c)[62]! := by rw [hs, setupOf_layout, layoutOf_public]
  have hlen : s.layout.ports.length = (portNodes c).length := by rw [hs, setupOf_layout, layoutOf_ports_length]
  have hplen := portNodes_length h2
  rw [← hpub, positionValue_port hd _ _ (hlen ▸ hj)]
  by_cases h4 : j < inputPorts
  · rw [portNodes_input h4 (by omega)] at hn
    cases hn
    rw [honestValue_word hpins, portsOf, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h4)]
    simp [List.getElem?_range h4]
  · obtain ⟨e, rfl⟩ : ∃ e, j = inputPorts + e := ⟨j - inputPorts, by omega⟩
    have he : e < (elementCellsOf c).length := by simp [elementCellsOf, h2]; omega
    rw [portNodes_element he] at hn
    cases hn
    rw [honestValue_operand hpins (operand_some (nodesOf_element c (List.getElem_mem he))), portsOf,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
    rw [List.getElem?_map, List.getElem?_range (by simpa [elementCellsOf] using he)]
    simp [cellsValue, elementCellsOf]

omit hd in
/-- **Each use of a node has the node's honest value** in the honest tables. -/
theorem value_use (hb : bytecode.length = 2 ^ bits bytecode.length)
    (h2 : c.ports.size = inputPorts + 3 * (bits bytecode.length + 1))
    (hperm : ∀ p ∈ c.permutations, p.Holds fun k ↦ w.getD k 0) {σ : ℕ → ℕ}
    (hcl : CopyLayout s.layout (baseStacks s (c1Words s c w)) σ) {p : ℕ} {n : Node} (hu : (p, n) ∈ usesOf c) :
    positionValue s.layout (baseStacks s (c1Words s c w)) (portsOf c w) p = honestValue c w n := by
  obtain ⟨b, hb63, i, hi, hn, rfl⟩ := (mem_usesOf c).mp hu
  have hd := hcl.disjoint.1
  have h36 (x : ℕ) (hx : x < 61) := block_vars_le hs hcl hx
  rcases (show b < 4 ∨ (4 ≤ b ∧ b < 54) ∨ (54 ≤ b ∧ b < 57) ∨ b = 57 ∨ b = 58 ∨ (59 ≤ b ∧ b < 61) ∨ b = 61 ∨
    b = 62 by omega) with hb4 | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ | rfl | rfl | ⟨hb1, hb2⟩ | rfl | rfl
  · simp only [nodeAt, hb4, ↓reduceIte] at hn
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact value_gate hpins hs hd (h36 0 (by omega)) hb4 hg
  · obtain ⟨l, rfl⟩ : ∃ l, b = 4 + l := ⟨b - 4, by omega⟩
    simp only [nodeAt, show ¬4 + l < 4 by omega, ↓reduceIte, hb2, Nat.add_sub_cancel_left] at hn
    obtain ⟨call, hcall, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact value_lane hpins hs hd hperm (h36 4 (by omega)) (by omega) hcall
  · obtain ⟨j, rfl⟩ : ∃ j, b = 54 + j := ⟨b - 54, by omega⟩
    simp only [nodeAt, show ¬54 + j < 4 by omega, show ¬54 + j < 54 by omega, ↓reduceIte, hb2,
      Nat.add_sub_cancel_left] at hn
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact value_packLimb hpins hs hd (h36 54 (by omega)) (by omega) ht
  · simp only [nodeAt, Nat.reduceLT, ↓reduceIte] at hn
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact value_packed hs hd (h36 54 (by omega)) he
  · simp only [nodeAt, Nat.reduceLT, ↓reduceIte, Nat.reduceEqDiff] at hn
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact value_constant hs hd hb (h36 58 (by omega)) hv
  · have hv : varsAt c b = recordVars c + 1 := by
      simp only [varsAt, show ¬b < 4 by omega, show ¬b < 54 by omega, show ¬b < 58 by omega,
        show b ≠ 58 by omega, hb2, ↓reduceIte]
    simp only [nodeAt, show ¬b < 4 by omega, show ¬b < 54 by omega, show ¬b < 57 by omega, show b ≠ 57 by omega,
      show b ≠ 58 by omega, hb2, ↓reduceIte] at hn
    obtain ⟨⟨x, y⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact value_field hpins hs hd (h36 59 (by omega)) hb1 hb2 (hv ▸ hi) hr
  · simp [nodeAt] at hn
  · simp only [nodeAt, Nat.reduceLT, ↓reduceIte, Nat.reduceEqDiff] at hn
    exact value_port hpins hs hd h2 hn

end Pi1.Proof.Honest

end
