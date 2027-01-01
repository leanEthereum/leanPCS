module

public import Pi1.Proof.WitnessValues

/-!
# The witness of the cells

`Pi1.Statement.witnessOf` gives each cell a word. An operand reads the value of its node at each of its uses
(**`readExt_use`**).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Pi1.Statement LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit Ext Record Gate Permutation readExt words)

variable (c : Circuit) (L : Layout) (W : ℕ → ℕ → K) (ports : List E)

theorem witnessOf_getD {cell : ℕ} (hcell : cell < c.cells) :
    (witnessOf c L W ports).getD cell 0 = cellWord c L W ports cell := by
  simp only [witnessOf, Array.getD_eq_getD_getElem?, Array.size_ofFn, hcell, getElem?_pos, Array.getElem_ofFn,
    Option.getD_some]

variable {c L W ports} {bytecode : List UInt64} {σ : ℕ → ℕ} (h : Tables c bytecode L W ports σ)
include h

theorem nodeValue_eq {p : ℕ} {n : Node} (hu : (p, n) ∈ usesOf c) :
    nodeValue c L W ports n = positionValue L (fun g x ↦ ofK (W g x)) ports p := by
  have he : ∃ p, (p, n) ∈ usesOf c := ⟨p, hu⟩
  rw [nodeValue, dite_eq_left he]
  exact use_value h (Classical.choose_spec he) hu

/-- A column of `F` at a tag, in `K`. -/
theorem columnK_fixed {t : ℕ} (ht : t < 69) (hvars : (fPlaced c bytecode).1[t]!.vars ≤ 36) {i : ℕ}
    (hi : i < 2 ^ (fPlaced c bytecode).1[t]!.vars) :
    columnK W (fPlaced c bytecode).1[t]! (tag i) = (fixedColumn c t)[i]! := by
  have := polyAt_setupFixed c bytecode h.bytecodeSize W h.fixedWords ht hvars hi
  rw [polyAt_ofK] at this
  exact ofK_injective this

theorem fixed_vars {t : ℕ} (ht : t < 69) : (fPlaced c bytecode).1[t]!.vars ≤ 36 := by
  rw [fPlaced_vars c bytecode (by omega)]
  have h0 := varsAt_le h (x := 0) (by omega)
  have h58 := varsAt_le h (x := 58) (by omega)
  have hm := h.copyLayout.records
  rw [(tables_records h).1] at hm
  simp only [varsAt, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at h0 h58
  by_cases h61 : t < 61
  · rw [ite_eq_left h61]
    exact varsAt_le h h61
  · rw [ite_eq_right h61]
    split_ifs <;> omega

/-- **A constant's uses have its value.** -/
theorem constant_value {p : ℕ} {v : Vector UInt64 3} (hu : (p, .constant v) ∈ usesOf c) :
    positionValue L (fun g x ↦ ofK (W g x)) ports p = E.ofLimbs (K.ofLane v[0]) (K.ofLane v[1]) (K.ofLane v[2]) := by
  obtain ⟨b, hb, i, hi, hn, -⟩ := (mem_usesOf c).mp hu
  obtain ⟨r, hr, hrv⟩ := List.mem_iff_getElem.mp (nodeAt_constant c hb hi hn)
  have h58 : varsAt c 58 = constantVars c := by simp only [varsAt, Nat.reduceLT, ↓reduceIte, lt_self_iff_false]
  have hr' : r < 2 ^ varsAt c 58 := by
    rw [h58]
    exact lt_of_lt_of_le hr ((le_two_pow_bits _).trans (Nat.pow_le_pow_right two_pos (le_max_left _ _)))
  have hu' : ((offsetsOf c)[58]! + r, Node.constant v) ∈ usesOf c :=
    (mem_usesOf c).mpr ⟨58, by omega, r, hr', by simp [nodeAt, hr, hrv], rfl⟩
  have hf : (fPlaced c bytecode).1.length = 70 := (fPlaced_spec c bytecode).1
  rw [use_value h hu hu', value_block h (by omega) hr', show 58 = 57 + 1 from rfl, valuesOf_tail c bytecode (by omega)]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  rw [limbsFrom_eq _ (by omega), limbsAt_three]
  have hcol : ∀ j < 3, columnK W (fPlaced c bytecode).1[61 + j]! (tag r) = K.ofLane v[j]! := by
    intro j hj
    have hv : (fPlaced c bytecode).1[61 + j]!.vars = constantVars c := by
      rw [fPlaced_vars c bytecode (by omega)]
      simp only [show ¬61 + j < 61 by omega, ↓reduceIte, show 61 + j < 64 by omega]
    rw [columnK_fixed h (by omega) (fixed_vars h (by omega)) (by rw [hv, ← h58]; exact hr')]
    simp only [fixedColumn, show ¬61 + j < 61 by omega, ↓reduceIte, show 61 + j < 64 by omega, constantColumn,
      add_tsub_cancel_left, ← h58, List.length_map, List.length_range, hr', getElem!_pos, List.getElem_map,
      List.getElem_range, hr, getElem?_pos, hrv, Option.map_some, Option.getD_some]
  rw [hcol 0 (by omega), hcol 1 (by omega), hcol 2 (by omega)]
  simp only [Nat.ofNat_pos, getElem!_pos, Nat.one_lt_ofNat, Nat.lt_add_one]

omit h in
theorem packVars_bound {r : ℕ} (hr : r < (packedIdsOf c).length) : r < 2 ^ packVars c := by
  have hlen : (packedOf c).length = (packedIdsOf c).length := by simp only [packedOf, List.length_map]
  exact lt_of_lt_of_le (hlen ▸ hr) ((le_two_pow_bits _).trans (Nat.pow_le_pow_right two_pos (le_max_left _ _)))

/-- **A packed element's limb is the word of its cell**, at a use of the cell's node in the pack table. -/
theorem packed_limb {e j : ℕ} (he : e ∈ packedIdsOf c) (hj : j < 3) : ∃ p,
    (p, (nodesOf c).word ((nodesOf c).triples[e]!)[j]!) ∈ usesOf c ∧
      (words (nodeValue c L W ports (.element e)))[j]! =
        (positionValue L (fun g x ↦ ofK (W g x)) ports p).c0.lane := by
  obtain ⟨r, hr, hre⟩ := List.mem_iff_getElem.mp he
  have hrb := packVars_bound (c := c) hr
  have h57 : varsAt c 57 = packVars c := by simp only [varsAt, Nat.reduceLT, ↓reduceIte, Nat.lt_add_one]
  have h54 : varsAt c (54 + j) = packVars c := by
    simp only [varsAt, show ¬54 + j < 4 by omega, ↓reduceIte, add_lt_iff_neg_left, not_lt_zero,
      show 54 + j < 58 by omega]
  have hpack : (packedOf c)[r]? = some (nodesOf c).triples[e]! := by simp [packedOf, hr, hre]
  have hu57 : ((offsetsOf c)[57]! + r, Node.element e) ∈ usesOf c :=
    (mem_usesOf c).mpr ⟨57, by omega, r, by rw [h57]; exact hrb, by simp [nodeAt, hr, hre], rfl⟩
  have hu54 : ((offsetsOf c)[54 + j]! + r, (nodesOf c).word ((nodesOf c).triples[e]!)[j]!) ∈ usesOf c :=
    (mem_usesOf c).mpr ⟨54 + j, by omega, r, by rw [h54]; exact hrb, by
      simp only [nodeAt, show ¬54 + j < 4 by omega, ↓reduceIte, show ¬54 + j < 54 by omega, show 54 + j < 57 by omega,
        add_tsub_cancel_left, hpack, Option.map_some], rfl⟩
  have h72 := c1Placed_length c
  refine ⟨_, hu54, ?_⟩
  rw [nodeValue_eq h hu57, value_block h (by omega) (by rw [h57]; exact hrb), show 57 = 57 + 0 from rfl,
    valuesOf_tail c bytecode (by omega), value_block h (by omega) (by rw [h54]; exact hrb), valuesOf_limb c bytecode hj]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
  rw [limbsFrom_eq _ (by rw [h72]; simp [Spec.Pi1.ports]), limbsAt_three, limbsAt_one, polyAt_ofK]
  interval_cases j <;> simp [words, getElem!_pos, add_assoc]

/-! ## The witness of the cells -/

theorem pin_cell {cell : ℕ} {v : UInt64} (hpin : (cell, v) ∈ c.constants) : cell < c.cells :=
  h.wellFormed.1 cell (List.mem_append_right _ (List.mem_map.mpr ⟨(cell, v), Array.mem_toList_iff.mpr hpin, rfl⟩))

theorem lookup_pin {cell : ℕ} {v : UInt64} (hpin : (cell, v) ∈ c.constants) :
    (nodesOf c).pinned.lookup cell = some v := by
  rw [nodesOf_pinned]
  cases hl : c.constants.toList.reverse.lookup cell with
  | none =>
    exact absurd rfl ((lookup_eq_none _).mp hl (cell, v) (List.mem_reverse.mpr (Array.mem_toList_iff.mpr hpin)))
  | some v' =>
    have hmem := List.mem_reverse.mp (lookup_some_mem _ hl)
    exact congrArg some (h.wellFormed.2.1 _ (Array.mem_toList_iff.mp hmem) _ hpin rfl)

omit h in
theorem pin_of_lookup {cell : ℕ} {v : UInt64} (hl : (nodesOf c).pinned.lookup cell = some v) :
    (cell, v) ∈ c.constants := by
  rw [nodesOf_pinned] at hl
  exact Array.mem_toList_iff.mp (List.mem_reverse.mp (lookup_some_mem _ hl))

theorem triple_cell {e j : ℕ} (he : e < (nodesOf c).triples.size) (hj : j < 3) :
    ((nodesOf c).triples[e]!)[j]! < c.cells := by
  refine h.wellFormed.1 _ (List.mem_append_left _ (nodesOf_triples c (t := (nodesOf c).triples[e]!) ?_ ?_))
  · rw [getElem!_pos _ e he]; exact Array.getElem_mem he
  · rw [getElem!_pos _ j hj]; exact Vector.mem_toList_iff.mpr (Vector.getElem_mem hj)

/-- **The witness of a cell with a word node** is the word of the node's value. -/
theorem cellWord_word {cell : ℕ} (hcell : cell < c.cells) (hw : cell ∈ packWords c (nodesOf c)) {p : ℕ}
    (hu : (p, (nodesOf c).word cell) ∈ usesOf c) :
    cellWord c L W ports cell = (positionValue L (fun g x ↦ ofK (W g x)) ports p).c0.lane := by
  unfold cellWord
  split
  · next hlimb =>
    obtain ⟨he, hj, hcellj⟩ := Classical.choose_spec hlimb
    obtain ⟨q, hq, hval⟩ := packed_limb h (mem_packed c (nodesOf c) he hj (by rw [hcellj]; exact hcell)
      (Or.inl (by rw [hcellj]; exact hw))) hj
    rw [hval]
    rw [hcellj] at hq
    rw [use_value h hq hu]
  · split
    · next v hv =>
      rw [show (nodesOf c).word cell = .constant #v[v, 0, 0] by simp only [Nodes.word, hv]] at hu
      rw [constant_value h hu]
      rfl
    · next hv =>
      rw [show (nodesOf c).word cell = .word cell by simp only [Nodes.word, hv]] at hu
      rw [nodeValue_eq h hu]

/-- **The witness of a pinned cell is its pin.** -/
theorem cellWord_pin {cell : ℕ} {v : UInt64} (hpin : (cell, v) ∈ c.constants) : cellWord c L W ports cell = v := by
  have hlook := lookup_pin h hpin
  unfold cellWord
  split
  · next hlimb =>
    obtain ⟨he, hj, hcellj⟩ := Classical.choose_spec hlimb
    have hw : cell ∈ packWords c (nodesOf c) := by
      simp only [packWords, List.mem_append]
      left; right
      exact List.mem_map.mpr ⟨(cell, v), Array.mem_toList_iff.mpr hpin, rfl⟩
    obtain ⟨q, hq, hval⟩ := packed_limb h (mem_packed c (nodesOf c) he hj (by rw [hcellj]; exact pin_cell h hpin)
      (Or.inl (by rw [hcellj]; exact hw))) hj
    rw [hval]
    rw [hcellj, show (nodesOf c).word cell = .constant #v[v, 0, 0] by simp only [Nodes.word, hlook]] at hq
    rw [constant_value h hq]
    rfl
  · rw [hlook]

/-- **The witness of an element's cell** is the limb of the element's value. -/
theorem cellWord_limb {e j : ℕ} (he : e < (nodesOf c).triples.size) (hj : j < 3) {q : ℕ}
    (hq : (q, .element e) ∈ usesOf c) : cellWord c L W ports ((nodesOf c).triples[e]!)[j]! =
      (words (positionValue L (fun g x ↦ ofK (W g x)) ports q))[j]! := by
  have hcell := triple_cell h he hj
  have hex : ∃ ej : ℕ × ℕ, ej.1 < (nodesOf c).triples.size ∧ ej.2 < 3 ∧
      ((nodesOf c).triples[ej.1]!)[ej.2]! = ((nodesOf c).triples[e]!)[j]! := ⟨(e, j), he, hj, rfl⟩
  unfold cellWord
  rw [dite_eq_left hex]
  obtain ⟨he', hj', hc'⟩ := Classical.choose_spec hex
  by_cases heq : Classical.choose hex = (e, j)
  · rw [heq]
    exact congrArg (fun x ↦ (words x)[j]!) (nodeValue_eq h hq)
  · have hp1 := mem_packed c (nodesOf c) he' hj' (by rw [hc']; exact hcell)
      (Or.inr ⟨e, he, j, hj, fun h' ↦ heq (h'.symm ▸ rfl), hc'.symm⟩)
    have hp2 := mem_packed c (nodesOf c) he hj hcell (Or.inr ⟨_, he', _, hj', heq, hc'⟩)
    obtain ⟨p1, hu1, hv1⟩ := packed_limb h hp1 hj'
    obtain ⟨p2, hu2, hv2⟩ := packed_limb h hp2 hj
    rw [hc'] at hu1
    rw [hv1, ← nodeValue_eq h hq, hv2, use_value h hu1 hu2]

/-- **An operand reads the value of its node** in the witness. A word node needs its first cell among the words of
`packed` and a value in `K`. -/
theorem readExt_use {x : Ext} {gate : Bool} {n : Node} (hn : (nodesOf c).operand x gate = some n) {p : ℕ}
    (hu : (p, n) ∈ usesOf c) (hword : n = .word x[0] → x[0] ∈ packWords c (nodesOf c) ∧
      ∃ k, positionValue L (fun g x ↦ ofK (W g x)) ports p = ofK k)
    (hcells : ∀ j : Fin 3, x[j] < c.cells) :
    readExt (fun i ↦ (witnessOf c L W ports).getD i 0) x = positionValue L (fun g x ↦ ofK (W g x)) ports p := by
  have h0 : (witnessOf c L W ports).getD x[0] 0 = cellWord c L W ports x[0] := witnessOf_getD c L W ports (hcells 0)
  have h1 : (witnessOf c L W ports).getD x[1] 0 = cellWord c L W ports x[1] := witnessOf_getD c L W ports (hcells 1)
  have h2 : (witnessOf c L W ports).getD x[2] 0 = cellWord c L W ports x[2] := witnessOf_getD c L W ports (hcells 2)
  simp only [readExt, h0, h1, h2]
  rcases operand_cases hn with ⟨v, rfl, hv⟩ | ⟨rfl, -, hl0, hl1, hl2⟩ | ⟨e, rfl, he, hx⟩
  · rw [cellWord_pin h (pin_of_lookup (hv 0) : (x[0], v[0]) ∈ c.constants),
      cellWord_pin h (pin_of_lookup (hv 1) : (x[1], v[1]) ∈ c.constants),
      cellWord_pin h (pin_of_lookup (hv 2) : (x[2], v[2]) ∈ c.constants), constant_value h hu]
  · have hw : (nodesOf c).word x[0] = .word x[0] := by simp only [Nodes.word, hl0]
    obtain ⟨hpw, k, hk⟩ := hword rfl
    rw [cellWord_pin h (pin_of_lookup hl1), cellWord_pin h (pin_of_lookup hl2),
      cellWord_word h (show x[0] < c.cells from hcells 0) hpw (by rwa [hw]), hk]
    rfl
  · subst hx
    have hl : ∀ j (hj : j < 3), cellWord c L W ports (nodesOf c).triples[e][j] =
        (words (positionValue L (fun g x ↦ ofK (W g x)) ports p))[j] := fun j hj ↦ by
      have := cellWord_limb h he hj hu
      rwa [getElem!_pos _ e he, getElem!_pos _ j hj, getElem!_pos _ j hj] at this
    rw [hl 0 (by omega), hl 1 (by omega), hl 2 (by omega)]
    rfl

end Pi1.Proof

end
