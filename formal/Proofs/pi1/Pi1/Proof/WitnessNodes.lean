module

public import Pi1.Proof.WitnessFixed
import Clean.Circuit.WitnessIRSugar

/-!
# The nodes of π1's setup

Registration keeps the node of each operand (`register_operand`), so each gate operand, record field and element port
has a node (`nodesOf_gate`, `nodesOf_record`, `nodesOf_element`), and the node is a constant, a word or an element
(`operand_cases`). A cell with two different marks of `packed` is shared, so its element is packed (`mem_packed`).
Each constant of a block is in the constants' block (`nodeAt_constant`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit Ext Record Gate Permutation)

/-! ## Registration -/

theorem register_pinned (nodes : Nodes) (x : Ext) (gate : Bool) : (nodes.register x gate).pinned = nodes.pinned := by
  unfold Nodes.register
  split <;> rfl

/-- Registration keeps the node of each operand that has one. -/
theorem register_operand (nodes : Nodes) (x : Ext) (gate : Bool) {y : Ext} {gate' : Bool} {n : Node}
    (h : nodes.operand y gate' = some n) : (nodes.register x gate).operand y gate' = some n := by
  unfold Nodes.register
  split
  · exact h
  · unfold Nodes.operand at h ⊢
    dsimp only at h ⊢
    split at h
    · exact h
    · split at h
      · rw [ite_eq_left ‹_›]
        exact h
      · rw [ite_eq_right ‹_›, Array.findIdx?_push]
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [he, beq_iff_eq, Option.some_or, Option.map_some]

/-- A registered operand has a node. -/
theorem register_self (nodes : Nodes) (x : Ext) (gate : Bool) : ((nodes.register x gate).operand x gate).isSome := by
  unfold Nodes.register
  split
  · assumption
  · next h =>
    unfold Nodes.operand at h ⊢
    dsimp only at h ⊢
    split at h
    · simp only [Option.isSome_some, not_true_eq_false] at h
    · split at h
      · simp only [Option.isSome_some, not_true_eq_false] at h
      · rw [ite_eq_right ‹_›, Array.findIdx?_push]
        simp only [BEq.rfl, ↓reduceIte, Option.or_some, Option.map_some, Option.isSome_some]

theorem register_triples (nodes : Nodes) (x : Ext) (gate : Bool) (P : Ext → Prop) (h : ∀ t ∈ nodes.triples, P t)
    (hx : P x) : ∀ t ∈ (nodes.register x gate).triples, P t := by
  unfold Nodes.register
  split
  · exact h
  · intro t ht
    rcases Array.mem_push.mp ht with ht | rfl
    · exact h t ht
    · exact hx

theorem foldl_invariant {α β : Type} (P : β → Prop) (step : β → α → β) (L : List α)
    (h : ∀ b, ∀ a ∈ L, P b → P (step b a)) : ∀ b, P b → P (L.foldl step b) := by
  induction L with
  | nil => exact fun _ hb ↦ hb
  | cons a L ih =>
    intro b hb
    exact ih (fun b' a' ha' ↦ h b' a' (List.mem_cons_of_mem _ ha')) _ (h b a List.mem_cons_self hb)

theorem foldl_establish {α β : Type} (step : β → α → β) (R : α → β → Prop) (L : List α)
    (hkeep : ∀ b a, ∀ a' ∈ L, R a b → R a (step b a')) (hmake : ∀ b, ∀ a ∈ L, R a (step b a)) :
    ∀ b, ∀ a ∈ L, R a (L.foldl step b) := by
  induction L with
  | nil => exact fun _ _ h ↦ absurd h List.not_mem_nil
  | cons a0 L ih =>
    intro b a ha
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact foldl_invariant (R a) step L (fun b' a' ha' hb' ↦ hkeep b' a a' (List.mem_cons_of_mem _ ha') hb') _
        (hmake b a List.mem_cons_self)
    · exact ih (fun b' a' a'' ha'' h ↦ hkeep b' a' a'' (List.mem_cons_of_mem _ ha'') h)
        (fun b' a' ha' ↦ hmake b' a' (List.mem_cons_of_mem _ ha')) _ a ha

/-- The operand `y` has a node under the flag `gate`. -/
def HasNode (y : Ext) (gate : Bool) (nodes : Nodes) : Prop := (nodes.operand y gate).isSome

theorem hasNode_register {y : Ext} {gate : Bool} {nodes : Nodes} (h : HasNode y gate nodes) (x : Ext) (gate' : Bool) :
    HasNode y gate (nodes.register x gate') := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
  unfold HasNode
  rw [register_operand nodes x gate' hn]
  rfl

variable (c : Circuit)

/-- One gate's registration. -/
def gateStep (nodes : Nodes) (g : Gate) : Nodes :=
  (List.range 4).foldl (fun nodes x ↦ nodes.register (operandOf g x) true) nodes

/-- One record's registration. -/
def recordStep (nodes : Nodes) (record : Option Record) : Nodes :=
  match record with
  | some (a, b) => (nodes.register a false).register b false
  | none => nodes

theorem nodesOf_eq : nodesOf c = (elementCellsOf c).foldl (fun nodes x ↦ nodes.register x false)
    ((recordsOf c).foldl recordStep (c.gates.toList.foldl gateStep ⟨c.constants.toList.reverse, #[]⟩)) := by
  rw [nodesOf, ← Array.foldl_toList]
  rfl

theorem operand_steps {y : Ext} {gate : Bool} {n : Node} (nodes : Nodes) (h : nodes.operand y gate = some n) :
    (∀ g : Gate, (gateStep nodes g).operand y gate = some n) ∧
      (∀ r, (recordStep nodes r).operand y gate = some n) ∧ ∀ x, (nodes.register x false).operand y gate = some n := by
  refine ⟨fun g ↦ ?_, fun r ↦ ?_, fun x ↦ register_operand _ _ _ h⟩
  · exact foldl_invariant (fun nodes : Nodes ↦ nodes.operand y gate = some n) _ _
      (fun b _ _ hb ↦ register_operand _ _ _ hb) _ h
  · unfold recordStep
    split
    · exact register_operand _ _ _ (register_operand _ _ _ h)
    · exact h

theorem hasNode_steps {y : Ext} {gate : Bool} {nodes : Nodes} (h : HasNode y gate nodes) :
    (∀ g : Gate, HasNode y gate (gateStep nodes g)) ∧ (∀ r, HasNode y gate (recordStep nodes r)) ∧
      ∀ x, HasNode y gate (nodes.register x false) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨h1, h2, h3⟩ := operand_steps nodes hn
  exact ⟨fun g ↦ by unfold HasNode; rw [h1 g]; rfl, fun r ↦ by unfold HasNode; rw [h2 r]; rfl,
    fun x ↦ by unfold HasNode; rw [h3 x]; rfl⟩

theorem hasNode_later {y : Ext} {gate : Bool} {nodes : Nodes} (h : HasNode y gate nodes) (rs : List (Option Record))
    (xs : List Ext) :
    HasNode y gate (xs.foldl (fun nodes x ↦ nodes.register x false) (rs.foldl recordStep nodes)) :=
  foldl_invariant (HasNode y gate) _ xs (fun _ _ _ hb ↦ (hasNode_steps hb).2.2 _) _
    (foldl_invariant (HasNode y gate) _ rs (fun _ _ _ hb ↦ (hasNode_steps hb).2.1 _) _ h)

/-- **Each gate operand has a node.** -/
theorem nodesOf_gate {g : Gate} (hg : g ∈ c.gates) {x : ℕ} (hx : x < 4) :
    HasNode (operandOf g x) true (nodesOf c) := by
  rw [nodesOf_eq]
  refine hasNode_later ?_ _ _
  refine foldl_establish gateStep (fun g nodes ↦ ∀ x < 4, HasNode (operandOf g x) true nodes) c.gates.toList
    (fun b _ g' _ hb x hx ↦ (hasNode_steps (hb x hx)).1 g') (fun b g _ x hx ↦ ?_) _ g (by simpa using hg) x hx
  exact foldl_establish (fun nodes x ↦ nodes.register (operandOf g x) true)
    (fun x nodes ↦ HasNode (operandOf g x) true nodes) (List.range 4)
    (fun b _ x' _ hb ↦ hasNode_register hb _ _) (fun b x _ ↦ register_self _ _ _) b x (List.mem_range.mpr hx)

/-- **Each field of a record has a node.** -/
theorem nodesOf_record {r : Record} (hr : some r ∈ recordsOf c) :
    HasNode r.1 false (nodesOf c) ∧ HasNode r.2 false (nodesOf c) := by
  rw [nodesOf_eq]
  have h := foldl_establish recordStep (fun r nodes ↦ ∀ a b, r = some (a, b) → HasNode a false nodes ∧
    HasNode b false nodes) (recordsOf c) (fun b _ r' _ hb a' b' hab ↦ by
      obtain ⟨h1, h2⟩ := hb a' b' hab
      exact ⟨(hasNode_steps h1).2.1 r', (hasNode_steps h2).2.1 r'⟩) (fun b r _ a' b' hab ↦ by
      subst hab
      exact ⟨hasNode_register (register_self _ _ _) _ _, register_self _ _ _⟩)
    (c.gates.toList.foldl gateStep ⟨c.constants.toList.reverse, #[]⟩) (some r) hr r.1 r.2 rfl
  exact ⟨foldl_invariant (HasNode r.1 false) _ _ (fun b _ _ hb ↦ (hasNode_steps hb).2.2 _) _ h.1,
    foldl_invariant (HasNode r.2 false) _ _ (fun b _ _ hb ↦ (hasNode_steps hb).2.2 _) _ h.2⟩

/-- **Each element port has a node.** -/
theorem nodesOf_element {x : Ext} (hx : x ∈ elementCellsOf c) : HasNode x false (nodesOf c) := by
  rw [nodesOf_eq]
  exact foldl_establish _ (fun x nodes ↦ HasNode x false nodes) _ (fun b _ _ _ hb ↦ hasNode_register hb _ _)
    (fun b x _ ↦ register_self _ _ _) _ x hx

theorem nodesOf_pinned : (nodesOf c).pinned = c.constants.toList.reverse := by
  rw [nodesOf_eq]
  have hreg : ∀ (nodes : Nodes) (x : Ext) (gate : Bool), (nodes.register x gate).pinned = nodes.pinned :=
    register_pinned
  refine foldl_invariant (fun nodes : Nodes ↦ nodes.pinned = c.constants.toList.reverse) _ _
    (fun b _ _ hb ↦ by rw [hreg, hb]) _
    (foldl_invariant (fun nodes : Nodes ↦ nodes.pinned = c.constants.toList.reverse) _ _ (fun b r _ hb ↦ ?_) _
      (foldl_invariant (fun nodes : Nodes ↦ nodes.pinned = c.constants.toList.reverse) _ _ (fun b g _ hb ↦ ?_) _ rfl))
  · unfold recordStep
    split
    · rw [hreg, hreg, hb]
    · exact hb
  · exact foldl_invariant (fun nodes : Nodes ↦ nodes.pinned = c.constants.toList.reverse) _ _
      (fun b' _ _ hb' ↦ by rw [hreg, hb']) _ hb

theorem operandOf_mem {g : Gate} {x : ℕ} (hx : x < 4) : operandOf g x ∈ [g.a, g.b, g.c, g.d] := by
  unfold operandOf
  rw [getElem!_pos _ x (by simpa only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] using hx)]
  exact List.getElem_mem _

theorem gate_cell_slot {g : Gate} (hg : g ∈ c.gates) {x : ℕ} (hx : x < 4) {cell : ℕ}
    (hcell : cell ∈ (operandOf g x).toList) : cell ∈ c.slots := by
  simp only [Circuit.slots, List.mem_append, List.mem_flatMap]
  left; left; left
  refine ⟨g, by simpa only [Array.mem_toList_iff] using hg, ?_⟩
  have := operandOf_mem (g := g) hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h <;> rw [h] at hcell <;> simp [hcell]

theorem mem_recordsOf {r : Record} (hr : some r ∈ recordsOf c) :
    ∃ s ∈ c.shuffles.toList, r ∈ s.src ∨ r ∈ s.dst := by
  simp only [recordsOf, List.rightpad, List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ((⟨s, hs, r', hr', h⟩ | ⟨-, h⟩) | (⟨s, hs, r', hr', h⟩ | ⟨-, h⟩))
  · exact ⟨s, hs, Or.inl (Option.some.inj h ▸ hr')⟩
  · exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
  · exact ⟨s, hs, Or.inr (Option.some.inj h ▸ hr')⟩
  · exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])

theorem record_cell_slot {r : Record} (hr : some r ∈ recordsOf c) {cell : ℕ}
    (hcell : cell ∈ r.1.toList ∨ cell ∈ r.2.toList) : cell ∈ c.slots := by
  obtain ⟨s, hs, hsr⟩ := mem_recordsOf c hr
  simp only [Circuit.slots, List.mem_append, List.mem_flatMap]
  left; right
  exact ⟨s, hs, r, by rcases hsr with h | h <;> simp [h], hcell⟩

theorem element_cell_slot {x : Ext} (hx : x ∈ elementCellsOf c) {cell : ℕ} (hcell : cell ∈ x.toList) :
    cell ∈ c.slots := by
  simp only [elementCellsOf, List.mem_map, List.mem_range] at hx
  obtain ⟨e, he, rfl⟩ := hx
  rw [Vector.mem_toList_iff, Vector.mem_ofFn] at hcell
  obtain ⟨j, rfl⟩ := hcell
  simp only [Circuit.slots, List.mem_append]
  right
  rw [getElem!_pos c.ports _ (by unfold inputPorts at he ⊢; omega)]
  exact Array.getElem_mem_toList _

/-- **The cells of the elements are cells of the circuit.** -/
theorem nodesOf_triples {t : Ext} (ht : t ∈ (nodesOf c).triples) {cell : ℕ} (hcell : cell ∈ t.toList) :
    cell ∈ c.slots := by
  rw [nodesOf_eq] at ht
  let P := fun nodes : Nodes ↦ ∀ t ∈ nodes.triples, ∀ cell ∈ t.toList, cell ∈ c.slots
  have hreg : ∀ (nodes : Nodes) (x : Ext) (gate : Bool), P nodes → (∀ cell ∈ x.toList, cell ∈ c.slots) →
      P (nodes.register x gate) := fun nodes x gate h hx ↦ register_triples nodes x gate _ h hx
  refine foldl_invariant P _ _ (fun b x hx hb ↦ hreg b x false hb fun cell ↦ element_cell_slot c hx) _
    (foldl_invariant P _ _ (fun b r hr hb ↦ ?_) _ (foldl_invariant P _ _ (fun b g hg hb ↦ ?_) _
      (fun t ht ↦ absurd ht (by simp only [List.mem_toArray, List.not_mem_nil, not_false_eq_true])))) t ht cell hcell
  · unfold recordStep
    split
    · next a b' =>
      exact hreg _ _ _ (hreg _ _ _ hb fun cell h ↦ record_cell_slot c hr (Or.inl h)) fun cell h ↦
        record_cell_slot c hr (Or.inr h)
    · exact hb
  · exact foldl_invariant P _ _ (fun b' x hx hb' ↦ hreg b' _ _ hb' fun cell h ↦
      gate_cell_slot c (by simpa only [Array.mem_toList_iff] using hg) (List.mem_range.mp hx) h) _ hb

theorem vector_toList (x : Ext) : x.toList = [x[0], x[1], x[2]] := by
  apply List.ext_getElem (by simp)
  intro j h1 _
  simp only [Vector.length_toList] at h1
  interval_cases j <;> simp

/-- **The node of an operand** is a constant of its pins, a word of its first cell with the others pinned to zero, or
an element of its cells. -/
theorem operand_cases {nodes : Nodes} {x : Ext} {gate : Bool} {n : Node} (h : nodes.operand x gate = some n) :
    (∃ v : Vector UInt64 3, n = .constant v ∧ ∀ j : Fin 3, nodes.pinned.lookup x[j] = some v[j]) ∨
      (n = .word x[0] ∧ gate = true ∧ nodes.pinned.lookup x[0] = none ∧ nodes.pinned.lookup x[1] = some 0 ∧
        nodes.pinned.lookup x[2] = some 0) ∨
      ∃ e, n = .element e ∧ ∃ he : e < nodes.triples.size, nodes.triples[e] = x := by
  unfold Nodes.operand at h
  simp only [vector_toList, List.map_cons, List.map_nil] at h
  split at h
  · next a b c' heq =>
    simp only [List.cons.injEq, and_true] at heq
    left
    refine ⟨#v[a, b, c'], (Option.some.inj h).symm, fun j ↦ ?_⟩
    fin_cases j <;> simp [heq]
  · next hne =>
    split at h
    · next hw =>
      simp only [Bool.and_eq_true, List.drop_succ_cons, List.drop_zero, beq_iff_eq, List.cons.injEq, and_true]
        at hw
      obtain ⟨rfl, h1, h2⟩ := hw
      have h0 : nodes.pinned.lookup x[0] = none := by
        cases h0 : nodes.pinned.lookup x[0] with
        | none => rfl
        | some a => exact absurd (by rw [h0, h1, h2]) (hne a 0 0)
      right; left
      refine ⟨?_, rfl, h0, h1, h2⟩
      rw [← Option.some.inj h, Nodes.word, h0]
    · right; right
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hlt, hx, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp he
      exact ⟨e, rfl, hlt, by simpa only [beq_iff_eq] using hx⟩

/-! ## The packed elements -/

/-- A mark of `packed`. -/
def markSlot (slot : Array Slot) (cell : ℕ) (s : Slot) : Array Slot :=
  slot.modify cell fun x ↦ if x == .unused || x == s then s else .shared

/-- After the marks so far, each cell is shared or has the one mark it was given. -/
def SlotInv (n : ℕ) (seen : ℕ → Slot → Prop) (slot : Array Slot) : Prop :=
  slot.size = n ∧ (∀ cell s, seen cell s → s ≠ .unused ∧ s ≠ .shared) ∧
    ∀ cell < n, slot[cell]? = some .shared ∨ ∀ s, seen cell s → slot[cell]? = some s

theorem slotInv_mark {n : ℕ} {seen : ℕ → Slot → Prop} {slot : Array Slot} (h : SlotInv n seen slot) (cell : ℕ)
    {s : Slot} (hs : s ≠ .unused ∧ s ≠ .shared) :
    SlotInv n (fun c' s' ↦ seen c' s' ∨ (c' = cell ∧ s' = s)) (markSlot slot cell s) := by
  obtain ⟨hsize, hseen, hk⟩ := h
  refine ⟨by simp [markSlot, hsize], fun c' s' h' ↦ ?_, fun c' hc' ↦ ?_⟩
  · rcases h' with h' | ⟨-, rfl⟩
    · exact hseen c' s' h'
    · exact hs
  · simp only [markSlot, Array.getElem?_modify]
    by_cases hc : cell = c'
    · subst hc
      rw [ite_eq_left rfl]
      have hget : slot[cell]? = some slot[cell] := Array.getElem?_eq_getElem (by omega)
      rcases hk cell hc' with h1 | h1
      · rw [h1]
        left
        simp only [Option.map_some, Option.some.injEq]
        cases s <;> simp_all
      · rw [hget]
        by_cases hx : slot[cell] = .unused ∨ slot[cell] = s
        · right
          intro s' h'
          have hv : (if (slot[cell] == Slot.unused || slot[cell] == s) = true then s else Slot.shared) = s := by
            rcases hx with hx | hx <;> simp [hx]
          simp only [Option.map_some, hv]
          rcases h' with h' | ⟨-, rfl⟩
          · have := h1 s' h'
            rw [hget, Option.some.injEq] at this
            rcases hx with hx | hx
            · exact absurd (this.symm.trans hx) (hseen _ _ h').1
            · rw [← this, hx]
          · rfl
        · left
          push Not at hx
          simp only [Bool.or_eq_true, beq_iff_eq, Option.map_some, hx.1, hx.2, or_self, ↓reduceIte]
    · rw [ite_eq_right hc]
      rcases hk c' hc' with h1 | h1
      · exact Or.inl h1
      · right
        intro s' h'
        rcases h' with h' | ⟨rfl, -⟩
        · exact h1 s' h'
        · exact absurd rfl hc

theorem slotInv_foldl {n : ℕ} (M : List (ℕ × Slot)) (hM : ∀ a ∈ M, a.2 ≠ .unused ∧ a.2 ≠ .shared) :
    ∀ {seen : ℕ → Slot → Prop} {slot : Array Slot}, SlotInv n seen slot →
      SlotInv n (fun c s ↦ seen c s ∨ (c, s) ∈ M) (M.foldl (fun slot a ↦ markSlot slot a.1 a.2) slot) := by
  induction M with
  | nil => intro seen slot h; simpa only [List.not_mem_nil, or_false, List.foldl_nil] using h
  | cons a M ih =>
    intro seen slot h
    rw [List.foldl_cons]
    have h' := ih (fun a' ha' ↦ hM a' (List.mem_cons_of_mem _ ha')) (slotInv_mark h a.1 (hM a List.mem_cons_self))
    refine ⟨h'.1, fun c s hcs ↦ ?_, fun c hc ↦ ?_⟩
    · rcases hcs with hcs | hcs
      · exact h.2.1 c s hcs
      · exact hM _ hcs
    · rcases h'.2.2 c hc with h1 | h1
      · exact Or.inl h1
      · right
        intro s hcs
        refine h1 s ?_
        rcases hcs with hcs | hcs
        · exact Or.inl (Or.inl hcs)
        · rcases List.mem_cons.mp hcs with hcs | hcs
          · exact Or.inl (Or.inr (Prod.mk.inj hcs))
          · exact Or.inr hcs

/-- Two different marks of a cell share it. -/
theorem slotInv_shared {n : ℕ} {seen : ℕ → Slot → Prop} {slot : Array Slot} (h : SlotInv n seen slot) {cell : ℕ}
    (hc : cell < n) {s s' : Slot} (hs : seen cell s) (hs' : seen cell s') (hne : s ≠ s') :
    slot[cell]? = some .shared := by
  rcases h.2.2 cell hc with h1 | h1
  · exact h1
  · exact absurd ((Option.some.inj ((h1 s hs).symm.trans (h1 s' hs')))) hne

theorem slotInv_words {n : ℕ} (L : List ℕ) {seen : ℕ → Slot → Prop} {slot : Array Slot} (h : SlotInv n seen slot) :
    SlotInv n (fun c s ↦ seen c s ∨ (c ∈ L ∧ s = .word)) (L.foldl (fun slot cell ↦ markSlot slot cell .word) slot) := by
  have h' := slotInv_foldl (L.map (·, Slot.word)) (fun a ha ↦ by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨by simp, by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩) h
  rw [List.foldl_map] at h'
  refine ⟨h'.1, fun c s hcs ↦ h'.2.1 c s ?_, fun c hc ↦ ?_⟩
  · rcases hcs with hcs | ⟨hcs, rfl⟩
    · exact Or.inl hcs
    · exact Or.inr (List.mem_map.mpr ⟨c, hcs, rfl⟩)
  rcases h'.2.2 c hc with h1 | h1
  · exact Or.inl h1
  · exact Or.inr fun s hcs ↦ h1 s (by
      rcases hcs with hcs | ⟨hcs, rfl⟩
      · exact Or.inl hcs
      · exact Or.inr (List.mem_map.mpr ⟨c, hcs, rfl⟩))

theorem slotInv_triples {n : ℕ} (T : List (Ext × ℕ)) {seen : ℕ → Slot → Prop} {slot : Array Slot}
    (h : SlotInv n seen slot) :
    SlotInv n (fun c s ↦ seen c s ∨ ∃ a ∈ T, ∃ b ∈ a.1.toList.zipIdx, c = b.1 ∧ s = .limb (3 * a.2 + b.2))
      (T.foldl (fun slot (triple, e) ↦ triple.toList.zipIdx.foldl
        (fun slot (cell, j) ↦ markSlot slot cell (.limb (3 * e + j))) slot) slot) := by
  have h' := slotInv_foldl (T.flatMap fun a ↦ a.1.toList.zipIdx.map fun b ↦ (b.1, Slot.limb (3 * a.2 + b.2)))
    (fun a ha ↦ by
      obtain ⟨_, -, hb⟩ := List.mem_flatMap.mp ha
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
      exact ⟨by simp, by simp only [ne_eq, reduceCtorEq, not_false_eq_true]⟩) h
  rw [List.foldl_flatMap] at h'
  simp only [List.foldl_map] at h'
  refine ⟨h'.1, fun c s hcs ↦ h'.2.1 c s ?_, fun c hc ↦ ?_⟩
  · rcases hcs with hcs | ⟨a, ha, b, hb, rfl, rfl⟩
    · exact Or.inl hcs
    · exact Or.inr (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)
  · rcases h'.2.2 c hc with h1 | h1
    · exact Or.inl h1
    · refine Or.inr fun s hcs ↦ h1 s ?_
      rcases hcs with hcs | ⟨a, ha, b, hb, rfl, rfl⟩
      · exact Or.inl hcs
      · exact Or.inr (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)

variable (c : Circuit)

/-- The cells that `packed` marks as words. -/
def packWords (nodes : Nodes) : List ℕ :=
  (c.permutations.toList.flatMap fun call ↦ call.input.toList ++ call.output.toList) ++
    c.ports.toList.take inputPorts ++ c.constants.toList.map (·.1) ++
    c.gates.toList.flatMap fun g ↦ [g.a, g.b, g.c, g.d].filterMap fun x ↦
      if let some (.word cell) := nodes.operand x true then some cell else none

/-- **An element with a shared cell is packed.** The cell is also a word, or a limb at another place. -/
theorem mem_packed (nodes : Nodes) {e j : ℕ} (he : e < nodes.triples.size) (hj : j < 3)
    (hcell : (nodes.triples[e]!)[j]! < c.cells)
    (hshared : (nodes.triples[e]!)[j]! ∈ packWords c nodes ∨
      ∃ e' < nodes.triples.size, ∃ j' < 3, (e', j') ≠ (e, j) ∧ (nodes.triples[e']!)[j']! = (nodes.triples[e]!)[j]!) :
    e ∈ packed c nodes := by
  have h0 : SlotInv c.cells (fun _ _ ↦ False) (Array.replicate c.cells Slot.unused) :=
    ⟨by simp only [Array.size_replicate], fun _ _ h ↦ h.elim, fun cell hc ↦ Or.inr fun _ h ↦ h.elim⟩
  have hinv := slotInv_triples nodes.triples.toList.zipIdx (slotInv_words (packWords c nodes) h0)
  have hlimb : ∀ e' < nodes.triples.size, ∀ j' < 3, ∃ a ∈ nodes.triples.toList.zipIdx, ∃ b ∈ a.1.toList.zipIdx,
      (nodes.triples[e']!)[j']! = b.1 ∧ Slot.limb (3 * e' + j') = .limb (3 * a.2 + b.2) := fun e' he' j' hj' ↦
    ⟨(nodes.triples[e']!, e'), by
      rw [List.mk_mem_zipIdx_iff_getElem?, Array.getElem?_toList, Array.getElem?_eq_getElem he', getElem!_pos],
      ((nodes.triples[e']!)[j']!, j'), by
      rw [List.mk_mem_zipIdx_iff_getElem?, Vector.getElem?_toList, Vector.getElem?_eq_getElem hj']
      simp only [he', getElem!_pos, hj'],
      rfl, rfl⟩
  unfold packed
  simp only [List.mem_filter, List.mem_range, he, true_and, List.any_eq_true, beq_iff_eq]
  refine ⟨(nodes.triples[e]!)[j]!, Vector.mem_toList_iff.mpr (by
    rw [getElem!_pos (nodes.triples[e]!) j hj]; exact Vector.getElem_mem hj), ?_⟩
  rcases hshared with hw | ⟨e', he', j', hj', hne, heq⟩
  · exact slotInv_shared hinv hcell (Or.inl (Or.inr ⟨hw, rfl⟩)) (Or.inr (hlimb e he j hj)) (by simp)
  · refine slotInv_shared hinv hcell (Or.inr (hlimb e he j hj)) (Or.inr ?_) (s' := .limb (3 * e' + j')) ?_
    · rw [← heq]; exact hlimb e' he' j' hj'
    · simp only [ne_eq, Slot.limb.injEq]
      intro h
      exact hne (Prod.ext (by omega) (by omega))

/-! ## The constants -/

theorem constants_foldl {v : Vector UInt64 3} : ∀ (L : List Node) (acc : List (Vector UInt64 3)),
    (v ∈ acc ∨ Node.constant v ∈ L) → v ∈ L.foldl (fun constants node ↦
      match node with
      | .constant value => if constants.contains value then constants else constants ++ [value]
      | _ => constants) acc
  | [], _, h => by simpa using h
  | n :: L, acc, h => by
    rw [List.foldl_cons]
    refine constants_foldl L _ ?_
    rcases h with h | h
    · left
      split
      · split <;> simp [h]
      · exact h
    · rcases List.mem_cons.mp h with rfl | h
      · left
        dsimp only
        split
        · next hc => simpa only [List.contains_eq_mem, decide_eq_true_eq] using hc
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true]
      · exact Or.inr h

/-- **A constant of a block is in the constants.** -/
theorem nodeAt_constant {b i : ℕ} (hb : b < 63) (hi : i < 2 ^ varsAt c b) {v : Vector UInt64 3}
    (h : nodeAt c b i = some (.constant v)) : v ∈ constantsOf c := by
  have hrow : some (Node.constant v) ∈ (rowsOf (varsAt c b) (nodeAt c b)).2 :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, h⟩
  have hmem : rowsOf (varsAt c b) (nodeAt c b) ∈ allLists c := List.mem_of_getElem? (allLists_getElem? c hb)
  generalize rowsOf (varsAt c b) (nodeAt c b) = entry at hrow hmem
  simp only [allLists, copyLists, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ((hn | rfl) | hr) | rfl | rfl
  · obtain ⟨e, he, hrow⟩ : ∃ e ∈ nodeLists c, some (Node.constant v) ∈ e.2 := by
      rcases hn with hn | hn
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
        exact ⟨e, List.mem_of_mem_take he, by simpa [List.rightpad] using hrow⟩
      · exact ⟨entry, List.mem_of_mem_drop hn, hrow⟩
    exact constants_foldl _ [] (Or.inr (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨e, List.mem_append_left _ he, List.mem_filterMap.mpr ⟨_, hrow, rfl⟩⟩)))
  · obtain ⟨r, -, hr⟩ := List.mem_map.mp hrow
    obtain ⟨_, h2, h3⟩ := Option.map_eq_some_iff.mp hr
    cases h3
    exact List.mem_of_getElem? h2
  · exact constants_foldl _ [] (Or.inr (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨entry, List.mem_append_right _ hr, List.mem_filterMap.mpr ⟨_, hrow, rfl⟩⟩)))
  · simp only [List.mem_replicate, ne_eq, Nat.pow_eq_zero, OfNat.ofNat_ne_zero, false_and, not_false_eq_true,
      reduceCtorEq, and_false] at hrow
  · obtain ⟨j, -, hj⟩ := List.mem_map.mp hrow
    exact constants_foldl _ [] (Or.inr (List.mem_append_right _ (List.mem_of_getElem? hj)))

end Pi1.Proof

end
