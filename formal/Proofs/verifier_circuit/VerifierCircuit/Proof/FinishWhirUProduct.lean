module

public import VerifierCircuit.Proof.FinishWhirUProductFuse
public import VerifierCircuit.Proof.FinishWhirUProductLive
public import VerifierCircuit.Proof.FinishWhirULadder

/-! # Compact addresses of product outputs that a gate other than an addition reads

`fuse` removes the wire of a two-use product output only when an addition gate (second operand one) reads it, so a
two-use product output that a kept gate with another second operand reads keeps a compact address
(`twoUseProduct.address`). A word that such a gate of the recording reads, where the first output limb of the gate
reaches a covered class, keeps a compact address (`Reaches.address_of_operand`). A word that two different gates
read, where the first output limb of each reaches a covered class, has at least three uses after `live`, so it
is no two-use product and keeps a compact address (`Reaches.address_of_two_operands`). `ProductReaders.address`
closes the product case of an end address lemma with either reader.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- A two-use product output whose class a kept gate reads as an operand, where the second operand of that gate is not
one, keeps a compact address. -/
theorem twoUseProduct.address {b : Builder} (hb : ForestReady b) {j : Word} (bound : j < b.parent.size)
    (product : twoUseProduct b j) {g : Gate} (kept : g ∈ live (copyCircuit b) (pinFlags b))
    (read : root b.parent j ∈ g.a.toList ∨ root b.parent j ∈ g.b.toList ∨ root b.parent j ∈ g.c.toList)
    (factor : g.b ≠ oneExt) : Addressable b j := by
  have ready : AllocationForest b := hb.toFinishReady
  let c := copyCircuit b
  let p := pinFlags b
  let q := {c with gates := live c p}
  let r := root b.parent j
  have pinBound := fun k j h => ready.allocated.size ▸ (ready.allocated.pin k j h).1
  have size : r < b.values.size := ready.allocated.size ▸ (root_le b.parent j).trans_lt bound
  have classAt (w : Word) (v : UInt64) (cache : b.constants[v]? = some w) (e : r = w) : Addressable b j := by
    refine .inr ⟨v, (class_pin_iff b ready.downward pinBound r v).mpr ⟨w, cache, ?_⟩⟩
    rw [← e]
    change root b.parent (root b.parent j) = root b.parent j
    rw [root, ite_eq_right (root_terminal _ _)]
  have p0 : p[0]! = true := (forest_pinFlags ready 0 (Nat.zero_lt_of_lt ready.allocated.base)).mpr
    ⟨0, (class_pin_iff b ready.downward pinBound 0 0).mpr ⟨0, ready.zero, Nat.eq_zero_of_le_zero (root_le _ _)⟩⟩
  by_cases z : r = 0
  · exact classAt _ _ ready.zero z
  by_cases one : r = 1
  · exact classAt _ _ ready.one one
  obtain ⟨_, d, defined, _, output⟩ := product
  have count := fuse_operand_count q p p0 r z one kept read factor
  have inKept : r ∈ q.gates.toList.flatMap gateSlots :=
    List.mem_flatMap.mpr ⟨d, Array.mem_toList_iff.mpr defined, by simp only [gateSlots, List.mem_append]; tauto⟩
  have inFused : r ∈ (fuse q p).toList.flatMap gateSlots :=
    List.count_pos_iff.mp (count ▸ List.count_pos_iff.mpr inKept)
  have body : r ∈ (prepare b).body.slots := by
    change r ∈ ({c with gates := fuse q p} : Circuit).slots
    simp only [Circuit.slots, List.mem_append]
    exact .inl (.inl (.inl inFused))
  exact .inl ((uses_eq_count _ size) ▸ List.count_pos_iff.mpr body)

/-- A word that a gate of the recording reads as an operand keeps a compact address, where the first output limb of
the gate reaches a covered class and the second operand of the gate after the copy is not one. -/
theorem Reaches.address_of_operand {b : Builder} (hb : ForestReady b) {g : Gate} (emitted : g ∈ b.circuit.gates)
    (out : Reaches b (CoveredClass b) g.d[0]) {j : Word} (read : j ∈ g.a.toList ∨ j ∈ g.b.toList ∨ j ∈ g.c.toList)
    (bound : j < b.parent.size) (factor : g.b.map (copyRepresentative b) ≠ oneExt) : Addressable b j := by
  have ready : AllocationForest b := hb.toFinishReady
  have slot : j ∈ gateSlots g := by simp only [gateSlots, List.mem_append]; tauto
  rcases (Reaches.gate emitted out slot).classAddress_or_product hb bound with address | product
  · exact address
  let rep := copyRepresentative b
  let mapped : Gate := ⟨g.a.map rep, g.b.map rep, g.c.map rep, g.d.map rep⟩
  have copied : mapped ∈ (copyCircuit b).gates := Array.mem_map.mpr ⟨_, emitted, rfl⟩
  have needed := (out.classCopied ready).live (copied_slots_bounded ready)
  have kept : mapped ∈ live (copyCircuit b) (pinFlags b) :=
    live_gate_of_needed _ _ (copied_slots_bounded ready) copied 0 (.inl rfl) (by simpa [mapped, rep] using needed)
  have same : rep j = root b.parent j := root_parent ready.downward j bound
  refine product.address hb bound kept ?_ factor
  rw [← same]
  simp only [mapped, Vector.toList_map]
  rcases read with h | h | h
  · exact .inl (List.mem_map_of_mem h)
  · exact .inr (.inl (List.mem_map_of_mem h))
  · exact .inr (.inr (List.mem_map_of_mem h))

/-- Reaching a covered word through the gates reaches a covered class. -/
theorem Reaches.toClass {b : Builder} (ready : FinishReady b) {i : Word} (r : Reaches b (CoveredWord b) i) :
    Reaches b (CoveredClass b) i :=
  r.move (fun _ => id) fun w h => .here ⟨(h.address ready).1, w, (h.address ready).1, h, rfl⟩

theorem count_two_of_getElem {L : List Gate} {i j : Nat} {x : Gate} (ne : i ≠ j) (hi : L[i]? = some x)
    (hj : L[j]? = some x) : 2 ≤ L.count x := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons y t ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl ne
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
        subst hi
        have := List.count_pos_iff.mpr (List.mem_of_getElem? hj)
        simp only [List.count_cons_self]; omega
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
        subst hj
        have := List.count_pos_iff.mpr (List.mem_of_getElem? hi)
        simp only [List.count_cons_self]; omega
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        have := ih (by omega) hi hj
        simp only [List.count_cons]; omega

theorem count_erase {L : List Gate} {x : Gate} (h : x ∈ L) (w : Word) :
    (gateSlots x).count w + ((L.erase x).flatMap gateSlots).count w = (L.flatMap gateSlots).count w := by
  rw [((List.perm_cons_erase h).flatMap_right gateSlots).count_eq w, List.flatMap_cons, List.count_append]

theorem count_both {x : Gate} {w : Word} (read : w ∈ x.a.toList ∨ w ∈ x.b.toList ∨ w ∈ x.c.toList)
    (out : w ∈ x.d.toList) : 2 ≤ (gateSlots x).count w := by
  simp only [gateSlots, List.count_append]
  have := List.count_pos_iff.mpr out
  rcases read with h | h | h <;> have := List.count_pos_iff.mpr h <;> omega

/-- A word that two different gates of the recording read as an operand keeps a compact address, where the first
output limb of each gate reaches a covered class. It has at least three uses after `live`, so it is no two-use
product. -/
theorem Reaches.address_of_two_operands {b : Builder} (hb : ForestReady b) {g g' : Gate}
    (emitted : g ∈ b.circuit.gates) (emitted' : g' ∈ b.circuit.gates) (other : g ≠ g')
    (out : Reaches b (CoveredClass b) g.d[0]) (out' : Reaches b (CoveredClass b) g'.d[0]) {j : Word}
    (read : j ∈ g.a.toList ∨ j ∈ g.b.toList ∨ j ∈ g.c.toList)
    (read' : j ∈ g'.a.toList ∨ j ∈ g'.b.toList ∨ j ∈ g'.c.toList) (bound : j < b.parent.size) : Addressable b j := by
  have ready : AllocationForest b := hb.toFinishReady
  obtain ⟨i, hg⟩ := Array.mem_iff_getElem?.mp emitted
  obtain ⟨i', hg'⟩ := Array.mem_iff_getElem?.mp emitted'
  have ne : i ≠ i' := fun e => other (Option.some.inj (hg.symm.trans (e ▸ hg')))
  have slot : j ∈ gateSlots g := by simp only [gateSlots, List.mem_append]; tauto
  rcases (Reaches.gate emitted out slot).classAddress_or_product hb bound with address | product
  · exact address
  exfalso
  let rep := copyRepresentative b
  let c := copyCircuit b
  let p := pinFlags b
  let L := (live c p).toList
  let r := root b.parent j
  let map (x : Gate) : Gate := ⟨x.a.map rep, x.b.map rep, x.c.map rep, x.d.map rep⟩
  have copied (n : Nat) (x : Gate) (h : b.circuit.gates[n]? = some x) : c.gates.toList[n]? = some (map x) := by
    simp [c, copyCircuit, renumber, h, map, rep]
  have kept (n : Nat) (x : Gate) (h : b.circuit.gates[n]? = some x) (o : Reaches b (CoveredClass b) x.d[0]) :
      c.gates.toList.count (map x) ≤ L.count (map x) :=
    live_count_of_needed c p (copied_slots_bounded ready) 0 (.inl rfl)
      (by simpa [map, rep] using (o.classCopied ready).live (copied_slots_bounded ready))
  have present (n : Nat) (x : Gate) (h : b.circuit.gates[n]? = some x) (o : Reaches b (CoveredClass b) x.d[0]) :
      map x ∈ L :=
    List.count_pos_iff.mp ((List.count_pos_iff.mpr (List.mem_of_getElem? (copied n x h))).trans_le (kept n x h o))
  have same : rep j = r := root_parent ready.downward j bound
  have reads (x : Gate) (h : j ∈ x.a.toList ∨ j ∈ x.b.toList ∨ j ∈ x.c.toList) :
      r ∈ (map x).a.toList ∨ r ∈ (map x).b.toList ∨ r ∈ (map x).c.toList := by
    rw [← same]
    simp only [map, Vector.toList_map]
    rcases h with h | h | h
    · exact .inl (List.mem_map_of_mem h)
    · exact .inr (.inl (List.mem_map_of_mem h))
    · exact .inr (.inr (List.mem_map_of_mem h))
  have once (x : Gate) (h : r ∈ (map x).a.toList ∨ r ∈ (map x).b.toList ∨ r ∈ (map x).c.toList) :
      1 ≤ (gateSlots (map x)).count r :=
    List.count_pos_iff.mpr (by simp only [gateSlots, List.mem_append]; tauto)
  obtain ⟨two, d, defined, _, output⟩ := product
  have dL : d ∈ L := Array.mem_toList_iff.mpr defined
  have cd : 1 ≤ (gateSlots d).count r :=
    List.count_pos_iff.mpr (by simp only [gateSlots, List.mem_append]; exact .inr output)
  have cm := once g (reads g read)
  have cm' := once g' (reads g' read')
  have three : 3 ≤ (L.flatMap gateSlots).count r := by
    by_cases mm : map g = map g'
    · have copies : 2 ≤ L.count (map g) :=
        (count_two_of_getElem ne (copied i g hg) (mm ▸ copied i' g' hg')).trans (kept i g hg out)
      have e₁ := count_erase (present i g hg out) r
      have e₂ := count_erase (List.count_pos_iff.mp (by rw [List.count_erase_self]; omega) :
        map g ∈ L.erase (map g)) r
      by_cases dm : d = map g
      · subst dm; have := count_both (reads g read) output; omega
      · have e₃ := count_erase ((List.mem_erase_of_ne dm).mpr ((List.mem_erase_of_ne dm).mpr dL)) r
        omega
    · have e₁ := count_erase (present i g hg out) r
      have e₂ := count_erase ((List.mem_erase_of_ne (Ne.symm mm)).mpr (present i' g' hg' out')) r
      by_cases dm : d = map g
      · subst dm; have := count_both (reads g read) output; omega
      by_cases dm' : d = map g'
      · subst dm'; have := count_both (reads g' read') output; omega
      have e₃ := count_erase ((List.mem_erase_of_ne dm').mpr ((List.mem_erase_of_ne dm).mpr dL)) r
      omega
  have size : r < p.size := by
    rw [pinFlags_size, ← ready.allocated.size]; exact (root_le b.parent j).trans_lt bound
  have slots : (L.flatMap gateSlots).count r ≤ ({c with gates := live c p} : Circuit).slots.count r := by
    change _ ≤ ((L.flatMap gateSlots) ++ _ ++ _ ++ _).count r
    simp only [List.count_append]; omega
  have := uses_eq_count ({c with gates := live c p} : Circuit) size
  change (uses ({c with gates := live c p} : Circuit) p.size)[r]! = 2 at two
  omega

/-- Two different gates of the recording read the word as an operand, and the first output limb of each reaches a
covered class. -/
def TwoReaders (b : Builder) (j : Word) : Prop :=
  ∃ g ∈ b.circuit.gates, ∃ g' ∈ b.circuit.gates, g ≠ g' ∧
    (j ∈ g.a.toList ∨ j ∈ g.b.toList ∨ j ∈ g.c.toList) ∧ (j ∈ g'.a.toList ∨ j ∈ g'.b.toList ∨ j ∈ g'.c.toList) ∧
    Reaches b (CoveredClass b) g.d[0] ∧ Reaches b (CoveredClass b) g'.d[0]

end VerifierCircuit.Proof
