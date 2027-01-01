module

public import VerifierCircuit.Proof.ComposeSerialize

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

theorem SameTopology.ready {s t : Builder} (same : SameTopology s t) (h : FinishReady s) : FinishReady t := by
  have pins {k : UInt64} {i : Word} (p : t.constants[k]? = some i) : i < t.values.size ∧ t.values[i]! = k := by
    have old : s.constants[k]? = some i := same.constants ▸ p
    have atPin := same.pinned k i old
    exact ⟨same.size ▸ atPin.1,atPin.2.symm.trans (h.allocated.pin k i old).2⟩
  have zero : t.constants[(0:UInt64)]? = some 0 := same.constants ▸ h.zero
  have one : t.constants[(1:UInt64)]? = some 1 := same.constants ▸ h.one
  refine ⟨⟨?_,same.size ▸ h.allocated.base,(pins zero).2,(pins one).2,fun _ _ p => pins p⟩,
    same.parent ▸ h.downward,?_,zero,one⟩
  · rw [← same.parent,← same.size,h.allocated.size]
  · rw [← same.circuit,← same.parent]; exact h.slots

theorem SameTopology.addressable {s t : Builder} (same : SameTopology s t) (i : Word) :
    Addressable s i ↔ Addressable t i := by
  have eq : prepare s = prepare t := by simp only [prepare,same.circuit,same.parent,same.constants,same.size]
  simp only [Addressable,eq,same.parent,same.size]

/-- References in permutations, shuffles and public ports are kept by both gate optimizations. -/
def externalSlots (c : Circuit) := ({c with gates := #[]} : Circuit).slots

private theorem external_subset (c : Circuit) {i : Word} (h : i ∈ externalSlots c) : i ∈ c.slots := by
  simp only [externalSlots,Circuit.slots,List.flatMap_nil,List.nil_append,List.mem_append] at h
  simp only [Circuit.slots,List.mem_append]
  tauto

theorem external_slots_finish (b : Builder) :
    externalSlots (prepare b).body =
      (externalSlots b.circuit).map (fun i => (b.parent.map (root b.parent))[i]!) := by
  let e : Circuit := {b.circuit with gates := #[]}
  have eq := slots_renumber e (fun i => (b.parent.map (root b.parent))[i]!)
  simpa only [externalSlots,prepare,e,renumber,Circuit.slots,Array.map_empty] using eq

theorem external_address {b : Builder} (r : FinishReady b) {i : Word} (hi : i ∈ externalSlots b.circuit) :
    i < b.parent.size ∧ Addressable b i := by
  have bound := r.slots _ (external_subset _ hi)
  have rootSlot : root b.parent i ∈ externalSlots (prepare b).body := by
    rw [external_slots_finish]
    exact List.mem_map.mpr ⟨i,hi,root_parent r.downward i bound⟩
  refine ⟨bound,.inl ?_⟩
  rw [uses_eq_count _ (r.allocated.size ▸ Nat.lt_of_le_of_lt (root_le _ _) bound)]
  exact List.count_pos_iff.mpr (external_subset _ rootSlot)

theorem pin_address {b : Builder} (r : FinishReady b) {i : Word} {k : UInt64}
    (pin : b.constants[k]? = some i) : i < b.parent.size ∧ Addressable b i := by
  have bound := fun k i (h : b.constants[k]? = some i) => r.allocated.size ▸ (r.allocated.pin k i h).1
  exact ⟨bound _ _ pin,.inr ⟨k,(class_pin_iff b r.downward bound _ _).mpr ⟨i,pin,rfl⟩⟩⟩

theorem port_address {b : Builder} (r : FinishReady b) {i : Word} (port : i ∈ b.circuit.ports) :
    i < b.parent.size ∧ Addressable b i :=
  external_address r (List.mem_append_right _ (Array.mem_toList_iff.mpr port))

theorem bytecode_addresses {b : Builder} (r : FinishReady b) {inputs : List Word} {pt : List Ext} {v : Ext}
    (ports : b.circuit.ports = (publicPortList inputs pt v).toArray) :
    ∀ d ∈ pt ++ [v], ∀ i ∈ d.toList, i < b.parent.size ∧ Addressable b i := by
  intro d hd i hi
  apply port_address r
  rw [ports]
  exact List.mem_toArray.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨d,hd,hi⟩))

end VerifierCircuit.Proof
