module

public import VerifierCircuit.Proof.FinishWhirUClassesReach
public import VerifierCircuit.Proof.FinishDescriptorClasses

/-! # Compact addresses of the words that reach a covered class through gates

A word that reaches, through gates whose first output limb it reads, a word whose copy class holds a covered word (an
external slot or a pin) keeps a compact address in the finished circuit, unless it is a two-use product output that
fusion removes (`Reaches.classAddress_or_product`). The target covers a gate whose output an equality joins with a pin
or with an external slot, such as the product of `assertEqIf` or a query slot that `assertEq` joins with a shuffle
output. `Reaches.address_or_product` does not cover these gates.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- A word that reaches a covered class through the gates is a dependency of the copied circuit. -/
theorem Reaches.classCopied {b : Builder} (ready : AllocationForest b) {i : Word} (r : Reaches b (CoveredClass b) i) :
    GateDependency (copyCircuit b) (pinFlags b) (copyRepresentative b i) := by
  induction r with
  | here h =>
    obtain ⟨hi, k, hk, cover, same⟩ := h
    have dep := (RawDependency.covered cover).copied ready
    rwa [show copyRepresentative b k = copyRepresentative b _ from (root_parent ready.downward k hk).trans
      (same.trans (root_parent ready.downward _ hi).symm)] at dep
  | @gate g i hg _ member after =>
    let rep := copyRepresentative b
    let mapped : Gate := ⟨g.a.map rep, g.b.map rep, g.c.map rep, g.d.map rep⟩
    have emitted : mapped ∈ (copyCircuit b).gates := Array.mem_map.mpr ⟨_, hg, rfl⟩
    apply GateDependency.operand emitted 0 (.inl rfl)
    · simpa [mapped, rep] using after
    · have image := List.mem_map_of_mem (f := rep) member
      simpa only [mapped, gateSlots, Vector.toList_map, List.map_append] using image

/-- A word that reaches a covered class through the gates keeps a compact address, or it is a two-use product output.
-/
theorem Reaches.classAddress_or_product {b : Builder} (hb : ForestReady b) {i : Word}
    (r : Reaches b (CoveredClass b) i) (bound : i < b.parent.size) : Addressable b i ∨ twoUseProduct b i := by
  have ready : AllocationForest b := hb.toFinishReady
  let c := copyCircuit b
  let p := pinFlags b
  let q := {c with gates := live c p}
  let r' := root b.parent i
  change Addressable b i ∨ ((uses q p.size)[r']! = 2 ∧ ∃ g ∈ q.gates, g.c = zeroExt ∧ r' ∈ g.d.toList)
  have pinBound := fun k j h => ready.allocated.size ▸ (ready.allocated.pin k j h).1
  have size : r' < b.values.size := ready.allocated.size ▸ (root_le b.parent i).trans_lt bound
  have classAt (j : Word) (v : UInt64) (cache : b.constants[v]? = some j) (e : r' = j) : Addressable b i := by
    refine .inr ⟨v, (class_pin_iff b ready.downward pinBound r' v).mpr ⟨j, cache, ?_⟩⟩
    rw [← e]
    change root b.parent (root b.parent i) = root b.parent i
    rw [root, ite_eq_right (root_terminal _ _)]
  have p0 : p[0]! = true := (forest_pinFlags ready 0 (Nat.zero_lt_of_lt ready.allocated.base)).mpr
    ⟨0, (class_pin_iff b ready.downward pinBound 0 0).mpr ⟨0, ready.zero, Nat.eq_zero_of_le_zero (root_le _ _)⟩⟩
  by_cases z : r' = 0
  · exact .inl (classAt _ _ ready.zero z)
  by_cases one : r' = 1
  · exact .inl (classAt _ _ ready.one one)
  by_cases target : (uses q p.size)[r']! = 2 ∧ ∃ g ∈ q.gates, g.c = zeroExt ∧ r' ∈ g.d.toList
  · exact .inr target
  have safe : (∀ g ∈ q.gates, g.c = zeroExt → r' ∉ g.d.toList) ∨ (uses q p.size)[r']! ≠ 2 := by
    by_cases count : (uses q p.size)[r']! = 2
    · exact .inl fun g hg hz hr => target ⟨count, g, hg, hz, hr⟩
    · exact .inr count
  have copied := r.classCopied ready
  rw [show copyRepresentative b i = r' from root_parent ready.downward i bound] at copied
  rcases copied.live (copied_slots_bounded ready) with hit | pin
  · have part (gs : Array Gate) : ({c with gates := gs} : Circuit).slots =
        gs.toList.flatMap gateSlots ++ externalSlots c := by
      simp [Circuit.slots, externalSlots, List.append_assoc]; congr 1; funext g; simp [gateSlots, List.append_assoc]
    rw [part] at hit
    have kept : r' ∈ (prepare b).body.slots := by
      change r' ∈ ({c with gates := fuse q p} : Circuit).slots
      rw [part]
      rcases List.mem_append.mp hit with inGates | ext
      · apply List.mem_append_left
        apply List.count_pos_iff.mp
        rw [fuse_retained_count q p p0 r' z one safe]
        exact List.count_pos_iff.mpr inGates
      · exact List.mem_append_right _ ext
    exact .inl (.inl ((uses_eq_count _ size) ▸ List.count_pos_iff.mpr kept))
  · exact .inl (.inr ((forest_pinFlags ready r' size).mp pin))

end VerifierCircuit.Proof
