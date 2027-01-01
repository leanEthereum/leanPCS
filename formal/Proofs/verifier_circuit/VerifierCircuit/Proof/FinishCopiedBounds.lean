module

public import VerifierCircuit.Proof.FinishRecording

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- The copy pass uses the forest root on every word. An index beyond the parent array reads zero. -/
theorem copyRepresentative_root {b : Builder} (forest : AllocationForest b) (i : Word) :
    copyRepresentative b i = root b.parent i := by
  by_cases inside : i < b.parent.size
  · exact root_parent forest.downward i inside
  · have mapped : ¬ i < (b.parent.map (root b.parent)).size := by simpa using inside
    have base : 1 < b.parent.size := forest.allocated.size ▸ forest.allocated.base
    have pos : 0 < i := (Nat.zero_lt_of_lt base).trans_le (Nat.le_of_not_gt inside)
    unfold copyRepresentative
    rw [getElem!_neg (b.parent.map (root b.parent)) _ mapped,root,getElem!_neg b.parent i inside]
    change 0 = (if 0 < i then root b.parent 0 else i)
    rw [ite_eq_left pos]
    exact (Nat.eq_zero_of_le_zero (root_le _ _)).symm

/-- All copied circuit operands fit the pin array, independently of the raw slot bounds. -/
theorem copied_slots_bounded {b : Builder} (forest : AllocationForest b) :
    ∀ i ∈ (copyCircuit b).slots, i < (pinFlags b).size := by
  intro i hit
  rw [copyCircuit,slots_renumber] at hit
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hit
  rw [pinFlags_size,← (show b.parent.size = b.values.size from forest.allocated.size)]
  by_cases inside : j < b.parent.size
  · exact (copyRepresentative_root forest j ▸ (root_le b.parent j).trans_lt inside)
  · have mapped : ¬ j < (b.parent.map (root b.parent)).size := by simpa using inside
    rw [copyRepresentative,getElem!_neg (b.parent.map (root b.parent)) _ mapped]
    have sz : b.parent.size = b.values.size := forest.allocated.size
    have base : 1 < b.values.size := forest.allocated.base
    change 0 < b.parent.size
    omega

/-- Pin flags depend only on the cache and copy forest. -/
theorem forest_pinFlags {b : Builder} (forest : AllocationForest b) (i : Word) (bound : i < b.values.size) :
    (pinFlags b)[i]! = true ↔ ∃ v : UInt64, (i,v) ∈ (prepare b).pins :=
  pinFlags_spec (b := {b with circuit := {}}) forest i bound

end VerifierCircuit.Proof
