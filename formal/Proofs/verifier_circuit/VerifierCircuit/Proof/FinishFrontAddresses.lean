module

public import VerifierCircuit.Proof.FinishFrontCoverage
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

attribute [local instance] growthInvariant

theorem address_of_covered_bound {b : Builder} (f : ForestReady b) {j : Word} (h : j < b.values.size)
    (covered : CoveredWord b j) : j < b.parent.size ∧ Addressable b j := by
  have size : b.parent.size = b.values.size := f.allocated.size
  have bound : j < b.parent.size := size ▸ h
  refine ⟨bound,?_⟩
  rcases covered with ext | ⟨k,pin⟩
  · left
    have rootSlot : root b.parent j ∈ externalSlots (prepare b).body := by
      rw [external_slots_finish]
      exact List.mem_map.mpr ⟨j,ext,root_parent f.downward j bound⟩
    rw [uses_eq_count _ ((root_le b.parent j).trans_lt h)]
    apply List.count_pos_iff.mpr
    simp only [externalSlots,Circuit.slots,List.flatMap_nil,List.nil_append,List.mem_append] at rootSlot
    simp only [Circuit.slots,List.mem_append]; tauto
  · right; refine ⟨k,(class_pin_iff b f.downward ?_ _ _).mpr ⟨j,pin,rfl⟩⟩
    exact fun k i hi => size ▸ (f.allocated.pin k i hi).1

end VerifierCircuit.Proof
