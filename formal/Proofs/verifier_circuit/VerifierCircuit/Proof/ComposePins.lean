module

public import VerifierCircuit.Proof.ComposePinsCore
public import VerifierCircuit.Proof.FinishErasedOrigins
import Std.Data.TreeMap.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open Spec.VerifierCircuit

theorem initial_pinState : PinState ({} : Builder) := by
  have pins (k : UInt64) (i : Word) (h : ({} : Builder).constants[k]? = some i) : (k = 0 ∧ i = 0) ∨ (k = 1 ∧
      i = 1) := by
    simp only [Std.TreeMap.getElem?_insert] at h
    split at h
    · right; simp_all
    · split at h
      · left; simp_all
      · simp at h
  have r0 : root ({} : Builder).parent 0 = 0 := by rw [root_def]; simp
  have r1 : root ({} : Builder).parent 1 = 1 := by rw [root_def]; simp
  refine ⟨?_,rfl,by decide,fun k i h => ?_,?_⟩
  · intro k v i j hi hj same nz
    rcases pins k i hi with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rcases pins v j hj with ⟨_,rfl⟩ | ⟨_,rfl⟩
    all_goals first | rfl | (rw [r0] at nz; exact absurd rfl nz) | (rw [r0,r1] at same; simp at same)
  · rcases pins k i h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  · rfl

/-- Separate pins and a used class of word 0 make every erased pin class consistent. -/
theorem erasedPins_of_pinState {b : Builder} (forest : ForestReady b) (st : PinState b)
    (zero : 0 ∈ externalSlots b.circuit) : ErasedPinsConsistent b := by
  apply (erasedPins_iff_separate_cached_words forest).mpr
  intro k v i j hi hj same dead
  by_cases nz : root b.parent i = 0
  · exfalso
    have pos : 0 < b.parent.size := Nat.lt_trans Nat.zero_lt_one st.base
    have rep : (b.parent.map (root b.parent))[0]! = 0 := by
      rw [root_parent forest.downward 0 pos,root_def,ite_eq_right (Nat.not_lt_zero _)]
    have ext : 0 ∈ externalSlots (prepare b).body := by
      rw [external_slots_finish]
      exact List.mem_map.mpr ⟨0,zero,rep⟩
    have slot : 0 ∈ (prepare b).body.slots := by
      simp only [externalSlots,Circuit.slots,List.flatMap_nil,List.nil_append,List.mem_append] at ext
      simp only [Circuit.slots,List.mem_append]; tauto
    rw [nz,uses_eq_count _ (st.size ▸ pos)] at dead
    exact (List.count_pos_iff.mpr slot).ne' dead
  · exact st.separate k v i j hi hj same nz

end VerifierCircuit.Proof.Pins
