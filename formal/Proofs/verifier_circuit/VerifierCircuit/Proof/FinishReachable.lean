module

public import VerifierCircuit.Proof.FinishCoverage
public import VerifierCircuit.Proof.FinishRowCheck
import Std.Data.TreeMap.Lemmas
import Mathlib.Tactic.IntervalCases

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

theorem initial_ready : FinishReady ({} : Builder) := by
  refine ⟨initial_allocated,?_,?_,by decide,by decide⟩
  · intro i hi
    change i < 2 at hi
    interval_cases i <;> exact Nat.le_refl _
  · intro i hi; simp [Circuit.slots] at hi

theorem initial_honest : Honest ({} : Builder) := by
  intro w agrees
  have pins := initial_allocated.pin
  refine ⟨⟨⟨by simp,by simp,by simp⟩,fun k i p => (agrees i (pins k i p).1).trans (pins k i p).2⟩,?_⟩
  intro i hi edge
  change i < 2 at hi
  interval_cases i <;> exact (Nat.lt_irrefl _ edge).elim

private theorem down_push {a : Array Word} (h : Downward a) : Downward (a.push a.size) := by
  intro i hi
  by_cases old : i < a.size
  · rw [Array.getElem_push_lt old]
    exact h _ _
  · have hj : i = a.size := by simp at hi; omega
    subst i; simp

theorem free_ready {s t : Builder} (hs : FinishReady s) {v : UInt64} {i : Word}
    (run : (Word.free v).run s = some (i,t)) : FinishReady t ∧ i < t.values.size := by
  obtain ⟨j,u,eq,allocated,_,bound,_⟩ := free_replay hs.allocated v
  rw [run] at eq; cases eq
  change some _ = some _ at run
  cases run
  refine ⟨⟨allocated,?_,?_,hs.zero,hs.one⟩,bound⟩
  · change Downward (s.parent.push s.values.size)
    rw [← hs.allocated.size]; exact down_push hs.downward
  · intro j hj; exact Nat.lt_trans (hs.slots j hj) (by simp)

theorem constant_ready {s t : Builder} (hs : FinishReady s) {v : UInt64} {i : Word}
    (run : (Word.constant v).run s = some (i,t)) : FinishReady t ∧ i < t.values.size := by
  obtain ⟨j,u,eq,allocated,_,bound,_⟩ := constant_replay hs.allocated v
  rw [run] at eq; cases eq
  cases get : s.constants[v]? with
  | some j =>
    simp [Word.constant,get] at run; obtain ⟨_,rfl⟩ := run
    exact ⟨hs,bound⟩
  | none =>
    have hn (k : UInt64) (j : Word) (h : s.constants[k]? = some j) : v ≠ k := by
      rintro rfl; rw [h] at get; contradiction
    simp [Word.constant,Word.free,get] at run; obtain ⟨_,rfl⟩ := run
    refine ⟨⟨allocated,?_,?_,?_,?_⟩,bound⟩
    · change Downward (s.parent.push s.values.size)
      rw [← hs.allocated.size]; exact down_push hs.downward
    · intro j hj; exact Nat.lt_trans (hs.slots j hj) (by simp)
    · simpa [Std.TreeMap.getElem?_insert,hn _ _ hs.zero] using hs.zero
    · simpa [Std.TreeMap.getElem?_insert,hn _ _ hs.one] using hs.one

theorem join_ready {s t : Builder} (hs : FinishReady s) {x y : Word}
    (run : (join x y).run s = some ((),t)) : FinishReady t := by
  have down := join_downward hs.downward run
  have size := join_size run
  change some _ = some _ at run; cases run
  exact ⟨{ hs.allocated with size := size.trans hs.allocated.size },down,
    fun i h => size ▸ hs.slots i h,hs.zero,hs.one⟩

private theorem circuit_allocated {s : Builder} (h : Allocated s) (c : Circuit) :
    Allocated {s with circuit := c} := ⟨h.size,h.base,h.zero,h.one,h.pin⟩

theorem expose_ready {s t : Builder} (hs : FinishReady s) {i : Word} (hi : i < s.parent.size)
    (run : (Word.expose i).run s = some ((),t)) : FinishReady t := by
  change some _ = some _ at run; cases run
  refine ⟨circuit_allocated hs.allocated _,hs.downward,?_,hs.zero,hs.one⟩
  intro j member
  have cases' : j ∈ s.circuit.slots ∨ j = i := by
    simp [Circuit.slots,List.append_assoc,or_assoc] at member ⊢; exact member
  exact cases'.elim (hs.slots j) (fun eq => eq ▸ hi)

theorem push_gate_ready {s : Builder} (hs : FinishReady s) (a b c d : Ext)
    (ha : Bounded a s) (hb : Bounded b s) (hc : Bounded c s) (hd : Bounded d s) :
    FinishReady {s with circuit.gates := s.circuit.gates.push ⟨a,b,c,d⟩} := by
  refine ⟨circuit_allocated hs.allocated _,hs.downward,?_,hs.zero,hs.one⟩
  intro i member
  have raw := hs.slots i
  rw [hs.allocated.size] at raw ⊢
  simp only [Circuit.slots,Array.toList_push,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.mem_append] at member raw
  have aBound := ha i; have bBound := hb i; have cBound := hc i; have dBound := hd i
  tauto

theorem push_permutation_ready {s : Builder} (hs : FinishReady s) (a b : Lanes) (ha : Bounded a s) (hb : Bounded b s) :
    FinishReady {s with circuit.permutations := s.circuit.permutations.push ⟨a,b⟩} := by
  refine ⟨circuit_allocated hs.allocated _,hs.downward,?_,hs.zero,hs.one⟩
  intro i member
  have raw := hs.slots i
  rw [hs.allocated.size] at raw ⊢
  simp only [Circuit.slots,Array.toList_push,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.mem_append] at member raw
  have aBound := ha i; have bBound := hb i
  tauto

theorem push_shuffle_ready {s : Builder} (hs : FinishReady s) (a b : List Record)
    (bounds : ∀ r ∈ a ++ b, Bounded r.1 s ∧ Bounded r.2 s) :
    FinishReady {s with circuit.shuffles := s.circuit.shuffles.push ⟨a,b⟩} := by
  refine ⟨circuit_allocated hs.allocated _,hs.downward,?_,hs.zero,hs.one⟩
  intro i member
  have raw := hs.slots i
  rw [hs.allocated.size] at raw ⊢
  have extra (m : i ∈ (a ++ b).flatMap (fun r => r.1.toList ++ r.2.toList)) : i < s.values.size := by
    obtain ⟨r,hr,hi⟩ := List.mem_flatMap.mp m
    exact (List.mem_append.mp hi).elim ((bounds r hr).1 i) ((bounds r hr).2 i)
  simp only [Circuit.slots,Array.toList_push,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.mem_append] at member raw extra
  tauto

end VerifierCircuit.Proof
