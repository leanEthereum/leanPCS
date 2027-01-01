module

public import VerifierCircuit.Proof.FinishPermutation
public import VerifierCircuit.Proof.ComposeCorrect
import Std.Data.TreeMap.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- Finishing conditions on the allocation table and its copy forest, before inspecting circuit slots. -/
abbrev AllocationForest (s : Builder) := FinishReady {s with circuit := {}}

/-- Raw result words of gates, permutations and freshly allocated shuffle destinations. -/
def rawOutputs (c : Circuit) := c.gates.toList.flatMap (fun g => g.d.toList) ++
  c.permutations.toList.flatMap (fun p => p.output.toList) ++
  c.shuffles.toList.flatMap (fun sh => sh.dst.flatMap fun r => r.1.toList ++ r.2.toList)

/-- Allocation and copy-forest invariants known at every prefix of the actual recording. -/
structure ForestReady (s : Builder) extends FinishReady {s with circuit := {}} where
  outputBound : ∀ i ∈ rawOutputs s.circuit, i < s.values.size

theorem initial_forest : ForestReady {} :=
  ⟨initial_ready,fun _ h => nomatch h⟩

structure RecordingGrowth (s t : Builder) : Prop where
  allocationForest : AllocationForest s → AllocationForest t
  size : s.values.size ≤ t.values.size
  external : ∀ i ∈ externalSlots s.circuit, i ∈ externalSlots t.circuit
  pin : ∀ (k : UInt64) (i : Word), s.constants[k]? = some i → t.constants[k]? = some i
  gates : ∀ g ∈ s.circuit.gates, g ∈ t.circuit.gates
  copies : ∀ w, Copies t.parent w → Copies s.parent w
  outputs : ∀ i ∈ rawOutputs t.circuit, i ∈ rawOutputs s.circuit ∨ i < t.values.size
  olderGate : ∀ g ∈ t.circuit.gates, ∀ j ∈ g.d.toList, j < s.values.size → j ≠ 0 → g ∈ s.circuit.gates

private theorem growth_refl (s : Builder) : RecordingGrowth s s :=
  ⟨id,Nat.le_refl _,fun _ => id,fun _ _ => id,fun _ => id,fun _ => id,fun _ h => .inl h,fun _ hg _ _ _ _ => hg⟩

private theorem growth_trans {s t u : Builder} (a : RecordingGrowth s t) (b : RecordingGrowth t u) :
    RecordingGrowth s u := ⟨b.allocationForest ∘ a.allocationForest,a.size.trans b.size,
      fun i h => b.external i (a.external i h),fun k i h => b.pin k i (a.pin k i h),
          fun g hg => b.gates g (a.gates g hg),fun w h => a.copies w (b.copies w h),
      fun i h => (b.outputs i h).elim (fun old => (a.outputs i old).imp_right (·.trans_le b.size)) Or.inr,
      fun g hg j hj bound ne => a.olderGate g (b.olderGate g hg j hj (bound.trans_le a.size) ne) j hj bound ne⟩

theorem RecordingGrowth.forest {s t : Builder} (g : RecordingGrowth s t) (h : ForestReady s) : ForestReady t :=
  ⟨g.allocationForest h.toFinishReady,fun i hit => (g.outputs i hit).elim
      (fun old => (h.outputBound i old).trans_le g.size) id⟩

theorem RecordingGrowth.covered {s t : Builder} (g : RecordingGrowth s t) {i : Word} :
    CoveredWord s i → CoveredWord t i := by
  rintro (h | ⟨k,h⟩)
  · exact .inl (g.external i h)
  · exact .inr ⟨k,g.pin k i h⟩

private theorem push_copies_back (p : Array Word) (x : Word) (w : Word → UInt64)
    (h : Copies (p.push x) w) : Copies p w := by
  intro i hi he
  simpa only [Array.getElem_push_lt hi] using h i (by simp; omega) (by simpa only [Array.getElem_push_lt hi] using he)

private theorem growth_free {s t : Builder} {v i} (run : (Word.free v).run s = some (i,t)) : RecordingGrowth s t := by
  cases run
  exact ⟨fun h => (free_ready (s := {s with circuit := {}}) (v := v) h rfl).1,
    by simp,fun _ => id,fun _ _ => id,fun _ => id,push_copies_back _ _,fun _ h => .inl h,fun _ hg _ _ _ _ => hg⟩

private theorem growth_constant {s t : Builder} {v i} (run : (Word.constant v).run s = some (i,t)) :
    RecordingGrowth s t := by
  cases h : s.constants[v]? with
  | some j =>
    simp [Word.constant,h] at run
    obtain ⟨_,rfl⟩ := run
    exact growth_refl _
  | none =>
    simp [Word.constant,Word.free,h] at run
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨fun ready => (constant_ready (s := {s with circuit := {}}) (v := v) (i := s.values.size) ready ?_).1,
      by simp,fun _ => id,?_,fun _ => id,push_copies_back _ _,fun _ h => .inl h,fun _ hg _ _ _ _ => hg⟩
    · simp [Word.constant,Word.free,h]
    · intro k i pin
      have ne : v ≠ k := by rintro rfl; rw [h] at pin; contradiction
      simpa [Std.TreeMap.getElem?_insert,ne] using pin

private theorem growth_join {s t : Builder} {x y} (run : (join x y).run s = some ((),t)) : RecordingGrowth s t := by
  cases run
  exact ⟨fun ready => join_ready (s := {s with circuit := {}}) (x := x) (y := y) ready rfl,
    Nat.le_refl _,fun _ => id,fun _ _ => id,fun _ => id,fun w => join_copies_back w rfl,fun _ h => .inl h,
        fun _ hg _ _ _ _ => hg⟩

private theorem growth_circuit {before : Builder} (s : Builder) (c : Circuit) (prior : RecordingGrowth before s)
    (gates : ∀ g ∈ s.circuit.gates, g ∈ c.gates) (keep : ∀ i ∈ externalSlots s.circuit, i ∈ externalSlots c)
    (outputs : ∀ i ∈ rawOutputs c, i ∈ rawOutputs s.circuit ∨ i < s.values.size)
    (old : ∀ g ∈ c.gates, ∀ j ∈ g.d.toList, j < before.values.size → j ≠ 0 → g ∈ s.circuit.gates) :
    RecordingGrowth before {s with circuit := c} :=
  ⟨prior.allocationForest,prior.size,fun j h => keep j (prior.external j h),prior.pin,
      fun g h => gates g (prior.gates g h),
    prior.copies,fun i h => (outputs i h).elim (prior.outputs i) Or.inr,
    fun g hg j hj bound ne => prior.olderGate g (old g hg j hj bound ne) j hj bound ne⟩

@[instance_reducible] def growthInvariant : BuilderInvariant where
  rel := RecordingGrowth
  refl := by exact growth_refl
  trans := by exact growth_trans
  free := by exact growth_free
  constant := by exact growth_constant
  join := by exact growth_join
  gate {s t} g prior bounded fresh := by
    apply growth_circuit t {t.circuit with gates := t.circuit.gates.push g} prior (fun _ h =>
        Array.mem_push.mpr (.inl h)) (fun _ => id)
    · intro i hi
      simp only [rawOutputs,Array.toList_push,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          List.mem_append] at hi ⊢
      have ok := bounded i
      tauto
    · intro h emitted i out below nz
      rcases Array.mem_push.mp emitted with old | rfl
      · exact old
      · exact False.elim ((fresh i out).elim nz (Nat.not_le_of_lt below))

instance : PermutationInvariant growthInvariant where
  permutation s p bounded := by
    apply growth_circuit _ _ (growth_refl _)
    · exact fun _ => id
    · intro i hi
      simp only [externalSlots,Circuit.slots,Array.toList_push,List.flatMap_append,List.mem_append] at hi ⊢
      tauto
    · intro i hi
      simp only [rawOutputs,Array.toList_push,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          List.mem_append] at hi ⊢
      have fresh := bounded i
      tauto
    · exact fun _ hg _ _ _ _ => hg

instance : ShuffleInvariant growthInvariant where
  shuffle s sh bounded := by
    apply growth_circuit _ _ (growth_refl _)
    · exact fun _ => id
    · intro i hi
      simp only [externalSlots,Circuit.slots,Array.toList_push,List.flatMap_append,List.mem_append] at hi ⊢
      tauto
    · intro i hi
      simp only [rawOutputs,Array.toList_push,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          List.mem_append] at hi ⊢
      have fresh (h : i ∈ sh.dst.flatMap (fun r => r.1.toList ++ r.2.toList)) : i < s.values.size := by
        obtain ⟨r,hr,hit⟩ := List.mem_flatMap.mp h
        exact (List.mem_append.mp hit).elim ((bounded r hr).1 i) ((bounded r hr).2 i)
      tauto
    · exact fun _ hg _ _ _ _ => hg

attribute [local instance] growthInvariant

theorem growth_expose (i : Word) : @KeepsPorts growthInvariant _ (Word.expose i) := by
  constructor; rintro s t _ ⟨⟩
  apply growth_circuit _ _ (growth_refl _)
  · exact fun _ => id
  · intro j hj
    simp only [externalSlots,Circuit.slots,Array.toList_push,List.mem_append] at hj ⊢
    tauto
  · exact fun _ h => .inl h
  · exact fun _ hg _ _ _ _ => hg

-- The lemmas hold for each instance of their classes, not only for the global instance.

-- The lemmas hold for each instance of their classes, not only for the global instance.

end VerifierCircuit.Proof
