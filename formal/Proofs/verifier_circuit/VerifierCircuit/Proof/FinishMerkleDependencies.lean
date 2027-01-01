module

public import VerifierCircuit.Proof.FinishBooleanEmit
public import VerifierCircuit.Proof.FinishDescriptor

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- Reachability before copying the raw wires. The first output lane keeps its whole gate. -/
inductive RawDependency (b : Builder) : Word → Prop
  | covered {i} (h : CoveredWord b i) : RawDependency b i
  | gate {g : Gate} {i} (emitted : g ∈ b.circuit.gates) (out : RawDependency b g.d[0])
      (word : i ∈ gateSlots g) : RawDependency b i

theorem RecordingGrowth.dependency {s t : Builder} (grow : RecordingGrowth s t) {i} (h : RawDependency s i) :
    RawDependency t i := by
  induction h with
  | covered h => exact .covered (grow.covered h)
  | gate hg _ member after => exact .gate (grow.gates _ hg) after member

theorem RawDependency.copied {b : Builder} (ready : AllocationForest b) {i} (h : RawDependency b i) :
    GateDependency (copyCircuit b) (pinFlags b) (copyRepresentative b i) := by
  induction h with
  | covered cover =>
    rcases cover with external | ⟨v,cached⟩
    · apply GateDependency.external
      change copyRepresentative b _ ∈ externalSlots (prepare b).body
      rw [external_slots_finish]
      exact List.mem_map_of_mem external
    · have bound := (ready.allocated.pin v _ cached).1
      have rep := root_parent ready.downward _ (ready.allocated.size ▸ bound)
      rw [show copyRepresentative b _ = _ from rep]
      apply GateDependency.pin
      apply (forest_pinFlags ready _ ((root_le _ _).trans_lt bound)).mpr
      exact ⟨v,(class_pin_iff b ready.downward (fun k j h => ready.allocated.size ▸ (ready.allocated.pin k j h).1) _
          _).mpr
        ⟨_,cached,rfl⟩⟩
  | @gate g i hg _ member after =>
    let rep := copyRepresentative b
    let mapped : Gate := ⟨g.a.map rep,g.b.map rep,g.c.map rep,g.d.map rep⟩
    have emitted : mapped ∈ (copyCircuit b).gates := Array.mem_map.mpr ⟨_,hg,rfl⟩
    apply GateDependency.operand emitted 0 (.inl rfl)
    · simpa [mapped,rep] using after
    · have image := List.mem_map_of_mem (f := rep) member
      simpa only [mapped,gateSlots,Vector.toList_map,List.map_append] using image

/-- A reached serializer word which loses its address must be a two-use output of a retained product. -/
theorem RawDependency.address_or_product {b : Builder} (ready : AllocationForest b) {i : Word}
    (bound : i < b.parent.size)
    (dep : RawDependency b i) :
    let c := copyCircuit b
    let p := pinFlags b
    let q := {c with gates := live c p}
    let r := root b.parent i
    Addressable b i ∨ ((uses q p.size)[r]! = 2 ∧ ∃ g ∈ q.gates, g.c = zeroExt ∧ r ∈ g.d.toList) := by
  let c := copyCircuit b
  let p := pinFlags b
  let q := {c with gates := live c p}
  let r := root b.parent i
  change Addressable b i ∨ ((uses q p.size)[r]! = 2 ∧ ∃ g ∈ q.gates, g.c = zeroExt ∧ r ∈ g.d.toList)
  have pinBound := fun k j h => ready.allocated.size ▸ (ready.allocated.pin k j h).1
  have size : r < b.values.size := ready.allocated.size ▸ (root_le b.parent i).trans_lt bound
  have classAt (j : Word) (v : UInt64) (cache : b.constants[v]? = some j) (e : r = j) :
      Addressable b i := by
    refine .inr ⟨v,(class_pin_iff b ready.downward pinBound r v).mpr ⟨j,cache,?_⟩⟩
    rw [← e]
    change root b.parent (root b.parent i) = root b.parent i
    rw [root,ite_eq_right (root_terminal _ _)]
  have p0 : p[0]! = true := (forest_pinFlags ready 0 (Nat.zero_lt_of_lt ready.allocated.base)).mpr
    ⟨0,(class_pin_iff b ready.downward pinBound 0 0).mpr ⟨0,ready.zero,Nat.eq_zero_of_le_zero (root_le _ _)⟩⟩
  by_cases z : r = 0
  · exact .inl (classAt _ _ ready.zero z)
  by_cases one : r = 1
  · exact .inl (classAt _ _ ready.one one)
  by_cases target : (uses q p.size)[r]! = 2 ∧ ∃ g ∈ q.gates, g.c = zeroExt ∧ r ∈ g.d.toList
  · exact .inr target
  have safe : (∀ g ∈ q.gates, g.c = zeroExt → r ∉ g.d.toList) ∨ (uses q p.size)[r]! ≠ 2 := by
    by_cases count : (uses q p.size)[r]! = 2
    · exact .inl fun g hg hz hr => target ⟨count,g,hg,hz,hr⟩
    · exact .inr count
  have copied := dep.copied ready
  rw [show copyRepresentative b i = r from root_parent ready.downward i bound] at copied
  rcases copied.live (copied_slots_bounded ready) with hit | pin
  · have part (gs : Array Gate) : ({c with gates := gs} : Circuit).slots =
        gs.toList.flatMap gateSlots ++ externalSlots c := by
      simp [Circuit.slots,externalSlots,List.append_assoc]; congr 1; funext g; simp [gateSlots,List.append_assoc]
    rw [part] at hit
    have kept : r ∈ (prepare b).body.slots := by
      change r ∈ ({c with gates := fuse q p} : Circuit).slots
      rw [part]
      rcases List.mem_append.mp hit with inGates | ext
      · apply List.mem_append_left
        apply List.count_pos_iff.mp
        rw [fuse_retained_count q p p0 r z one safe]
        exact List.count_pos_iff.mpr inGates
      · exact List.mem_append_right _ ext
    exact .inl (.inl ((uses_eq_count _ size) ▸ List.count_pos_iff.mpr kept))
  · exact .inl (.inr ((forest_pinFlags ready r size).mp pin))

/-- An absorbed group is reachable when the mixed first lane and the preceding state are reachable.
    This includes the cancellation of two equal three-limb groups. -/
theorem merkle_mix_operands {s t final : Builder} {x y out : Ext}
    (run : ((do (← (Val.fromLimbs x).add (.fromLimbs y)).limbs : Build Ext).run s) = some (out,t))
    (later : RecordingGrowth t final) (state : ∀ i ∈ x.toList, RawDependency final i)
    (kept : RawDependency final out[0]) : ∀ i ∈ y.toList, RawDependency final i := by
  by_cases same : x = y
  · exact same ▸ state
  · have form : (do (← (Val.fromLimbs x).add (.fromLimbs y)).limbs : Build Ext) = gate x oneExt y := by
      simp [Val.add,Val.fromLimbs,Val.limbs,same]
    rw [form] at run
    intro i member
    exact .gate (later.gates _ (emitted_raw_gate run)) kept (by simp [gateSlots,member])

end VerifierCircuit.Proof
