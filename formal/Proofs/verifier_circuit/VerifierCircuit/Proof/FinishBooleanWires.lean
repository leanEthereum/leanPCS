module

public import VerifierCircuit.Proof.FinishCopiedBounds

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- A grouped Boolean check squares its vector, adds its permuted limbs and joins the low output to zero. -/
def BooleanWire (b : Builder) (i : Word) : Prop :=
  ∃ bits swapped prod sum : Ext,
    (⟨bits,bits,zeroExt,prod⟩ : Gate) ∈ b.circuit.gates ∧
    (⟨prod,oneExt,swapped,sum⟩ : Gate) ∈ b.circuit.gates ∧
    i ∈ bits.toList ∧ i ∈ swapped.toList ∧ ∀ w, Copies b.parent w → w sum[0] = w 0

theorem RecordingGrowth.booleanWire {s t : Builder} (g : RecordingGrowth s t) {i : Word} (h : BooleanWire s i) :
    BooleanWire t i := by
  obtain ⟨x,y,p,z,sq,add,hx,hy,low⟩ := h
  exact ⟨x,y,p,z,g.gates _ sq,g.gates _ add,hx,hy,fun w hw => low w (g.copies w hw)⟩

private theorem slot_mem {c : Circuit} {g : Gate} (hg : g ∈ c.gates) {i} (hi : i ∈ gateSlots g) : i ∈ c.slots := by
  have : i ∈ c.gates.toList.flatMap gateSlots := List.mem_flatMap.mpr ⟨g,Array.mem_toList_iff.mpr hg,hi⟩
  simp only [Circuit.slots,List.mem_append]
  exact Or.inl (.inl (.inl this))

private theorem gate_count (gs : List Gate) (i : Word) {g : Gate} (hg : g ∈ gs) :
    (gateSlots g).count i ≤ (gs.flatMap gateSlots).count i := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem hg
  simp only [List.flatMap_append,List.flatMap_cons,List.count_append]
  omega

private theorem both_count (gs : List Gate) (i : Word) {g h : Gate} (hg : g ∈ gs) (hh : h ∈ gs) (ne : g ≠ h) :
    (gateSlots g).count i + (gateSlots h).count i ≤ (gs.flatMap gateSlots).count i := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem hg
  simp only [List.flatMap_append,List.flatMap_cons,List.count_append]
  rcases List.mem_append.mp hh with hit | hit
  · have := gate_count pre i hit; omega
  · rcases List.mem_cons.mp hit with eq | hit
    · exact absurd eq.symm ne
    · have := gate_count post i hit; omega

private theorem zero_flag {b : Builder} (r : AllocationForest b) : (pinFlags b)[0]! = true :=
  (forest_pinFlags r 0 (Nat.zero_lt_of_lt r.allocated.base)).mpr ⟨0,
    (class_pin_iff b r.downward (fun _ _ h => r.allocated.size ▸ (r.allocated.pin _ _ h).1) 0 0).mpr
      ⟨0,r.zero,Nat.eq_zero_of_le_zero (root_le _ _)⟩⟩

theorem copies_eq_root (p : Array Word) {x y : Word} (same : ∀ w, Copies p w → w x = w y) :
    root p x = root p y := by
  let w (i : Word) : UInt64 := if i = root p x then 1 else 0
  have eq := same (w ∘ root p) (copies_comp_root p w)
  by_contra ne
  simp [w,Ne.symm ne] at eq

/-- All three occurrences of a Boolean input survive pruning. This prevents its erasure by fusion. -/
theorem booleanWire_address {b : Builder} (ready : AllocationForest b) {i : Word}
    (h : BooleanWire b i) : Addressable b i := by
  obtain ⟨bits,swapped,prod,sum,sq,add,bi,si,low⟩ := h
  let rep := copyRepresentative b
  let x := bits.map rep
  let y := swapped.map rep
  let p := prod.map rep
  let z := sum.map rep
  let g : Gate := ⟨x,x,zeroExt.map rep,p⟩
  let a : Gate := ⟨p,oneExt.map rep,y,z⟩
  let c := copyCircuit b
  let flags := pinFlags b
  let q := {c with gates := live c flags}
  have hg : g ∈ c.gates := Array.mem_map.mpr ⟨_,sq,rfl⟩
  have ha : a ∈ c.gates := Array.mem_map.mpr ⟨_,add,rfl⟩
  have zroot := copies_eq_root b.parent low
  have zero := Nat.eq_zero_of_le_zero (root_le b.parent 0)
  have z0 : a.d[0] = 0 := by
    change (sum.map rep)[0] = 0
    simp only [Vector.getElem_map]
    exact (copyRepresentative_root ready _).trans (zroot.trans zero)
  have pin0 := zero_flag ready
  have aLive : a ∈ q.gates := live_gate_of_needed c flags (copied_slots_bounded ready) ha 0 (.inl rfl) (.inr
      (z0 ▸ pin0))
  have gLive : g ∈ q.gates := live_gate_of_needed c flags (copied_slots_bounded ready) hg 0 (.inl rfl)
    (.inl (slot_mem aLive (by simp [gateSlots,g,a])))
  let k := rep i
  have kr : k = root b.parent i := copyRepresentative_root ready _
  have kx : k ∈ x.toList := by simpa [x] using List.mem_map.mpr (⟨i,bi,rfl⟩ : ∃ j ∈ bits.toList, rep j = k)
  have ky : k ∈ y.toList := by simpa [y] using List.mem_map.mpr (⟨i,si,rfl⟩ : ∃ j ∈ swapped.toList, rep j = k)
  have classAt (j : Word) (v : UInt64) (cache : b.constants[v]? = some j) (eq : root b.parent i = j) :
      Addressable b i := by
    right; refine ⟨v,(class_pin_iff b ready.downward (fun _ _ h => ready.allocated.size ▸ (ready.allocated.pin _ _ h).1)
        _ _).mpr ⟨j,cache,?_⟩⟩
    rw [← eq,root,ite_eq_right (root_terminal _ _)]
  by_cases k0 : k = 0
  · exact classAt _ 0 ready.zero (kr.symm.trans k0)
  by_cases k1 : k = 1
  · exact classAt _ 1 ready.one (kr.symm.trans k1)
  have rep0 : rep 0 = 0 := (copyRepresentative_root ready _).trans zero
  have rep1 : rep 1 ≤ 1 := (copyRepresentative_root ready _).le.trans (root_le _ _)
  have distinct : g ≠ a := by
    intro equal
    have eq := congrArg Gate.b equal
    change x = oneExt.map rep at eq
    rw [eq] at kx
    have contains : ∃ j ∈ oneExt.toList, rep j = k := List.mem_map.mp (by simpa only [Vector.toList_map] using kx)
    obtain ⟨j,hj,hk⟩ := contains
    change j ∈ [1,0,0] at hj
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hj
    have high (v : Nat) (z : v ≠ 0) (o : v ≠ 1) : 1 < v := by omega
    rcases hj with rfl | rfl
    · exact (Nat.not_lt_of_ge (hk ▸ rep1)) (high k k0 k1)
    · exact k0 (hk.symm.trans rep0)
  have enough := both_count q.gates.toList k (Array.mem_toList_iff.mpr gLive) (Array.mem_toList_iff.mpr aLive) distinct
  have cx := List.count_pos_iff.mpr kx
  have cy := List.count_pos_iff.mpr ky
  simp only [g,a,gateSlots,List.count_append] at enough
  have many : 2 < (q.gates.toList.flatMap gateSlots).count k := by omega
  have splitSlots : q.slots = q.gates.toList.flatMap gateSlots ++ externalSlots q := by
    simp [Circuit.slots,externalSlots,List.append_assoc]; congr 1; funext g; simp [gateSlots,List.append_assoc]
  have kb : k < flags.size := copied_slots_bounded ready k (slot_mem hg (by simp [gateSlots,g,kx]))
  have cnt : (uses q flags.size)[k]! ≠ 2 := by rw [uses_eq_count _ kb,splitSlots,List.count_append]; omega
  have kept := fuse_retained_count q flags pin0 k k0 k1 (.inr cnt)
  have occurs : k ∈ (fuse q flags).toList.flatMap gateSlots := List.count_pos_iff.mp (kept ▸ (by omega))
  have finalSlot : k ∈ (prepare b).body.slots := by
    change k ∈ ({q with gates := fuse q flags} : Circuit).slots
    simp only [Circuit.slots,List.mem_append]
    exact .inl (.inl (.inl occurs))
  left
  have wireBound : k < b.values.size := pinFlags_size b ▸ kb
  rw [← kr,uses_eq_count _ wireBound]
  exact List.count_pos_iff.mpr finalSlot

end VerifierCircuit.Proof
