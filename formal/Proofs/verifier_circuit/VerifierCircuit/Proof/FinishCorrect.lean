module

public import VerifierCircuit.Proof.FinishPins
public import VerifierCircuit.Proof.FinishFuse
public import VerifierCircuit.Proof.FinishBits
public import LeanPCS.Spec.VerifierCircuit.Serialize

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- Bounds and the two reserved constant cells of a raw builder. -/
structure FinishReady (b : Builder) : Prop where
  allocated : Allocated b
  downward : Downward b.parent
  slots : ∀ i ∈ b.circuit.slots, i < b.parent.size
  zero : b.constants[(0:UInt64)]? = some 0
  one : b.constants[(1:UInt64)]? = some 1

abbrev copyRepresentative (b : Builder) (i : Word) := (b.parent.map (root b.parent))[i]!
def copyCircuit (b : Builder) := renumber b.circuit (copyRepresentative b)
def pinFlags (b : Builder) :=
  (prepare b).pins.foldl (fun p kv => p.set! kv.1 true) (Array.replicate b.values.size false)
private def pruned (b : Builder) := { copyCircuit b with gates := live (copyCircuit b) (pinFlags b) }

private theorem flag_fold (ps : List (Word × UInt64)) (a : Array Bool) (i : Word) :
    let out := ps.foldl (fun p kv => p.set! kv.1 true) a
    out.size = a.size ∧ (i < a.size → out[i]! = (a[i]! || ps.any (fun kv => kv.1 == i))) := by
  induction ps generalizing a with
  | nil => simp
  | cons v vs ih =>
    let t := a.setIfInBounds v.1 true
    obtain ⟨sz,read⟩ := ih t
    refine ⟨sz.trans Array.size_setIfInBounds,?_⟩
    intro hi
    have ht : i < t.size := by simpa [t] using hi
    change (vs.foldl (fun p kv => p.set! kv.1 true) t)[i]! = _
    rw [read ht,getElem!_pos t i ht,getElem!_pos a i hi]
    simp only [t,Array.getElem_setIfInBounds hi,List.any_cons]
    by_cases he : v.1 = i
    · simp [he]
    · simp [he,beq_eq_false_iff_ne.mpr he]


theorem pinFlags_size (b : Builder) : (pinFlags b).size = b.values.size :=
  (flag_fold (prepare b).pins _ 0).1.trans Array.size_replicate

private theorem pin_bound {b : Builder} (r : FinishReady b) {k : UInt64} {i : Word} (h : b.constants[k]? = some i) :
    i < b.parent.size := r.allocated.size ▸ (r.allocated.pin k i h).1

private theorem flag_set {b : Builder} (r : FinishReady b) {i : Word} {v : UInt64} (p : (i,v) ∈ (prepare b).pins) :
    (pinFlags b)[i]! = true := by
  obtain ⟨j,h,hr⟩ := (class_pin_iff b r.downward (fun _ _ e => pin_bound r e) i v).mp p
  have bound : i < b.values.size := hr ▸ Nat.lt_of_le_of_lt (root_le _ _) (r.allocated.pin v j h).1
  have e := (flag_fold (prepare b).pins (Array.replicate b.values.size false) i).2 (by simpa using bound)
  have mem : (prepare b).pins.any (fun kv => kv.1 == i) = true := List.any_eq_true.mpr ⟨(i,v),p,by simp⟩
  exact e.trans (by rw [mem,Bool.or_true])

private theorem root_pins {b : Builder} (r : FinishReady b) (p : Word → UInt64)
    (hp : ∀ x ∈ (prepare b).pins, p x.1 = x.2) :
    (0,0) ∈ (prepare b).pins ∧ (1,1) ∈ (prepare b).pins := by
  have root0 : root b.parent 0 = 0 := Nat.eq_zero_of_le_zero (root_le _ _)
  have begin0 := (class_pin_iff b r.downward (fun _ _ e => pin_bound r e) 0 0).mpr ⟨0,r.zero,root0⟩
  have begin1 := (class_pin_iff b r.downward (fun _ _ e => pin_bound r e) _ 1).mpr ⟨1,r.one,rfl⟩
  have root1 : root b.parent 1 = 1 := by
    have h := root_le b.parent 1
    by_contra e
    have z : root b.parent 1 = 0 := (Nat.le_one_iff_eq_zero_or_eq_one.mp h).resolve_right e
    have h0 : p 0 = 0 := hp _ begin0
    have h1 : p (root b.parent 1) = 1 := hp _ begin1
    rw [z,h0] at h1
    contradiction
  exact ⟨begin0,root1 ▸ begin1⟩

private theorem same_port_mem (c : Circuit) (i : Word) (h : i ∈ c.ports) : i ∈ c.slots :=
  List.mem_append_right _ (Array.mem_toList_iff.mpr h)

private theorem live_subset (c : Circuit) (p : Array Bool) (i : Word)
    (h : i ∈ ({c with gates := live c p} : Circuit).slots) : i ∈ c.slots := by
  simp only [Circuit.slots,List.mem_append,List.mem_flatMap] at h ⊢
  rcases h with ((⟨g,hm,hi⟩ | hp) | hs) | port
  · exact .inl (.inl (.inl ⟨g,(live_sublist c p).subset hm,hi⟩))
  · exact .inl (.inl (.inr hp))
  · exact .inl (.inr hs)
  · exact .inr port

private theorem circuit_bounds {b : Builder} (r : FinishReady b) (p0 : (pinFlags b)[0]! = true)
    (p1 : (pinFlags b)[1]! = true) :
    (∀ i ∈ (copyCircuit b).slots, i < (pinFlags b).size) ∧ (∀ i ∈ (pruned b).slots, i < (pinFlags b).size) ∧
    (∀ i ∈ (prepare b).body.slots, i < b.values.size) := by
  have raw (i : Word) (h : i ∈ (copyCircuit b).slots) : i < (pinFlags b).size := by
    rw [copyCircuit,slots_renumber] at h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    rw [copyRepresentative,root_parent r.downward _ (r.slots _ hj),pinFlags_size,← r.allocated.size]
    exact Nat.lt_of_le_of_lt (root_le _ _) (r.slots _ hj)
  have liveBound (i : Word) (h : i ∈ (pruned b).slots) := raw _ (live_subset _ _ _ h)
  refine ⟨raw,liveBound,fun i hi => ?_⟩
  rw [← pinFlags_size b]
  exact liveBound i (fuse_slots_subset (pruned b) _ liveBound p0 p1 i hi)

private def rank (b : Builder) (i : Word) :=
  ((List.range i).filter fun j => 0 < (uses (prepare b).body b.values.size)[j]!).length

/-- Projecting a satisfying raw assignment gives the actual finished witness and its ordered public ports. -/
theorem finish_replay {b : Builder} (r : FinishReady b) (h : Holds (hints b) b) :
    b.finishWithWires.circuit.Satisfied b.finishWithWires.witness (b.circuit.ports.map (hints b)) := by
  let w := hints b
  have pins := class_pins_consistent r.downward (fun _ _ e => pin_bound r e) h.1 h.2
  obtain ⟨zero,one⟩ := root_pins r w pins
  have p0 := flag_set r zero
  have p1 := flag_set r one
  obtain ⟨_,_,bound⟩ := circuit_bounds r p0 p1
  have base : Base w := ⟨r.allocated.zero,r.allocated.one⟩
  have on (i : Word) (hi : i ∈ b.circuit.slots) : w (copyRepresentative b i) = w i :=
    (congrArg w (root_parent r.downward i (r.slots i hi))).trans (copies_root h.2 i (r.slots i hi))
  have raw : Constraints (copyCircuit b) w := (renumber_iff _ _ _).mpr
    (constraints_of_agree b.circuit w (w ∘ copyRepresentative b) (fun i hi => (on i hi).symm) h.1.1)
  have live := live_preserves _ (pinFlags b) _ raw
  have fused := fuse_preserves (pruned b) (pinFlags b) w p0 base.fields.2 base.fields.1 live
  let read := fun i => b.finishWithWires.witness.getD (rank b i) 0
  let u := uses (prepare b).body b.values.size
  have retained (i : Word) (hu : u[i]! > 0) : read i = w i := by
    have atRank := finish_witness_read b i hu
    change _[rank b i]? = some (w i) at atRank
    simp only [read,Array.getD_eq_getD_getElem?,atRank,Option.getD_some]
  have slot (i : Word) (hi : i ∈ (prepare b).body.slots) : read i = w i := by
    apply retained
    rw [show u[i]! = _ from uses_eq_count _ (bound i hi)]
    exact List.count_pos_iff.mpr hi
  apply (finish_satisfied_iff b _ _ bound).mpr
  refine ⟨?_,constraints_of_agree _ w read (fun i hi => (slot i hi).symm) fused,
    fun kv hk hu => (retained _ hu).trans (pins _ hk),?_⟩
  · rw [finish_witness]
    simp
  · change (copyCircuit b).ports.map read = _
    calc (copyCircuit b).ports.map read = (copyCircuit b).ports.map w := Array.map_congr_left fun i hi =>
            slot i (same_port_mem (prepare b).body i hi)
         _ = b.circuit.ports.map (w ∘ copyRepresentative b) := renumber_ports _ _ _
         _ = _ := Array.map_congr_left fun i hi => on i (same_port_mem _ _ hi)


private theorem keep_external (c : Circuit) (gs : Array Gate) {w v : Word → UInt64}
    (hw : Constraints {c with gates := gs} w) (gates : ∀ g ∈ c.gates, g.Holds v)
    (agree : ∀ i ∈ ({c with gates := gs} : Circuit).slots, v i = w i) : Constraints c v := by
  let extra := {c with gates := #[]}
  have ext : Constraints extra w := ⟨by simp [extra],hw.2⟩
  have sub (i : Word) (h : i ∈ extra.slots) : i ∈ ({c with gates := gs} : Circuit).slots := by
    simp only [extra,Circuit.slots,List.flatMap_nil,List.nil_append,List.mem_append] at h
    simp only [Circuit.slots,List.mem_append]
    tauto
  exact ⟨gates,(constraints_of_agree extra w v (fun i hi => (agree i (sub i hi)).symm) ext).2⟩

/-- A descriptor can refer to a surviving class or to an erased pin. -/
def Addressable (b : Builder) (i : Word) : Prop :=
  let r := root b.parent i
  (uses (prepare b).body b.values.size)[r]! > 0 ∨ ∃ k : UInt64, (r,k) ∈ (prepare b).pins

/-- Recover a raw satisfying assignment, the public ports and each addressable serializer wire.
    An unused copy class can carry a pin exactly when all pins in that class agree. -/
theorem finish_extends {b : Builder} (r : FinishReady b) (pinValue : Word → UInt64)
    (consistent : ∀ kv ∈ (prepare b).pins, pinValue kv.1 = kv.2)
    {cells pub : Array UInt64} (sat : b.finishWithWires.circuit.Satisfied cells pub) :
    ∃ w, Holds w b ∧ b.circuit.ports.map w = pub ∧
      ∀ (e : Encoding), e.wires = b.finishWithWires.wires →
        ∀ i < b.parent.size, Addressable b i → e.read cells i = some (w i) := by
  obtain ⟨zero,one⟩ := root_pins r pinValue consistent
  have p0 := flag_set r zero
  have p1 := flag_set r one
  obtain ⟨rawBound,liveBound,bodyBound⟩ := circuit_bounds r p0 p1
  let u := uses (prepare b).body b.values.size
  let read := fun i => cells.getD (rank b i) 0
  let seed := fun i => if u[i]! > 0 then read i else pinValue i
  obtain ⟨size,body,usedPins,port⟩ := (finish_satisfied_iff b cells pub bodyBound).mp sat
  have slot (i : Word) (hi : i ∈ (prepare b).body.slots) : u[i]! > 0 := by
    rw [show u[i]! = _ from uses_eq_count _ (bodyBound i hi)]
    exact List.count_pos_iff.mpr hi
  have isPin (i : Word) (v : UInt64) (hp : (i,v) ∈ (prepare b).pins) : seed i = v := by
    by_cases h : u[i]! > 0
    · exact (ite_eq_left h).trans (usedPins _ hp h)
    · exact (ite_eq_right h).trans (consistent _ hp)
  have exactSlot (i : Word) (hi : i ∈ (prepare b).body.slots) : seed i = read i := ite_eq_left (slot i hi)
  have seeded := constraints_of_agree (prepare b).body read seed (fun i hi => (exactSlot i hi).symm) body
  obtain ⟨v,gv,vOn⟩ := fuse_extends (pruned b) (pinFlags b) seed liveBound p0 p1 (isPin 0 0 zero)
    (isPin 1 1 one) seeded.1
  have prunedOK := keep_external (pruned b) _ seeded gv (fun i hi => vOn i (.inl hi))
  obtain ⟨z,gz,zOn⟩ := live_extends (copyCircuit b) (pinFlags b) v rawBound p0
    ((vOn 0 (.inr p0)).trans (isPin 0 0 zero)) prunedOK.1
  have rawOK := keep_external (copyCircuit b) _ prunedOK gz (fun i hi => zOn i (.inl hi))
  have matching (i : Word) (hi : i ∈ (prepare b).body.slots) : z i = read i :=
    (zOn i (.inl (fuse_slots_subset (pruned b) _ liveBound p0 p1 _ hi))).trans ((vOn i (.inl hi)).trans
        (exactSlot i hi))
  have pinned (i : Word) (v' : UInt64) (hp : (i,v') ∈ (prepare b).pins) : z i = v' :=
    (zOn i (.inr (flag_set r hp))).trans ((vOn i (.inr (flag_set r hp))).trans (isPin i v' hp))
  let w := z ∘ root b.parent
  have original (i : Word) (hi : i < b.parent.size) : z (copyRepresentative b i) = w i :=
    congrArg z (root_parent r.downward i hi)
  have raw := (renumber_iff b.circuit (copyRepresentative b) z).mp rawOK
  refine ⟨w,⟨⟨constraints_of_agree _ _ w (fun i hi => original i (r.slots i hi)) raw,?_⟩,
    copies_comp_root _ _⟩,?_,?_⟩
  · intro k i pin
    exact pinned _ _ ((class_pin_iff b r.downward (fun _ _ e => pin_bound r e) _ _).mpr ⟨i,pin,rfl⟩)
  · calc b.circuit.ports.map w = b.circuit.ports.map (z ∘ copyRepresentative b) :=
            Array.map_congr_left fun i hi => (original i (r.slots i (same_port_mem _ _ hi))).symm
         _ = (copyCircuit b).ports.map z := (renumber_ports _ _ _).symm
         _ = (prepare b).body.ports.map read := Array.map_congr_left fun i hi =>
              matching i (same_port_mem (prepare b).body i hi)
         _ = pub := port
  · intro e wires i hi address
    let j := root b.parent i
    have jb : j < b.values.size := (r.allocated.size ▸ Nat.lt_of_le_of_lt (root_le _ _) hi)
    have ju : j < u.size := by rwa [uses_size]
    by_cases used : u[j]! > 0
    · have ref := (finish_cell r.downward hi ju used).1
      have rawCount := uses_eq_count (prepare b).body jb
      have inSlots : j ∈ (prepare b).body.slots := List.count_pos_iff.mp (rawCount ▸ used)
      have witness := (finish_cell r.downward hi ju used).2
      have bound : rank b j < b.finishWithWires.witness.size := by
        change b.finishWithWires.witness[rank b j]? = some _ at witness
        by_contra h
        simp [getElem?_neg,h] at witness
      have limit : b.finishWithWires.witness.size = cells.size := by rw [size,finish_witness]; simp
      have hc : rank b j < cells.size := limit ▸ bound
      have get : cells[rank b j]? = some (read j) := by
        simp [read,Array.getD_eq_getD_getElem?,hc]
      change b.finishWithWires.wires[i]? = some (some (.cell (rank b j))) at ref
      simp only [Encoding.read,wires,ref,Option.join_some]
      exact get.trans (congrArg some (matching j inSlots).symm)
    · have pin : ∃ k : UInt64, (j,k) ∈ (prepare b).pins := address.resolve_left used
      obtain ⟨k,hk⟩ := pin
      have ref := finish_pin r.downward hi (Nat.eq_zero_of_not_pos used) k hk (fun kv hp eq =>
        (consistent kv hp).symm.trans ((congrArg pinValue eq).trans (consistent _ hk)))
      simp only [Encoding.read,wires,ref,Option.join_some]
      exact congrArg some (pinned _ k hk).symm

theorem pinFlags_spec {b : Builder} (r : FinishReady b) (i : Word) (bound : i < b.values.size) :
    (pinFlags b)[i]! = true ↔ ∃ v : UInt64, (i,v) ∈ (prepare b).pins := by
  constructor
  · intro pin
    have he := (flag_fold (prepare b).pins (Array.replicate b.values.size false) i).2 (by simpa using bound)
    change (pinFlags b)[i]! = true at pin
    rw [show (pinFlags b)[i]! = _ from he] at pin
    have any : (prepare b).pins.any (fun kv => kv.1 == i) = true := by simpa [bound] using pin
    obtain ⟨⟨j,v⟩,hm,eq⟩ := List.any_eq_true.mp any
    exact ⟨v,beq_iff_eq.mp eq ▸ hm⟩
  · rintro ⟨v,p⟩; exact flag_set r p

end VerifierCircuit.Proof
