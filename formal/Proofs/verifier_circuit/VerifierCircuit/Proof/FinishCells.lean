module

public import VerifierCircuit.Proof.FinishJoin
public import VerifierCircuit.Proof.FinishLive
import Std.Data.TreeMap.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

private abbrev IndexState := Array Word × Array UInt64

private def indexStep (u : Array Nat) (value : Word → UInt64) (s : IndexState) (i : Word) : IndexState :=
  if u[i]! > 0 then (s.1.set! i s.2.size, s.2.push (value i)) else s

private def compact (u : Array Nat) (value : Word → UInt64) (n : Nat) : IndexState :=
  (List.range n).foldl (indexStep u value) (Array.replicate u.size 0, #[])

private def used (u : Array Nat) (n : Nat) := (List.range n).filter (fun i => 0 < u[i]!)

private theorem compact_succ (u : Array Nat) (w : Word → UInt64) (n : Nat) :
    compact u w (n+1) = indexStep u w (compact u w n) n := by simp [compact, List.range_succ]

private theorem witness_eq (u : Array Nat) (w : Word → UInt64) (n : Nat) :
    (compact u w n).2 = ((used u n).map w).toArray := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [compact_succ]
    by_cases h : u[n]! > 0 <;> simp [indexStep, used, List.range_succ, ih, h]

private theorem index_size (u : Array Nat) (w : Word → UInt64) (n : Nat) :
    (compact u w n).1.size = u.size := by
  induction n with
  | zero => simp [compact]
  | succ n ih =>
    rw [compact_succ,indexStep]
    split <;> simpa using ih

private theorem index_eq (u : Array Nat) (w : Word → UInt64) {n i : Nat} (hin : i < n) (hi : i < u.size)
    (h : u[i]! > 0) : (compact u w n).1[i]! = (used u i).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [compact_succ,indexStep]
    have sz := index_size u w n
    have b : i < (compact u w n).1.size := sz ▸ hi
    by_cases eq : i = n
    · subst i
      rw [ite_eq_left h]
      simp [Array.set!, getElem!_pos, b, witness_eq]
    · have ih := ih (by omega)
      split
      · simpa [Array.set!, b, Ne.symm eq, Array.getElem_setIfInBounds_ne b] using ih
      · exact ih

private theorem index_independent (u : Array Nat) (a b : Word → UInt64) (n : Nat) :
    (compact u a n).1 = (compact u b n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [compact_succ,compact_succ,indexStep,indexStep]
    split <;> simp [ih,witness_eq]

private def compactLoop (u : Array Nat) (value : Word → UInt64) : IndexState := Id.run do
  let mut index := Array.replicate u.size 0
  let mut witness := #[]
  for i in [:u.size] do
    if u[i]! > 0 then
      index := index.set! i witness.size
      witness := witness.push (value i)
  return (index,witness)

private theorem loop_eq (u : Array Nat) (w : Word → UInt64) : compactLoop u w = compact u w u.size := by
  unfold compactLoop compact
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Id.run]
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, ← List.range_eq_range']
  have loop := List.forIn_pure_yield_eq_foldl (m := Id) (l := List.range u.size)
    (fun i s => indexStep u w s i) (Array.replicate u.size 0, #[])
  refine Eq.trans ?_ loop
  change forIn (m := Id) (List.range u.size) _ _ = _
  congr 1
  funext i s
  dsimp [indexStep]
  split <;> rfl


/-- Class representatives, pin values and constraints before the final dense renumbering. -/
structure Prepared where
  roots : Array Word
  pins : List (Word × UInt64)
  body : Circuit

def prepare (b : Builder) : Prepared :=
  let roots := b.parent.map (root b.parent)
  let raw := renumber b.circuit (roots[·]!)
  let pins := b.constants.toList.map fun (v,i) => (roots[i]!,v)
  let pinned := pins.foldl (fun p kv => p.set! kv.1 true) (Array.replicate b.values.size false)
  let pruned := {raw with gates := live raw pinned}
  ⟨roots,pins,{pruned with gates := fuse pruned pinned}⟩

def pinTable (ps : List (Word × UInt64)) : Std.TreeMap Word UInt64 :=
  ps.foldl (fun m (i,v) => m.insert i v) {}

private def denseCircuit (p : Prepared) (u index : Array Nat) (n : Nat) : Circuit :=
  let pins := p.pins.filterMap fun (i,v) => if u[i]! > 0 then some (index[i]!,v) else none
  {renumber p.body (index[·]!) with cells := n, constants :=
    (pins.mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))).toArray}

private def address (p : Prepared) (u index : Array Nat) (r : Word) :=
  if u[r]! > 0 then some (Wire.cell index[r]!) else Wire.pin <$> (pinTable p.pins)[r]?

private def finishResult (p : Prepared) (u : Array Nat) (s : IndexState) : Finished :=
  ⟨denseCircuit p u s.1 s.2.size, s.2, p.roots.map (address p u s.1)⟩

private theorem finish_eq (b : Builder) :
    let p := prepare b
    let u := uses p.body b.values.size
    b.finishWithWires = finishResult p u (compact u (b.values[·]!) u.size) := by
  dsimp only
  rw [← loop_eq]
  rfl

/-- The witness lists exactly the referenced class representatives in ascending order. -/
theorem finish_witness (b : Builder) :
    let u := uses (prepare b).body b.values.size
    b.finishWithWires.witness = (((List.range u.size).filter (fun i => 0 < u[i]!)).map (b.values[·]!)).toArray := by
  rw [finish_eq]
  exact witness_eq _ _ _

private theorem used_read {u : Array Nat} {v : Word → UInt64} {i n : Nat} (hi : i < n)
    (h : u[i]! > 0) : ((compact u v n).2)[(used u i).length]? = some (v i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [compact_succ,indexStep]
    by_cases he : i = n
    · subst i
      rw [ite_eq_left h]
      simp [witness_eq]
    · have ih := ih (by omega)
      split
      · have b : (used u i).length < (compact u v n).2.size := by
          by_contra hb
          simp [getElem?_neg, hb] at ih
        simpa [b,Nat.ne_of_lt b,Array.getElem?_push] using ih
      · exact ih

private theorem prepared_root {b : Builder} (down : Downward b.parent) {i : Word} (hi : i < b.parent.size) :
    (prepare b).roots[i]? = some (root b.parent i) := by
  have hm : i < (prepare b).roots.size := by simpa [prepare] using hi
  have h := root_parent down i hi
  change (prepare b).roots[i]! = _ at h
  simp only [getElem?_pos, hm]
  exact congrArg some (by simpa only [getElem!_pos, hm] using h)

/-- The serializer receives the dense rank of each referenced class. -/
theorem finish_cell {b : Builder} (down : Downward b.parent) {i : Word} (hi : i < b.parent.size)
    (bound : root b.parent i < (uses (prepare b).body b.values.size).size)
    (live : (uses (prepare b).body b.values.size)[root b.parent i]! > 0) :
    let u := uses (prepare b).body b.values.size
    let rank := ((List.range (root b.parent i)).filter (fun j => 0 < u[j]!)).length
    b.finishWithWires.wires[i]? = some (some (.cell rank)) ∧
    b.finishWithWires.witness[rank]? = some b.values[root b.parent i]! := by
  dsimp only
  let p := prepare b
  let u := uses p.body b.values.size
  let v := fun j : Word => b.values[j]!
  rw [finish_eq]
  have hr : p.roots[i]? = some (root b.parent i) := prepared_root down hi
  change u[root b.parent i]! > 0 at live
  change root b.parent i < u.size at bound
  constructor
  · change (p.roots.map (address p u (compact u v u.size).1))[i]? = _
    simp only [Array.getElem?_map,hr,Option.map_some,address,ite_eq_left live,index_eq u v bound bound live]
    rfl
  · exact used_read bound live

theorem finish_unused {b : Builder} (down : Downward b.parent) {i : Word} (hi : i < b.parent.size)
    (unused : (uses (prepare b).body b.values.size)[root b.parent i]! = 0) :
    b.finishWithWires.wires[i]? = some (Wire.pin <$> (pinTable (prepare b).pins)[root b.parent i]?) := by
  rw [finish_eq]
  change ((prepare b).roots.map _)[i]? = _
  have hr := prepared_root down hi
  simp [hr,address,unused]

/-- The compact geometry and the serializer's address map are independent of the recorded
    values once the raw wiring, copy classes, constants and number of cells agree. -/
theorem finish_topology {a b : Builder} (circuit : a.circuit = b.circuit) (parent : a.parent = b.parent)
    (pins : a.constants = b.constants) (size : a.values.size = b.values.size) :
    a.finishWithWires.circuit = b.finishWithWires.circuit ∧ a.finishWithWires.wires = b.finishWithWires.wires := by
  have pp : prepare a = prepare b := by simp only [prepare,circuit,parent,pins,size]
  rw [finish_eq,finish_eq,pp,size]
  dsimp only [finishResult]
  rw [index_independent _ (a.values[·]!) (b.values[·]!),witness_eq,witness_eq]
  simp


theorem slots_renumber (c : Circuit) (f : Word → Word) :
    (renumber c f).slots = c.slots.map f := by
  simp [Circuit.slots,renumber,List.map_flatMap,List.map_append,List.flatMap_map,
    Vector.toList_map,Array.toList_map]

theorem uses_size (c : Circuit) (n : Nat) : (uses c n).size = n := by
  let step := fun (a : Array Nat) (i : Word) => a.modify i (· + 1)
  have len (xs : List Word) (a : Array Nat) : (xs.foldl step a).size = a.size := by
    induction xs generalizing a with
    | nil => rfl
    | cons i xs ih => simp only [List.foldl_cons,ih,step,Array.size_modify]
  exact (len c.slots _).trans Array.size_replicate

private theorem pin_mem (p : Prepared) (u ix : Array Nat) (n : Nat) (jv : Word × UInt64) :
    jv ∈ (denseCircuit p u ix n).constants ↔
      ∃ iv ∈ p.pins, u[iv.1]! > 0 ∧ (ix[iv.1]!,iv.2) = jv := by
  simp only [denseCircuit,List.mem_toArray,List.mem_mergeSort,List.mem_filterMap]
  constructor
  · rintro ⟨⟨i,v⟩,hm,he⟩
    split at he
    next hi => exact ⟨_,hm,hi,Option.some.inj he⟩
    next => contradiction
  · rintro ⟨⟨i,v⟩,hm,h,rfl⟩
    exact ⟨_,hm,by simp [h]⟩

theorem constraints_of_agree (c : Circuit) (f : Word → UInt64) (g : Word → UInt64) (he : ∀ i ∈ c.slots, f i = g i) :
    Constraints c f → Constraints c g := by
  intro hf
  have e {n : Nat} (x : Vector Word n) (hx : ∀ i ∈ x.toList, i ∈ c.slots) : x.map f = x.map g := by
    ext i hi
    simpa only [Vector.getElem_map] using he x[i] (hx x[i] (by simp))
  have r (x : Ext) (hx : ∀ i ∈ x.toList, i ∈ c.slots) : readExt f x = readExt g x := by
    simp only [readExt]
    rw [he _ (hx _ (by simp)),he _ (hx _ (by simp)),he _ (hx _ (by simp))]
  refine ⟨fun gate hm => ?_,fun pr hm => ?_,fun sh hm => ?_⟩
  · have all (i : Word) (hi : i ∈ gateSlots gate) : i ∈ c.slots := by
      unfold Circuit.slots
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (List.mem_flatMap.mpr ⟨gate,Array.mem_toList_iff.mpr hm,hi⟩)))
    unfold Gate.Holds
    rw [← r gate.a (fun _ h => all _ (by simp [gateSlots,h])),← r gate.b (fun _ h => all _ (by simp [gateSlots,h])),
      ← r gate.c (fun _ h => all _ (by simp [gateSlots,h])),← r gate.d (fun _ h => all _ (by simp [gateSlots,h]))]
    exact hf.1 _ hm
  · have all (i : Word) (hi : i ∈ pr.input.toList ++ pr.output.toList) : i ∈ c.slots := by
      unfold Circuit.slots
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨pr,Array.mem_toList_iff.mpr hm,hi⟩)))
    unfold Permutation.Holds
    rw [← e pr.input (fun _ h => all _ (List.mem_append_left _ h)),
      ← e pr.output (fun _ h => all _ (List.mem_append_right _ h))]
    exact hf.2.1 _ hm
  · have all {x : Record} (hx : x ∈ sh.src ++ sh.dst) (i : Word) (hi : i ∈ x.1.toList ++ x.2.toList) :
        i ∈ c.slots := by
      unfold Circuit.slots
      simp only [List.mem_append]
      exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨sh,Array.mem_toList_iff.mpr hm,List.mem_flatMap.mpr ⟨x,hx,hi⟩⟩))
    have records (xs : List Record) (hx : ∀ x ∈ xs, x ∈ sh.src ++ sh.dst) :
        xs.map (Prod.map (readExt f) (readExt f)) = xs.map (Prod.map (readExt g) (readExt g)) := by
      apply List.map_congr_left
      rintro ⟨a,b⟩ hab
      exact Prod.ext (r a (fun _ h => all (hx _ hab) _ (List.mem_append_left _ h)))
        (r b (fun _ h => all (hx _ hab) _ (List.mem_append_right _ h)))
    dsimp only [Shuffle.Holds]
    rw [← records sh.src (fun _ h => List.mem_append_left _ h),← records sh.dst (fun _ h => List.mem_append_right _ h)]
    exact hf.2.2 _ hm

/-- A satisfying cell array gives one common value to every used pin of a representative. -/
theorem finish_used_pins {b : Builder} {cells pub : Array UInt64}
    (sat : b.finishWithWires.circuit.Satisfied cells pub) :
    ∃ read : Word → UInt64, ∀ kv ∈ (prepare b).pins,
      0 < (uses (prepare b).body b.values.size)[kv.1]! → read kv.1 = kv.2 := by
  let p := prepare b
  let u := uses p.body b.values.size
  let s := compact u (b.values[·]!) u.size
  rw [finish_eq] at sat
  change (denseCircuit p u s.1 s.2.size).Satisfied cells pub at sat
  refine ⟨fun i => cells.getD s.1[i]! 0,?_⟩
  intro kv pins used
  let iv : Word × UInt64 := (s.1[kv.1]!,kv.2)
  have present : iv ∈ (denseCircuit p u s.1 s.2.size).constants := (pin_mem p u s.1 s.2.size iv).mpr ⟨kv,pins,used,rfl⟩
  obtain ⟨_,_,_,_,_,constants,_⟩ := sat
  exact constants iv present

/-- Satisfaction after dense renumbering, including all pins and ordered public words.
    Each dense address is the number of used representatives below its raw cell. -/
theorem finish_satisfied_iff (b : Builder) (w pub : Array UInt64)
    (bounds : ∀ i ∈ (prepare b).body.slots, i < b.values.size) :
    let p := prepare b
    let u := uses p.body b.values.size
    let rank := fun i => ((List.range i).filter (fun j => 0 < u[j]!)).length
    let read := fun i => w.getD (rank i) 0
    b.finishWithWires.circuit.Satisfied w pub ↔
      w.size = rank u.size ∧ Constraints p.body read ∧
      (∀ iv ∈ p.pins, u[iv.1]! > 0 → read iv.1 = iv.2) ∧ p.body.ports.map read = pub := by
  dsimp only
  let p := prepare b
  let u := uses p.body b.values.size
  let v := fun i : Word => b.values[i]!
  let ix := (compact u v u.size).1
  let n := (used u u.size).length
  let rank := fun i => (used u i).length
  let read := fun i => w.getD (rank i) 0
  let lookup := fun i => w.getD i 0
  have usedSlot (i : Word) (hi : i ∈ p.body.slots) : u[i]! > 0 := by
    rw [show u[i]! = _ from uses_eq_count p.body (bounds i hi)]
    exact List.count_pos_iff.mpr hi
  have valid (i : Word) (hi : u[i]! > 0) : i < u.size := by
    by_contra hb
    simp [getElem!_neg, hb] at hi
  have addr (i : Word) (hi : u[i]! > 0) : ix[i]! = rank i := index_eq u v (valid i hi) (valid i hi) hi
  have lt (i : Word) (hi : u[i]! > 0) : ix[i]! < n := by
    rw [addr i hi]
    have val := used_read (v := v) (valid i hi) hi
    rw [witness_eq] at val
    by_contra hb
    have bad : ¬rank i < (((used u u.size).map v).toArray).size := by simpa [n,rank] using hb
    change (((used u u.size).map v).toArray)[rank i]? = some _ at val
    have impossible := (Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt bad)).symm.trans val
    cases impossible
  rw [finish_eq]
  have nw : (compact u v u.size).2.size = n := by simp [witness_eq,n]
  change (denseCircuit p u ix (compact u v u.size).2.size).Satisfied w pub ↔ _
  rw [nw]
  let c := denseCircuit p u ix n
  have slots : c.slots = p.body.slots.map (ix[·]!) := slots_renumber _ _
  have cs : Constraints c lookup ↔ Constraints p.body (lookup ∘ (ix[·]!)) := renumber_iff _ _ _
  have on (i : Word) (hi : i ∈ p.body.slots) : lookup ix[i]! = read i := congrArg lookup (addr i (usedSlot i hi))
  have keep : Constraints p.body (lookup ∘ (ix[·]!)) ↔ Constraints p.body read := by
    exact ⟨constraints_of_agree _ _ _ on,constraints_of_agree _ _ _ (fun i h => (on i h).symm)⟩
  have ports : c.ports.map lookup = p.body.ports.map read := by
    change (renumber p.body _).ports.map lookup = _
    rw [renumber_ports]
    apply Array.map_congr_left
    intro i hi
    exact on i (List.mem_append_right _ (Array.mem_toList_iff.mpr hi))
  change c.Satisfied w pub ↔ w.size = n ∧ Constraints p.body read ∧
    (∀ iv ∈ p.pins, u[iv.1]! > 0 → read iv.1 = iv.2) ∧ p.body.ports.map read = pub
  constructor
  · rintro ⟨sz,_,hg,hp,hsh,pins,port⟩
    refine ⟨sz,keep.mp (cs.mp ⟨hg,hp,hsh⟩),?_,ports ▸ port⟩
    intro iv hm hu
    have h := pins _ ((pin_mem p u ix n _).mpr ⟨iv,hm,hu,rfl⟩)
    change lookup ix[iv.1]! = iv.2 at h
    simpa only [lookup,read,addr iv.1 hu] using h
  · rintro ⟨sz,hc,pins,port⟩
    obtain ⟨hg,hp,hsh⟩ := cs.mpr (keep.mpr hc)
    refine ⟨sz,?_,hg,hp,hsh,?_,ports.trans port⟩
    · intro i hm
      rw [sz] 
      rcases List.mem_append.mp hm with hm | hm
      · rw [slots] at hm
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
        exact lt _ (usedSlot j hj)
      · obtain ⟨jv,hj,rfl⟩ := List.mem_map.mp hm
        obtain ⟨j,hj,hu,rfl⟩ := (pin_mem p u ix n _).mp (Array.mem_toList_iff.mp hj)
        exact lt _ hu
    · intro iv hm
      obtain ⟨j,hj,hu,rfl⟩ := (pin_mem p u ix n _).mp hm
      change lookup ix[j.1]! = j.2
      simpa only [lookup,read,addr j.1 hu] using pins j hj hu


theorem finish_witness_read (b : Builder) (i : Word)
    (used : (uses (prepare b).body b.values.size)[i]! > 0) :
    let u := uses (prepare b).body b.values.size
    let rank := ((List.range i).filter (fun j => 0 < u[j]!)).length
    b.finishWithWires.witness[rank]? = some b.values[i]! := by
  let u := uses (prepare b).body b.values.size
  have bound : i < u.size := by
    by_contra h
    change u[i]! > 0 at used
    simp [getElem!_neg,h] at used
  rw [finish_eq]
  exact used_read (v := (b.values[·]!)) bound used

end VerifierCircuit.Proof
