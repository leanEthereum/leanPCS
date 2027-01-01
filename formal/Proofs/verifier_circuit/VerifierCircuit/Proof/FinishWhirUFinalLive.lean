module

public import VerifierCircuit.Proof.FinishWhirUClassesReach
public import VerifierCircuit.Proof.FinishDescriptorClasses
import all VerifierCircuit.Proof.FinishLive

/-! # Words that reach a kept copy class

`live` drops a gate only where each output limb has no other use. So a gate whose first output limb is also the first
output limb of another gate stays (`live_of_shared`). A copy class is kept where it holds a covered word
(`CoveredClass`) or the first output limbs of two different gates (`JoinedClass`), as a join of two gate outputs gives.
A word that reaches a kept class through the gates, each read at its first output limb, is in range and keeps a
compact address, or it is a two-use product output (`Reaches.kept_address_or_product`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof
open Spec.VerifierCircuit

private theorem first_count_le (xs : List Gate) (w : Word) :
    (xs.map fun g => g.d[0]).count w ≤ (xs.flatMap gateSlots).count w := by
  induction xs with
  | nil => simp
  | cons g gs ih =>
    have own : [g.d[0]].count w ≤ (gateSlots g).count w :=
      (List.Sublist.count_le w (List.singleton_sublist.mpr (by simp [gateSlots])))
    simp only [List.map_cons, List.flatMap_cons, List.count_append] at ih ⊢
    rw [List.count_cons]
    simp only [List.count_singleton] at own
    omega

private theorem first_count_references (gs kept : List Gate) (ext : List Word) (w : Word) :
    ((gs ++ kept).map fun g => g.d[0]).count w ≤ (references gs kept ext).count w := by
  have h := first_count_le (gs ++ kept) w
  simp only [List.flatMap_append, List.count_append] at h
  simp only [references, List.count_append]
  omega

private theorem prune_shared (p : Array Bool) (ext : List Word) (gs kept : List Gate) (u : Array Nat)
    (sz : u.size = p.size) (bounds : ∀ i ∈ references gs kept ext, i < p.size)
    (counts : ∀ i < p.size, u[i]! = (references gs kept ext).count i) :
    ∀ g ∈ gs ++ kept, 2 ≤ ((gs ++ kept).map fun h => h.d[0]).count g.d[0] →
      g ∈ (gs.foldl (fun s g => pruneStep p g s) (u, kept)).2 := by
  induction gs generalizing u kept with
  | nil => simpa using fun g hg _ => hg
  | cons g gs ih =>
    simp only [List.foldl_cons, pruneStep]
    split
    next own =>
      have single : (((g :: gs) ++ kept).map fun h => h.d[0]).count g.d[0] ≤ 1 := by
        have lane := List.all_eq_true.mp own 0 (by simp)
        have bound := bounds g.d[0] (by simp [references, gateSlots])
        have used : u[g.d[0]]! = 1 := by
          cases pin : p[g.d[0]]! <;> simp_all
        exact (first_count_references _ _ ext _).trans (counts _ bound ▸ used ▸ le_rfl)
      let rs := references gs kept ext
      let u' := (gateSlots g).foldl (fun a j => a.modify j (· - 1)) u
      have eq : references (g :: gs) kept ext = gateSlots g ++ rs := by simp [references, rs, List.append_assoc]
      rw [eq] at counts bounds
      have cnt (i : Word) (hi : i < p.size) : u'[i]! = rs.count i := by
        rw [show u'[i]! = u[i]! - (gateSlots g).count i from dec_count _ _ _ (sz ▸ hi), counts i hi,
          List.count_append]
        omega
      intro a ha many
      have ne : a.d[0] ≠ g.d[0] := fun e => by rw [e] at many; omega
      have mem : a ∈ gs ++ kept := by
        rcases List.mem_cons.mp (List.cons_append ▸ ha) with rfl | h
        · exact absurd rfl ne
        · exact h
      refine ih kept u' ((modify_size _ _ _).trans sz) (fun i h => bounds i (List.mem_append_right _ h)) cnt a
        mem ?_
      simpa [List.count_cons, Ne.symm ne] using many
    next =>
      have swap (i : Word) : (references gs (g :: kept) ext).count i = (references (g :: gs) kept ext).count i := by
        simp only [references, List.flatMap_cons, List.count_append]; ac_rfl
      intro a ha many
      apply ih (g :: kept) u sz _ (fun i h => (counts i h).trans (swap i).symm) a
      · simpa [or_assoc, or_left_comm, or_comm] using ha
      · simp only [List.map_append, List.map_cons, List.count_append, List.count_cons] at many ⊢
        omega
      · intro i hi; apply bounds; simpa [references, or_assoc, or_left_comm, or_comm] using hi

/-- `live` keeps a gate whose first output limb is the first output limb of another gate of the circuit. -/
theorem live_of_shared (c : Circuit) (p : Array Bool) (bounds : ∀ i ∈ c.slots, i < p.size) {g : Gate}
    (gate : g ∈ c.gates) (shared : 2 ≤ (c.gates.toList.map fun h => h.d[0]).count g.d[0]) : g ∈ live c p := by
  let ext := ({c with gates := #[]} : Circuit).slots
  have init : c.slots = c.gates.toList.flatMap gateSlots ++ ext := by
    simp [Circuit.slots, ext, List.append_assoc]; congr 1; funext a; simp [gateSlots, List.append_assoc]
  have perm := List.Perm.flatMap_right gateSlots c.gates.toList.reverse_perm
  have count (i : Word) : (references c.gates.toList.reverse [] ext).count i = c.slots.count i := by
    simp only [references, List.flatMap_nil, List.append_nil, List.count_append, init, perm.count_eq i]
  have keep := prune_shared p ext c.gates.toList.reverse [] (uses c p.size)
    (by unfold uses; rw [modify_size, Array.size_replicate])
    (fun i h => bounds i (List.count_pos_iff.mp (count i ▸ List.count_pos_iff.mpr h)))
    (fun i h => (uses_eq_count c h).trans (count i).symm)
  rw [live_fold]
  apply Array.mem_toList_iff.mp
  exact keep g (by simpa using gate) (by simpa [List.map_reverse, List.count_reverse] using shared)

/-- The copy class of the word holds the first output limbs of two different gates. -/
def JoinedClass (b : Builder) (j : Word) : Prop :=
  j < b.parent.size ∧ ∃ g ∈ b.circuit.gates, ∃ h ∈ b.circuit.gates, g ≠ h ∧ g.d[0] < b.parent.size ∧
    h.d[0] < b.parent.size ∧ root b.parent g.d[0] = root b.parent j ∧ root b.parent h.d[0] = root b.parent j

/-- The copy class of the word holds a covered word or the first output limbs of two different gates. -/
def KeptClass (b : Builder) (j : Word) : Prop := CoveredClass b j ∨ JoinedClass b j

/-- A joined class stays joined where the recording grows. -/
theorem JoinedClass.grow {s t : Builder} {j : Word} (h : JoinedClass s j) (hs : AllocationForest s)
    (g : RecordingGrowth s t) : JoinedClass t j := by
  obtain ⟨hj, x, hx, y, hy, ne, bx, bY, ex, ey⟩ := h
  have size : s.parent.size ≤ t.parent.size :=
    hs.allocated.size ▸ (g.allocationForest hs).allocated.size ▸ g.size
  exact ⟨hj.trans_le size, x, g.gates _ hx, y, g.gates _ hy, ne, bx.trans_le size, bY.trans_le size,
    g.sameRoot bx hj ex, g.sameRoot bY hj ey⟩

/-- A kept class stays kept where the recording grows. -/
theorem KeptClass.grow {s t : Builder} {j : Word} (h : KeptClass s j) (hs : AllocationForest s)
    (g : RecordingGrowth s t) : KeptClass t j := by
  have size : s.parent.size ≤ t.parent.size :=
    hs.allocated.size ▸ (g.allocationForest hs).allocated.size ▸ g.size
  refine h.imp (fun ⟨hj, k, hk, source, eq⟩ => ?_) fun c => c.grow hs g
  exact ⟨hj.trans_le size, k, hk.trans_le size, g.covered source, g.sameRoot hk hj eq⟩

/-- The root of a word, in the slots of the live copied circuit or pinned. -/
def LiveRoot (b : Builder) (j : Word) : Prop :=
  root b.parent j ∈ ({copyCircuit b with gates := live (copyCircuit b) (pinFlags b)} : Circuit).slots ∨
    (pinFlags b)[root b.parent j]! = true

private theorem two_count {α : Type} (f : α → Word) {l : List α} {g h : α} (hg : g ∈ l) (hh : h ∈ l) (ne : g ≠ h)
    {r : Word} (fg : f g = r) (fh : f h = r) : 2 ≤ (l.map f).count r := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hg
  have one (xs : List α) (m : h ∈ xs) : 1 ≤ (xs.map f).count r :=
    List.count_pos_iff.mpr (fh ▸ List.mem_map_of_mem m)
  simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, fg, beq_self_eq_true,
    ↓reduceIte]
  rcases List.mem_append.mp hh with m | m
  · have := one pre m; omega
  · rcases List.mem_cons.mp m with e | m
    · exact absurd e.symm ne
    · have := one post m; omega

private theorem mapped_gate {b : Builder} {g : Gate} (hg : g ∈ b.circuit.gates) :
    (⟨g.a.map (copyRepresentative b), g.b.map (copyRepresentative b), g.c.map (copyRepresentative b),
      g.d.map (copyRepresentative b)⟩ : Gate) ∈ (copyCircuit b).gates :=
  Array.mem_map.mpr ⟨_, hg, rfl⟩

private theorem live_slot {c : Circuit} {p : Array Bool} {g : Gate} (hg : g ∈ live c p) {i : Word}
    (hi : i ∈ gateSlots g) : i ∈ ({c with gates := live c p} : Circuit).slots := by
  have : i ∈ (live c p).toList.flatMap gateSlots := List.mem_flatMap.mpr ⟨g, Array.mem_toList_iff.mpr hg, hi⟩
  simp only [Circuit.slots, List.mem_append]
  exact .inl (.inl (.inl this))

/-- The root of a word of a kept class is in the slots of the live copied circuit or pinned. -/
theorem KeptClass.liveRoot {b : Builder} (hb : ForestReady b) {j : Word} (h : KeptClass b j) : LiveRoot b j := by
  have forest : AllocationForest b := hb.toFinishReady
  have rep := copyRepresentative_root forest
  rcases h with ⟨_, k, _, cover, eq⟩ | ⟨_, x, hx, y, hy, ne, _, _, ex, ey⟩
  · have dep := ((RawDependency.covered cover).copied forest).live (copied_slots_bounded forest)
    rwa [rep, eq] at dep
  · let c := copyCircuit b
    let f := fun g : Gate => (⟨g.a.map (copyRepresentative b), g.b.map (copyRepresentative b),
      g.c.map (copyRepresentative b), g.d.map (copyRepresentative b)⟩ : Gate)
    have many : 2 ≤ (b.circuit.gates.toList.map fun g => (f g).d[0]).count (root b.parent j) :=
      two_count _ (Array.mem_toList_iff.mpr hx) (Array.mem_toList_iff.mpr hy) ne
        (by simp [f, rep, ex]) (by simp [f, rep, ey])
    have kept : f x ∈ live c (pinFlags b) := by
      refine live_of_shared c _ (copied_slots_bounded forest) (mapped_gate hx) ?_
      have form : c.gates.toList = b.circuit.gates.toList.map f := by simp [c, copyCircuit, renumber, f]
      rw [form, List.map_map]
      have e : (f x).d[0] = root b.parent j := by simp [f, rep, ex]
      exact e ▸ many
    have e : (f x).d[0] = root b.parent j := by simp [f, rep, ex]
    exact .inl (live_slot kept (e ▸ by simp [gateSlots]))

/-- A word that reaches a kept class through the gates has a root in the slots of the live copied circuit or a
pinned root. -/
theorem Reaches.liveRoot {b : Builder} (hb : ForestReady b) {j : Word} (r : Reaches b (KeptClass b) j) :
    LiveRoot b j := by
  have forest : AllocationForest b := hb.toFinishReady
  have rep := copyRepresentative_root forest
  induction r with
  | here h => exact h.liveRoot hb
  | @gate g i hg _ word out =>
    have needed : (g.d.map (copyRepresentative b))[0] ∈
        ({copyCircuit b with gates := live (copyCircuit b) (pinFlags b)} : Circuit).slots ∨
        (pinFlags b)[(g.d.map (copyRepresentative b))[0]]! = true := by
      have e : (g.d.map (copyRepresentative b))[0] = root b.parent g.d[0] := by simp [rep]
      rw [e]; exact out
    have kept := live_gate_of_needed _ _ (copied_slots_bounded forest) (mapped_gate hg) 0 (.inl rfl) needed
    have image := List.mem_map_of_mem (f := copyRepresentative b) word
    refine .inl (live_slot kept ?_)
    simpa only [gateSlots, Vector.toList_map, List.map_append, rep] using image

/-- A word in range whose root is in the slots of the live copied circuit or pinned keeps a compact address, or it is
a two-use product output. -/
theorem LiveRoot.address_or_product {b : Builder} (hb : ForestReady b) {i : Word} (bound : i < b.parent.size)
    (h : LiveRoot b i) : Addressable b i ∨ twoUseProduct b i := by
  have ready : AllocationForest b := hb.toFinishReady
  let c := copyCircuit b
  let p := pinFlags b
  let q := {c with gates := live c p}
  let r := root b.parent i
  change Addressable b i ∨ ((uses q p.size)[r]! = 2 ∧ ∃ g ∈ q.gates, g.c = zeroExt ∧ r ∈ g.d.toList)
  have pinBound := fun k j h => ready.allocated.size ▸ (ready.allocated.pin k j h).1
  have size : r < b.values.size := ready.allocated.size ▸ (root_le b.parent i).trans_lt bound
  have classAt (j : Word) (v : UInt64) (cache : b.constants[v]? = some j) (e : r = j) :
      Addressable b i := by
    refine .inr ⟨v, (class_pin_iff b ready.downward pinBound r v).mpr ⟨j, cache, ?_⟩⟩
    rw [← e]
    change root b.parent (root b.parent i) = root b.parent i
    rw [root, ite_eq_right (root_terminal _ _)]
  have p0 : p[0]! = true := (forest_pinFlags ready 0 (Nat.zero_lt_of_lt ready.allocated.base)).mpr
    ⟨0, (class_pin_iff b ready.downward pinBound 0 0).mpr ⟨0, ready.zero, Nat.eq_zero_of_le_zero (root_le _ _)⟩⟩
  by_cases z : r = 0
  · exact .inl (classAt _ _ ready.zero z)
  by_cases one : r = 1
  · exact .inl (classAt _ _ ready.one one)
  by_cases target : (uses q p.size)[r]! = 2 ∧ ∃ g ∈ q.gates, g.c = zeroExt ∧ r ∈ g.d.toList
  · exact .inr target
  have safe : (∀ g ∈ q.gates, g.c = zeroExt → r ∉ g.d.toList) ∨ (uses q p.size)[r]! ≠ 2 := by
    by_cases count : (uses q p.size)[r]! = 2
    · exact .inl fun g hg hz hr => target ⟨count, g, hg, hz, hr⟩
    · exact .inr count
  rcases h with hit | pin
  · have part (gs : Array Gate) : ({c with gates := gs} : Circuit).slots =
        gs.toList.flatMap gateSlots ++ externalSlots c := by
      simp [Circuit.slots, externalSlots, List.append_assoc]; congr 1; funext g; simp [gateSlots, List.append_assoc]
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

end VerifierCircuit.Proof
