module

public import VerifierCircuit.Proof.FinishLive
import all VerifierCircuit.Proof.FinishLive

/-! # Dead-gate elimination keeps each copy of a needed gate

`live` drops a gate only where each output limb has no other use. So a gate whose output limb a kept gate, an external
slot or a pin needs keeps each of its copies in the circuit (`live_count_of_needed`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

private theorem prune_needed_count (p : Array Bool) (ext : List Word) (gs kept : List Gate) (u : Counts)
    (sz : u.size = p.size) (bounds : ∀ i ∈ references gs kept ext, i < p.size)
    (counts : ∀ i < p.size, u[i]! = (references gs kept ext).count i) :
    let out := (gs.foldl (fun s g => pruneStep p g s) (u,kept)).2
    ∀ g, Needed p g (out.flatMap gateSlots ++ ext) → (gs ++ kept).count g ≤ out.count g := by
  induction gs generalizing u kept with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons,pruneStep]
    split
    next own =>
      let rs := references gs kept ext
      let u' := (gateSlots g).foldl (fun a j => a.modify j (· - 1)) u
      have eq : references (g :: gs) kept ext = gateSlots g ++ rs := by simp [references,rs,List.append_assoc]
      rw [eq] at counts bounds
      have cnt (i : Word) (hi : i < p.size) : u'[i]! = rs.count i := by
        rw [show u'[i]! = u[i]! - (gateSlots g).count i from dec_count _ _ _ (sz ▸ hi),counts i hi,List.count_append]
        omega
      intro a need
      by_cases same : a = g
      · subst same
        obtain ⟨k,lane,used⟩ := need
        have ownLane := List.all_eq_true.mp own k (by simp)
        dsimp only at ownLane
        cases pin : p[a.d[k]]! with
        | true =>
          rw [pin] at ownLane; simp only [ite_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ownLane
          rcases lane with h | h
          · exact (ownLane.1.1.1.1 h).elim
          · exact (h ownLane.1.1.1.2).elim
        | false =>
          have ownCount : u[a.d[k]]! = 1 := by rw [pin] at ownLane; simpa using ownLane
          have inGate : a.d[k] ∈ gateSlots a := by simp [gateSlots]
          have counted := counts _ (bounds _ (List.mem_append_left rs inGate))
          have otherCount : 0 < rs.count a.d[k] := by
            apply List.count_pos_iff.mpr
            rcases used with used | pinned
            · rcases List.mem_append.mp used with x | x
              · simpa only [rs,references,List.mem_append] using Or.inl (b := a.d[k] ∈ ext) (survivors_mem x)
              · exact List.mem_append_right _ x
            · exact (Bool.noConfusion (pin.symm.trans pinned))
          rw [List.count_append] at counted
          have ownPos := List.count_pos_iff.mpr inGate
          omega
      · rw [List.cons_append, List.count_cons_of_ne (Ne.symm same)]
        exact ih kept u' ((modify_size _ _ _).trans sz) (fun i h => bounds i (List.mem_append_right _ h)) cnt a need
    next =>
      have swap (i : Word) : (references gs (g :: kept) ext).count i = (references (g :: gs) kept ext).count i := by
        simp only [references,List.flatMap_cons,List.count_append]; ac_rfl
      intro a need
      have moved : ((g :: gs) ++ kept).count a = (gs ++ g :: kept).count a := by
        simp only [List.cons_append, List.count_cons, List.count_append]; omega
      rw [moved]
      apply ih (g :: kept) u sz _ (fun i h => (counts i h).trans (swap i).symm) a need
      intro i hi; apply bounds; simpa [references,or_assoc,or_left_comm,or_comm] using hi

/-- Each copy of a gate survives dead-gate elimination when a retained reference or pin needs a genuine output limb. -/
theorem live_count_of_needed (c : Circuit) (p : Array Bool) (bounds : ∀ i ∈ c.slots, i < p.size)
    {g : Gate} (k : Fin 3) (lane : k = 0 ∨ g.d[k] ≠ 0)
    (needed : g.d[k] ∈ ({c with gates := live c p} : Circuit).slots ∨ p[g.d[k]]! = true) :
    c.gates.toList.count g ≤ (live c p).toList.count g := by
  let ext := ({c with gates := #[]} : Circuit).slots
  have hs (gs : Array Gate) : ({c with gates := gs} : Circuit).slots = gs.toList.flatMap gateSlots ++ ext := by
    simp [Circuit.slots,ext,List.append_assoc]; congr 1; funext a; simp [gateSlots,List.append_assoc]
  have init : c.slots = c.gates.toList.flatMap gateSlots ++ ext := hs _
  have perm := List.Perm.flatMap_right gateSlots c.gates.toList.reverse_perm
  have count (i : Word) : (references c.gates.toList.reverse [] ext).count i = c.slots.count i := by
    simp only [references,List.flatMap_nil,List.append_nil,List.count_append,init,perm.count_eq i]
  have keep := prune_needed_count p ext c.gates.toList.reverse [] (uses c p.size)
    (by unfold uses; rw [modify_size,Array.size_replicate])
    (fun i h => bounds i (List.count_pos_iff.mp (count i ▸ List.count_pos_iff.mpr h)))
    (fun i h => (uses_eq_count c h).trans (count i).symm)
  rw [live_fold]
  simpa [List.count_reverse] using keep g ⟨k,lane,by simpa [hs,live_fold] using needed⟩

end VerifierCircuit.Proof
