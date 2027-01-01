module

public import VerifierCircuit.Proof.Renumber
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import LeanPcs.Field
public import Mathlib.Tactic.ToDual
public import LeanPCS.Spec.VerifierCircuit.Builder

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

def gateSlots (g : Gate) := g.a.toList ++ g.b.toList ++ g.c.toList ++ g.d.toList

private abbrev Counts := Array Nat
private abbrev LiveState := Counts × List Gate

private def pruneStep (pinned : Array Bool) (g : Gate) (s : LiveState) : LiveState :=
  if ownsOutput g pinned s.1 0 then
    ((gateSlots g).foldl (fun u i => u.modify i (· - 1)) s.1, s.2)
  else (s.1, g :: s.2)

private theorem live_fold (c : Circuit) (p : Array Bool) :
    live c p = (c.gates.toList.reverse.foldl (fun s g => pruneStep p g s) (uses c p.size, [])).2.toArray := by
  unfold live
  simp only [List.forIn_pure_yield_eq_foldl, pure_bind, Id.run]
  change ((forIn (m := Id) c.gates.toList.reverse (uses c p.size, []) _ : LiveState)).2.toArray = _
  have loop := List.forIn_pure_yield_eq_foldl (m := Id) (l := c.gates.toList.reverse)
    (pruneStep p) (uses c p.size, [])
  apply congrArg (fun s : LiveState => s.2.toArray)
  refine Eq.trans ?_ loop
  congr 1
  funext g s
  dsimp [pruneStep, gateSlots]
  split <;> rfl

private theorem prune_sublist (p : Array Bool) (gs : List Gate) (u : Counts) (keep : List Gate) :
    (gs.foldl (fun s g => pruneStep p g s) (u,keep)).2.Sublist (gs.reverse ++ keep) := by
  induction gs generalizing u keep with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, pruneStep, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    split
    · exact (ih _ keep).trans ((List.Sublist.cons _ (List.Sublist.refl keep)).append_left _)
    · exact ih _ _

theorem live_sublist (c : Circuit) (p : Array Bool) :
    (live c p).toList.Sublist c.gates.toList := by
  rw [live_fold]
  simpa using prune_sublist p c.gates.toList.reverse (uses c p.size) []

theorem live_preserves (c : Circuit) (p : Array Bool) (w : Word → UInt64)
    (hw : Constraints c w) : Constraints { c with gates := live c p } w := by
  refine ⟨fun g hg => hw.1 g ?_, hw.2⟩
  exact Array.mem_toList_iff.mp ((live_sublist c p).subset (Array.mem_toList_iff.mpr hg))

private theorem uses_count (xs : List Word) (u : Array Nat) (i : Nat) (hi : i < u.size) :
    (xs.foldl (fun a j => a.modify j (· + 1)) u)[i]! = u[i] + xs.count i := by
  induction xs generalizing u with
  | nil => simp [hi]
  | cons j js ih =>
    simp only [List.foldl_cons, List.count_cons]
    rw [ih (u.modify j (· + 1)) (by simpa using hi)]
    by_cases eq : i = j
    · subst j
      rw [Array.getElem_modify_self]; simp; omega
    · rw [Array.getElem_modify_of_ne (Ne.symm eq)]; simp [Ne.symm eq]

theorem uses_eq_count (c : Circuit) {n i : Nat} (hi : i < n) :
    (uses c n)[i]! = c.slots.count i := by
  unfold uses
  rw [uses_count _ _ _ (by simpa using hi)]
  simp

private theorem three_entries (x : Ext) : x.toList = [x[0], x[1], x[2]] := by
  have h : x = #v[x[0], x[1], x[2]] := by
    ext i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ => rfl
  exact congrArg Vector.toList h

private theorem unique_lane (d : Ext) (k l : Fin 3) (h : d[k] = d[l])
    (count : d.toList.count d[k] ≤ 1) : k = l := by
  rw [three_entries, List.count_cons, List.count_cons, List.count_cons, List.count_nil] at count
  fin_cases k <;> fin_cases l <;> first | rfl | (exfalso; simp_all)
  all_goals omega

private theorem read_eq (x : Ext) (u w : Word → UInt64)
    (eq : ∀ i ∈ x.toList, u i = w i) : readExt u x = readExt w x := by
  simp only [readExt]
  rw [eq _ (by simp), eq _ (by simp), eq _ (by simp)]

private theorem read_inK (x : Ext) (w : Word → UInt64) (hz : w 0 = 0) (hx : inK x) :
    readExt w x = Spec.Field.ofK ⟨w x[0]⟩ := by
  simp [inK] at hx
  simp [readExt, hx, hz, Spec.Field.ofK]
  rfl

/-- An owned output can be assigned to the product plus addend while every remaining
    reference and every pin keeps its value. -/
theorem extend_owned_gate (g : Gate) (p : Array Bool) (u : Array Nat) (rest : List Word) (reads : Nat)
    (hu : ∀ k : Fin 3, (gateSlots g ++ rest).count g.d[k] + reads ≤ u[g.d[k]]!)
    (own : ownsOutput g p u reads) (w : Word → UInt64) (hz : w 0 = 0) :
    ∃ v, g.Holds v ∧ (∀ i, i ∈ g.a.toList ++ g.b.toList ++ g.c.toList ∨ i ∈ rest → v i = w i) ∧
      (∀ i, p[i]! = true → v i = w i) := by
  classical
  let inputs := g.a.toList ++ g.b.toList ++ g.c.toList
  let out := readExt w g.a * readExt w g.b + readExt w g.c
  let v (i : Word) : UInt64 :=
    if p[i]! then w i else
    if h : ∃ k : Fin 3, g.d[k] = i then (words out)[h.choose] else w i
  have lanes (k : Fin 3) := List.all_eq_true.mp own k (by simp)
  have count (k : Fin 3) (h : p[g.d[k]]! = false) :
      inputs.count g.d[k] + g.d.toList.count g.d[k] + rest.count g.d[k] ≤ 1 := by
    have he := lanes k
    dsimp only at he
    rw [h] at he
    have hc : u[g.d[k]]! = 1 + reads := beq_iff_eq.mp he
    have bound := hu k
    rw [hc] at bound
    simpa only [Nat.add_le_add_iff_right,gateSlots,inputs,List.count_append] using bound
  have occurs (k : Fin 3) : 0 < g.d.toList.count g.d[k] := List.count_pos_iff.mpr (by simp)
  have same (i : Word) (hm : i ∈ inputs ∨ i ∈ rest) : v i = w i := by
    dsimp only [v]
    split
    · rfl
    split
    next existsLane =>
      obtain ⟨k,rfl⟩ := existsLane
      have h := count k (by simpa using ‹¬ _ = true›)
      have ho := occurs k
      rcases hm with hm | hm <;> have pos := List.count_pos_iff.mpr hm <;> omega
    next => rfl
  have assigned (k : Fin 3) : v g.d[k] = (words out)[k] := by
    dsimp only [v]
    split
    next hp =>
      have he := lanes k
      dsimp only at he
      rw [ite_eq_left hp] at he
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at he
      obtain ⟨⟨⟨⟨hk, hzero⟩,ha⟩,hb⟩,hc⟩ := he
      rw [hzero, hz]
      have base := LeanPcs.Field.ofK_mul (⟨w g.a[0]⟩ : Spec.Field.K) ⟨w g.b[0]⟩
      dsimp only [out]
      rw [read_inK _ _ hz ha, read_inK _ _ hz hb, read_inK _ _ hz hc, ← base, ← LeanPcs.Field.ofK_add]
      fin_cases k <;> first | contradiction | rfl
    next hp =>
      have ex : ∃ l : Fin 3, g.d[l] = g.d[k] := ⟨k,rfl⟩
      simp only [ex, ↓reduceDIte]
      exact congrArg (fun l : Fin 3 => (words out)[l]) (unique_lane _ ex.choose k ex.choose_spec (by
        rw [ex.choose_spec]
        have h := count k (by simpa using hp)
        omega))
  refine ⟨v, ?_, same, fun i hp => by simp [v, hp]⟩
  unfold Gate.Holds
  rw [read_eq g.a v w (fun i hi => same i (.inl (by simp [inputs, hi]))),
      read_eq g.b v w (fun i hi => same i (.inl (by simp [inputs, hi]))),
      read_eq g.c v w (fun i hi => same i (.inl (by simp [inputs, hi])))]
  change Spec.Field.E.ofLimbs ⟨v g.d[0]⟩ ⟨v g.d[1]⟩ ⟨v g.d[2]⟩ = out
  exact Spec.Field.E.ext_c (congrArg Spec.Field.K.ofLane (assigned 0))
    (congrArg Spec.Field.K.ofLane (assigned 1)) (congrArg Spec.Field.K.ofLane (assigned 2))


theorem extend_dead_gate (g : Gate) (p : Array Bool) (u : Array Nat) (rest : List Word)
    (hu : ∀ k : Fin 3, u[g.d[k]]! = ((gateSlots g) ++ rest).count g.d[k])
    (own : ownsOutput g p u 0) (w : Word → UInt64) (hz : w 0 = 0) :
    ∃ v, g.Holds v ∧ (∀ i ∈ rest, v i = w i) ∧ (∀ i, p[i]! = true → v i = w i) := by
  obtain ⟨v,h,keep,pins⟩ := extend_owned_gate g p u rest 0 (fun k => by rw [hu k]; simp) own w hz
  exact ⟨v,h,fun i hi => keep i (.inr hi),pins⟩

private def references (gs : List Gate) (keep : List Gate) (external : List Word) :=
  gs.flatMap gateSlots ++ keep.flatMap gateSlots ++ external

private theorem modify_size (xs : List Word) (u : Counts) (f : Nat → Nat) :
    (xs.foldl (fun a j => a.modify j f) u).size = u.size := by
  induction xs generalizing u with
  | nil => rfl
  | cons j js ih => simp only [List.foldl_cons, ih, Array.size_modify]

private theorem dec_count (xs : List Word) (u : Counts) (i : Word) (hi : i < u.size) :
    (xs.foldl (fun a j => a.modify j (· - 1)) u)[i]! = u[i]! - xs.count i := by
  induction xs generalizing u with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, List.count_cons]
    have hj : i < (u.modify j (· - 1)).size := by simpa using hi
    rw [ih _ hj]
    simp only [getElem!_pos, hj, hi, Array.getElem_modify]
    by_cases eq : j = i <;> simp [eq]; omega

private theorem gate_agree {g : Gate} {v w : Word → UInt64} (he : ∀ i ∈ gateSlots g, v i = w i) :
    g.Holds v ↔ g.Holds w := by
  simp only [Gate.Holds]
  rw [read_eq g.a v w (fun i hi => he _ (by simp [gateSlots, hi])),
      read_eq g.b v w (fun i hi => he _ (by simp [gateSlots, hi])),
      read_eq g.c v w (fun i hi => he _ (by simp [gateSlots, hi])),
      read_eq g.d v w (fun i hi => he _ (by simp [gateSlots, hi]))]

private theorem survivors_mem {p : Array Bool} {gs keep : List Gate} {u : Counts} {i : Word}
    (hi : i ∈ ((gs.foldl (fun s g => pruneStep p g s) (u,keep)).2).flatMap gateSlots) :
    i ∈ gs.flatMap gateSlots ∨ i ∈ keep.flatMap gateSlots := by
  obtain ⟨g,hg,hi⟩ := List.mem_flatMap.mp hi
  rcases List.mem_append.mp ((prune_sublist p gs u keep).subset hg) with h | h
  · exact .inl (List.mem_flatMap.mpr ⟨g,List.mem_reverse.mp h,hi⟩)
  · exact .inr (List.mem_flatMap.mpr ⟨g,h,hi⟩)

private theorem prune_extend (p : Array Bool) (external : List Word) (pzero : p[0]! = true)
    (gs keep : List Gate) (u : Counts) (sz : u.size = p.size)
    (bounds : ∀ i ∈ references gs keep external, i < p.size)
    (counts : ∀ i < p.size, u[i]! = (references gs keep external).count i)
    (w : Word → UInt64) (hz : w 0 = 0) :
    let out := (gs.foldl (fun s g => pruneStep p g s) (u,keep)).2
    (∀ g ∈ out, g.Holds w) →
    ∃ v, (∀ g ∈ gs ++ keep, g.Holds v) ∧
      (∀ i, i ∈ out.flatMap gateSlots ∨ i ∈ external ∨ p[i]! = true → v i = w i) := by
  induction gs generalizing u keep with
  | nil => exact fun hw => ⟨w, by simpa using hw, fun _ _ => rfl⟩
  | cons g gs ih =>
    dsimp only [List.foldl_cons, pruneStep]
    split
    next own =>
      let refs := references gs keep external
      let u' := (gateSlots g).foldl (fun a j => a.modify j (· - 1)) u
      have he : references (g :: gs) keep external = gateSlots g ++ refs := by
        simp [references, refs, List.append_assoc]
      rw [he] at counts bounds
      have hc (i : Word) (hi : i < p.size) : u'[i]! = refs.count i := by
        rw [show u'[i]! = u[i]! - (gateSlots g).count i from dec_count _ _ _ (sz ▸ hi),
            counts i hi, List.count_append]
        omega
      intro hw
      obtain ⟨v,hg,hv⟩ := ih keep u' ((modify_size _ _ _).trans sz) (fun i h =>
          bounds i (List.mem_append_right _ h)) hc hw
      have ho (k : Fin 3) := counts g.d[k] (bounds _ (by simp [gateSlots]))
      obtain ⟨v',hg',keepRefs,pins⟩ := extend_dead_gate g p u refs ho own v ((hv 0 (.inr (.inr pzero))).trans hz)
      refine ⟨v', ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hg'
        · apply (gate_agree (g := a) (w := v) ?_).mpr (hg a ha)
          intro i hi
          apply keepRefs
          have hm := List.mem_flatMap.mpr ⟨a,ha,hi⟩
          simpa [refs, references, List.flatMap_append] using List.mem_append_left external hm
      · intro i hi
        refine Eq.trans ?_ (hv i hi)
        rcases hi with hm | hm | pin
        · exact keepRefs _ (by simpa [refs, references, or_assoc] using
              (Or.inl (survivors_mem hm) : (i ∈ gs.flatMap gateSlots ∨ i ∈ keep.flatMap gateSlots) ∨ i ∈ external))
        · exact keepRefs _ (List.mem_append_right _ hm)
        · exact pins i pin
    next =>
      have same (i : Word) :
          (references gs (g :: keep) external).count i = (references (g :: gs) keep external).count i := by
        simp only [references, List.flatMap_cons, List.count_append]
        ac_rfl
      intro hw
      obtain ⟨v,hg,hv⟩ := ih (g :: keep) u sz (fun i h => bounds i (by
        simpa [references, or_assoc, or_comm, or_left_comm] using h)) (fun i h => (counts i h).trans (same i).symm) hw
      exact ⟨v, fun a h => hg a (by simpa [or_assoc, or_comm, or_left_comm] using h), hv⟩

/-- Every assignment to the live gates extends to every original gate, with the same
    values at all surviving references and pins. Cell zero supplies base-field padding. -/
theorem live_extends (c : Circuit) (p : Array Bool) (w : Word → UInt64)
    (bounds : ∀ i ∈ c.slots, i < p.size) (pzero : p[0]! = true) (hz : w 0 = 0)
    (hw : ∀ g ∈ live c p, g.Holds w) :
    ∃ v, (∀ g ∈ c.gates, g.Holds v) ∧
      ∀ i, i ∈ ({c with gates := live c p} : Circuit).slots ∨ p[i]! = true → v i = w i := by
  let extra := ({c with gates := #[]} : Circuit).slots
  have hs (gs : Array Gate) : ({c with gates := gs} : Circuit).slots = gs.toList.flatMap gateSlots ++ extra := by
    simp [Circuit.slots, extra, List.append_assoc]
    congr 1
    funext g
    simp [gateSlots, List.append_assoc]
  have init : c.slots = c.gates.toList.flatMap gateSlots ++ extra := hs _
  have perm := List.Perm.flatMap_right gateSlots c.gates.toList.reverse_perm
  have equal (i : Word) : (references c.gates.toList.reverse [] extra).count i = c.slots.count i := by
    simp only [references, List.flatMap_nil, List.append_nil, List.count_append, init, perm.count_eq i]
  have h := prune_extend p extra pzero c.gates.toList.reverse [] (uses c p.size)
    (by unfold uses; rw [modify_size, Array.size_replicate])
  have result := h (fun i hi => bounds i (List.count_pos_iff.mp (equal i ▸ List.count_pos_iff.mpr hi)))
    (fun i hi => (uses_eq_count c hi).trans (equal i).symm) w hz
  rw [live_fold] at hw
  obtain ⟨v,hg,hv⟩ := result (by simpa using hw)
  refine ⟨v, fun g hm => hg g (by simpa using hm), ?_⟩
  intro i hi
  apply hv i
  simpa [hs, live_fold, or_assoc] using hi

private def Needed (p : Array Bool) (g : Gate) (slots : List Word) : Prop :=
  ∃ k : Fin 3, (k = 0 ∨ g.d[k] ≠ 0) ∧ (g.d[k] ∈ slots ∨ p[g.d[k]]! = true)

private theorem prune_needed (p : Array Bool) (ext : List Word) (gs kept : List Gate) (u : Counts)
    (sz : u.size = p.size) (bounds : ∀ i ∈ references gs kept ext, i < p.size)
    (counts : ∀ i < p.size, u[i]! = (references gs kept ext).count i) :
    let out := (gs.foldl (fun s g => pruneStep p g s) (u,kept)).2
    ∀ g ∈ gs ++ kept, Needed p g (out.flatMap gateSlots ++ ext) → g ∈ out := by
  induction gs generalizing u kept with
  | nil => simpa only [List.foldl_nil,List.nil_append] using fun g (hg : g ∈ kept) _ => hg
  | cons g gs ih =>
    simp only [List.foldl_cons,pruneStep,List.cons_append,List.mem_cons]
    split
    next own =>
      let rs := references gs kept ext
      let u' := (gateSlots g).foldl (fun a j => a.modify j (· - 1)) u
      have eq : references (g :: gs) kept ext = gateSlots g ++ rs := by simp [references,rs,List.append_assoc]
      rw [eq] at counts bounds
      have cnt (i : Word) (hi : i < p.size) : u'[i]! = rs.count i := by
        rw [show u'[i]! = u[i]! - (gateSlots g).count i from dec_count _ _ _ (sz ▸ hi),counts i hi,List.count_append]
        omega
      intro a ha need
      rcases ha with rfl | other
      · obtain ⟨k,lane,used⟩ := need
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
      · exact ih kept u' ((modify_size _ _ _).trans sz) (fun i h =>
          bounds i (List.mem_append_right _ h)) cnt a other need
    next =>
      have swap (i : Word) : (references gs (g :: kept) ext).count i = (references (g :: gs) kept ext).count i := by
        simp only [references,List.flatMap_cons,List.count_append]; ac_rfl
      intro a ha need
      apply ih (g :: kept) u sz _ (fun i h => (counts i h).trans (swap i).symm) a _ need
      · intro i hi; apply bounds; simpa [references,or_assoc,or_left_comm,or_comm] using hi
      · simpa [or_assoc,or_left_comm,or_comm] using ha

/-- A gate survives dead-gate elimination when a retained reference or pin needs a genuine output limb. -/
theorem live_gate_of_needed (c : Circuit) (p : Array Bool) (bounds : ∀ i ∈ c.slots, i < p.size)
    {g : Gate} (gate : g ∈ c.gates) (k : Fin 3) (lane : k = 0 ∨ g.d[k] ≠ 0)
    (needed : g.d[k] ∈ ({c with gates := live c p} : Circuit).slots ∨ p[g.d[k]]! = true) : g ∈ live c p := by
  let ext := ({c with gates := #[]} : Circuit).slots
  have hs (gs : Array Gate) : ({c with gates := gs} : Circuit).slots = gs.toList.flatMap gateSlots ++ ext := by
    simp [Circuit.slots,ext,List.append_assoc]; congr 1; funext a; simp [gateSlots,List.append_assoc]
  have init : c.slots = c.gates.toList.flatMap gateSlots ++ ext := hs _
  have perm := List.Perm.flatMap_right gateSlots c.gates.toList.reverse_perm
  have count (i : Word) : (references c.gates.toList.reverse [] ext).count i = c.slots.count i := by
    simp only [references,List.flatMap_nil,List.append_nil,List.count_append,init,perm.count_eq i]
  have keep := prune_needed p ext c.gates.toList.reverse [] (uses c p.size)
    (by unfold uses; rw [modify_size,Array.size_replicate])
    (fun i h => bounds i (List.count_pos_iff.mp (count i ▸ List.count_pos_iff.mpr h)))
    (fun i h => (uses_eq_count c h).trans (count i).symm)
  rw [live_fold]
  apply Array.mem_toList_iff.mp
  apply keep g (by simpa using gate)
  exact ⟨k,lane,by simpa [hs,live_fold] using needed⟩

end VerifierCircuit.Proof
