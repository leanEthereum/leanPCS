-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Graph.Batch
public import Pi1.Hazard.CombineRec
public import Pi1.Hazard.Weights
public import Pi1.Hazard.TailBatch

/-!
# The tail: the merges and the batch

After `reduceRels` (`Pi1.Graph.sim_reduceRels`), `reduce` merges the relations (`combineAll`: by node on the recorder,
by value on `E`) and batches the claims (`tailOf`).

* **`sim_tailT`**: the recorder's tail simulates `tailT`, the batch of the claims the recorder merges, read at
  values (`combineAllT`, `combineAll_record`); the ring switch's term is at least its column's variables long
  (`combineT_ring_length_out`), as `Pi1.Graph.sim_batch` asks. No hypothesis on `t`.
* **`tailT_eq`**: off `Z_bad`'s roots (`zbAt shape out ≠ 0`), `tailT` is the verifier's tail: the claims merged by
  node and by value have the same values and weights (`weightAtE_combineT_out`), and the batch reads them only
  through those (`batch_congr`).
-/

@[expose] public section

namespace Pi1.Hazard

open LeanVM.Parameters Spec Spec.Pi1 Pi1.Sound.Code Pi1.Ids Pi1.Graph

variable {env : Env}

/-! ## Relations read at a valuation -/

theorem forall₂_mem {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {a : α}
    (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- The relations' nodes are below `n` (`NodesIn` of a recorder of `n` nodes). -/
abbrev NodesBelow (n : Nat) (rels : List (Relation Nat)) : Prop :=
  ∀ rel ∈ rels, rel.value < n ∧ ∀ tm ∈ rel.terms, tm.coefficient < n ∧ ∀ a ∈ tm.point, a < n

theorem nodesBelow_of_rel {w : Val} {rels : List (Relation Nat)} {rels' : List (Relation E)}
    (h : List.Forall₂ (Rel.R w) rels rels') : NodesBelow w.size rels := by
  intro rel hrel
  obtain ⟨rel', -, hr⟩ := forall₂_mem h hrel
  refine ⟨hr.2.1, fun tm htm ↦ ?_⟩
  obtain ⟨tm', -, ht⟩ := forall₂_mem hr.1 htm
  refine ⟨ht.2.2.2.1, fun a ha ↦ ?_⟩
  obtain ⟨a', -, hpa⟩ := forall₂_mem ht.2.1 ha
  exact hpa.1

theorem tagRels_congr {v v' : Nat → E} {n : Nat} (hv : ∀ a < n, v a = v' a) {rels : List (Relation Nat)}
    (h : NodesBelow n rels) : tagRels v rels = tagRels v' rels := by
  unfold tagRels
  refine List.map_congr_left fun rel hrel ↦ ?_
  obtain ⟨h1, h2⟩ := h rel hrel
  have ht : rel.terms.map (tagTerm v) = rel.terms.map (tagTerm v') := List.map_congr_left fun tm htm ↦ by
    obtain ⟨h3, h4⟩ := h2 tm htm
    have hp : tm.point.map (tagS v) = tm.point.map (tagS v') := List.map_congr_left fun a ha ↦ by
      simp only [tagS, hv _ (h4 a ha)]
    simp only [tagTerm, hp, tagS, hv _ h3]
  simp only [tagRel, ht, tagS, hv _ h1]

theorem map_v_of_rel {w : Val} : ∀ {l : List Nat} {l' : List E}, List.Forall₂ (Rel.R w) l l' → l.map w.v = l'
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons ha hl => by rw [List.map_cons, ha.2, map_v_of_rel hl]

theorem term_of_rel {w : Val} {t : Term Nat} {t' : Term E} (h : Rel.R w t t') :
    (⟨t.column, t.point.map w.v, t.twist, w.v t.coefficient⟩ : Term E) = t' := by
  obtain ⟨c', p', tw', co'⟩ := t'
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  rw [h1, map_v_of_rel h2, h3, h4.2]

theorem terms_of_rel {w : Val} : ∀ {l : List (Term Nat)} {l' : List (Term E)}, List.Forall₂ (Rel.R w) l l' →
    (l.map fun t ↦ (⟨t.column, t.point.map w.v, t.twist, w.v t.coefficient⟩ : Term E)) = l'
  | [], [], _ => rfl
  | _ :: _, _ :: _, .cons ha hl => by rw [List.map_cons, term_of_rel ha, terms_of_rel hl]

theorem rels_of_rel {w : Val} : ∀ {l : List (Relation Nat)} {l' : List (Relation E)}, List.Forall₂ (Rel.R w) l l' →
    (l.map fun r ↦ (⟨r.terms.map fun t ↦ ⟨t.column, t.point.map w.v, t.twist, w.v t.coefficient⟩, w.v r.value⟩ :
      Relation E)) = l'
  | [], [], _ => rfl
  | r :: _, ⟨terms', value'⟩ :: _, .cons ha hl => by
    rw [List.map_cons, rels_of_rel hl, terms_of_rel ha.1, ha.2.2]

/-- **The relations tagged at the valuation, read at values, are the verifier's.** -/
theorem projRels_of_rel {w : Val} {rels : List (Relation Nat)} {rels' : List (Relation E)}
    (h : List.Forall₂ (Rel.R w) rels rels') : projRels (tagRels w.v rels) = rels' := by
  rw [projRels_tagRels]
  exact rels_of_rel h

/-! ## The recorder's claims, related -/

theorem rel_self {r : Recorder} (hg : Good r) {a : Nat} (ha : a < r.nodes.size) :
    Rel.R (valOf env r) a (valE env r a) :=
  ⟨by rw [valOf_size hg]; exact ha, valOf_v hg a⟩

theorem rel_mapS {r : Recorder} (hg : Good r) {cb : Combined Nat} (h : CombinedBelow r.nodes.size cb) :
    Rel.R (valOf env r) cb (cb.mapS (valE env r)) := by
  refine ⟨?_, ?_, rel_self hg h.2.2, rfl⟩
  · show List.Forall₂ _ cb.points (cb.points.map _)
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun p hp ↦ ?_
    show List.Forall₂ _ p (p.map _)
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun a ha ↦ rel_self hg (h.1 p hp a ha)
  · show List.Forall₂ _ cb.terms (cb.terms.map _)
    rw [List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun x hx ↦ ⟨rfl, rfl, rfl, rel_self hg (h.2.1 x hx)⟩

theorem rel_mapAll {r : Recorder} (hg : Good r) {out : List (Commitment × Combined Nat)}
    (h : ∀ x ∈ out, CombinedBelow r.nodes.size x.2) :
    Rel.R (valOf env r) out (out.map fun x ↦ (x.1, x.2.mapS (valE env r))) := by
  show List.Forall₂ _ out (out.map _)
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun x hx ↦ ⟨rfl, rel_mapS hg (h x hx)⟩

/-! ## The ring switch's term -/

/-- What the batch needs of the recorder's claims (`Pi1.Graph.sim_batch`). -/
abbrev RingAll (layouts : List (Commitment × StackLayout)) (out : List (Commitment × Combined Nat)) : Prop :=
  ∀ cc ∈ out, ∀ t ∈ cc.2.terms, RingOk cc.2 (Sound.Code.layoutOf layouts cc.1) (batchVarsOf layouts) t

theorem length_getD_map {α β : Type} (f : α → β) (l : List (List α)) (i : Nat) :
    ((l.map (·.map f)).getD i []).length = (l.getD i []).length := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

theorem ringAll_of {shape : Shape} {out : RelsOut E} (hf : PrefixFacts shape out) {trels : List (Relation (ℕ × E))}
    (hrels : out.relations.toList = projRels trels) {v : Nat → E} {ρ : E}
    {cbs : List (Commitment × Combined Nat)}
    (hout : cbs.map (fun x ↦ (x.1, x.2.mapS v)) = combineAllT trels ρ) : RingAll out.layouts cbs := by
  intro cc hcc tm htm htw hslot
  have hmem : (cc.1, cc.2.mapS v) ∈ combineAllT trels ρ := by
    rw [← hout]
    exact List.mem_map_of_mem hcc
  unfold combineAllT at hmem
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hmem
  obtain ⟨cb, hT, hpair⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have hx : (tm.1, tm.2.1, tm.2.2.1, v tm.2.2.2) ∈ ((combineT trels cc.1 ρ).getD zeroClaim).terms := by
    rw [hT, Option.getD_some]
    exact List.mem_map_of_mem (f := fun x ↦ (x.1, x.2.1, x.2.2.1, v x.2.2.2)) htm
  have hlen := combineT_ring_length_out hf hrels cc.1 ρ _ hx hslot
  rw [hT, Option.getD_some] at hlen
  -- The term is on the claim's commitment.
  obtain ⟨rel, hrel, tm', htm', e1, -, -⟩ := combineT_terms trels cc.1 ρ hT _ (by
    rw [hT, Option.getD_some] at hx; exact hx)
  have hrelm := List.mem_filter.mp hrel
  have hsafe := hf.safe
  rw [hrels] at hsafe
  have hcm := (hsafe.2 (projRel rel) (List.mem_map_of_mem hrelm.1) (projTerm tm') (List.mem_map_of_mem htm')).1
  have hcom : tm.1.commitment = cc.1 := by
    have e2 : (projTerm tm').column = tm'.column := rfl
    rw [e2, projRel_commitment, beq_iff_eq.mp hrelm.2] at hcm
    dsimp only at e1
    rw [e1]
    exact hcm
  have hcv : lv (Sound.Code.layoutOf out.layouts cc.1) tm.1 = colVars out.layouts tm.1 := by
    rw [← hcom]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hcv]
    have := length_getD_map v cc.2.points tm.2.1
    unfold Combined.mapS at hlen
    dsimp only at hlen
    rw [this] at hlen
    exact hlen
  · rw [hcv]
    exact hf.colVars_le_batchVarsOf _

/-! ## The tail on the recorder -/

/-- **The tail on `E` with the recorder's merges**: the batch of the claims merged by tag, read at values. -/
def tailT (w : Val) (outN : RelsOut Nat) (outE : RelsOut E) : ChannelM Id (Reduced E) := do
  let combined ← pure (combineAllT (tagRels w.v outN.relations.toList) (w.v outN.rho))
  let openings ← batch combined outE.layouts outE.ringMap outE.lambda
  pure ⟨outE.roots, outE.oods, openings, outE.relations.size, outE.layouts.map fun (c, l) ↦ (c, l.vars)⟩

/-- **The recorder's merges**: its claims, read at values, are those merged by tag; the ring switch's term long
enough. -/
theorem sim_combineAll {w : Val} {shape : Shape} {outN : RelsOut Nat} {outE : RelsOut E}
    (hrel : Rel.R w outN outE) (hf : PrefixFacts shape outE) :
    SimG env w (combineAll (M := RecordM) outN.relations.toList outN.rho)
      (pure (combineAllT (tagRels w.v outN.relations.toList) (w.v outN.rho)))
      (· = ·) (fun _ out ↦ RingAll outE.layouts out) := by
  intro r hg hr
  obtain ⟨-, -, hrels, -, -, hrho, -, -, -⟩ := hrel
  have hbelow := nodesBelow_of_rel hrels
  have hsize : w.size ≤ r.nodes.size := by
    have := hr.1
    rwa [valOf_size hg] at this
  have hv : ∀ a < w.size, valE env r a = w.v a := fun a ha ↦ by
    rw [← valOf_v hg, ← (hr.2.1 a ha).1]
  have hnodes : NodesIn r outN.relations.toList := fun rel h ↦ by
    obtain ⟨h1, h2⟩ := hbelow rel h
    refine ⟨Nat.lt_of_lt_of_le h1 hsize, fun tm htm ↦ ?_⟩
    obtain ⟨h3, h4⟩ := h2 tm htm
    exact ⟨Nat.lt_of_lt_of_le h3 hsize, fun a ha ↦ Nat.lt_of_lt_of_le (h4 a ha) hsize⟩
  obtain ⟨out, r1, hrun, hg1, hle1, hfix1, hb1, hv1⟩ :=
    combineAll_record env hg hnodes (Nat.lt_of_lt_of_le hrho.1 hsize)
  have htag : tagRels (valE env r) outN.relations.toList = tagRels w.v outN.relations.toList :=
    tagRels_congr hv hbelow
  rw [htag, hv _ hrho.1] at hv1
  rw [hrun]
  dsimp only
  refine ⟨out, combineAllT (tagRels w.v outN.relations.toList) (w.v outN.rho), rfl, hg1, hle1, Nat.le_of_eq hfix1.cursor.symm, by simp [hfix1.roots], ?_,
    ringAll_of hf (projRels_of_rel hrels).symm hv1, Or.inr ?_⟩
  · rw [← hv1]
    exact rel_mapAll hg1 hb1
  · rw [runE_pure, chanOf_fixed hg hle1 hfix1]

/-- **The recorder's tail simulates `tailT`.** -/
theorem sim_tailT {w : Val} {shape : Shape} {outN : RelsOut Nat} {outE : RelsOut E} (hrel : Rel.R w outN outE)
    (hf : PrefixFacts shape outE) : SimAt env w (tailOf (M := RecordM) outN) (tailT w outN outE) := by
  have hrel' := hrel
  obtain ⟨hroots, hoods, hrels, hlay, hmap, -, hlam, -, -⟩ := hrel'
  unfold tailOf tailT
  rw [hlay]
  refine SimG.bindQ (sim_combineAll hrel hf) fun w1 out outT hw1 hout hring ↦ ?_
  refine SimAt.bind (sim_batch hout outE.layouts (Rel.mono hw1 hmap) (Rel.mono hw1 hlam) hring)
    fun w2 op op' hw2 hop ↦ ?_
  exact SimAt.pure ⟨Rel.mono (hw1.trans hw2) hroots, Rel.mono (hw1.trans hw2) hoods, hop, rel_arr_size hrels, rfl⟩

/-! ## Off `Z_bad`'s roots, the verifier's tail -/

theorem sameRead_combineAll {shape : Shape} {out : RelsOut E} (hf : PrefixFacts shape out)
    {trels : List (Relation (ℕ × E))} {v : Nat → E} (hrels : out.relations.toList = projRels trels)
    (hz : zbAt shape out ≠ 0) (htag : TagsDetermine v trels) (ρ : E) :
    List.Forall₂ (SameRead out.layouts 64) (combineAllT trels ρ) (combineAllE out.relations.toList ρ) := by
  unfold combineAllT combineAllE
  generalize commitments = cs
  induction cs with
  | nil => exact List.Forall₂.nil
  | cons c cs ih =>
    rw [List.filterMap_cons, List.filterMap_cons]
    have hsome := combineT_isSome trels c ρ
    have hval := combineT_value trels c ρ
    have hw := weightAtE_combineT_out hf hrels hz htag c ρ
    rw [← hrels] at hsome hval
    rcases hT : combineT trels c ρ with _ | cbT <;>
      rcases hE : combineE out.relations.toList c ρ with _ | cbE <;> rw [hT, hE] at hsome
    · simp only [Option.map_none]
      exact ih
    · simp at hsome
    · simp at hsome
    · simp only [Option.map_some]
      rw [hT, hE, Option.getD_some, Option.getD_some] at hval
      refine List.Forall₂.cons ⟨rfl, hval, fun r hr k rm ↦ ?_⟩ ih
      have := hw r k rm hr
      rw [hT, hE, Option.getD_some, Option.getD_some] at this
      exact this

/-- **Off `Z_bad`'s roots, `tailT` is the verifier's tail.** -/
theorem tailT_eq {w : Val} {shape : Shape} {outN : RelsOut Nat} {outE : RelsOut E} (hrel : Rel.R w outN outE)
    (hf : PrefixFacts shape outE) (hz : zbAt shape outE ≠ 0) :
    tailT w outN outE = tailOf (M := ChannelM Id) outE := by
  obtain ⟨-, -, hrels, -, -, hrho, -, -, -⟩ := hrel
  have hp : outE.relations.toList = projRels (tagRels w.v outN.relations.toList) := (projRels_of_rel hrels).symm
  have hL : batchVarsOf outE.layouts ≤ 64 := by
    rw [hf.layouts]
    exact hf.batch
  unfold tailT tailOf
  rw [combineAll_eq, pure_bind, pure_bind, ← hrho.2,
    batch_congr hL (sameRead_combineAll hf hp hz (tagsDetermine_tagRels _ _) _)]

end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.sim_tailT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.sim_tailT

/-- info: 'Pi1.Hazard.tailT_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.tailT_eq
