-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.CombineT
public import Pi1.Hazard.Split
public import Pi1.Graph.Node

/-!
# The recorder's merges are `combineT`

`Spec.Pi1.combine` on the recorder (`RecordM`, scalars node indices) compares points by node. Run on a well-formed
recorder holding every node of the relations and `ρ` (`NodesIn`), it succeeds, only adds nodes, and its claim read at
the new recorder's values is `combineT` of the relations tagged with their values (**`combine_record`**); the same for
`Pi1.Hazard.combineAll`, one claim a commitment (**`combineAll_record`**, `combineAllT`).

The proof restates `combine` on the recorder by its steps (`combineR`, `outerR`, `innerR`, `finishR`; `combine_eq_R`
by `rfl`) and runs each against `combineT`'s (`outerStepT`, `innerStepT`, `finalizeT`): a recorder's terms read at its
values are the pure ones (`mergeTerm_spec`), its points tagged at the first recorder's values are the pure ones
(`samePoint` by node is `samePointT` by tag: `findT_tagP`, `longestN_eq`).
-/

@[expose] public section

namespace Pi1.Hazard

open LeanVM.Parameters Spec Spec.Pi1 Pi1.Sound.Code Pi1.Ids Pi1.Graph

/-! ## `combine` on the recorder, by its steps -/

/-- A recorder term: column, point index, twist, coefficient's node. -/
abbrev NTerm : Type := Column × ℕ × ℕ × ℕ

/-- The recorder's fold: the points, the terms, the value's node, the power of `ρ`'s node. -/
abbrev NAcc : Type := Array (List ℕ) × Array NTerm × ℕ × ℕ

/-- A point's index among the recorder's points by node, the point pushed if new. -/
def findN (points : Array (List ℕ)) (q : List ℕ) : Array (List ℕ) × ℕ :=
  match points.findIdx? (samePoint (M := RecordM) · q) with
  | some p => (points, p)
  | none => (points.push q, points.size)

/-- `combine`'s step on a term, on the recorder. -/
def innerR (scale : ℕ) (pt : Array (List ℕ) × Array NTerm) (t : Term ℕ) :
    RecordM (Array (List ℕ) × Array NTerm) := do
  let pp := findN pt.1 t.point
  let coefficient ← Channel.mul (M := RecordM) scale t.coefficient
  pure (pp.1, ← mergeTerm pt.2 t.column pp.2 t.twist coefficient)

/-- `combine`'s step on a relation, on the recorder. -/
def outerR (rho : ℕ) (acc : NAcc) (relation : Relation ℕ) : RecordM NAcc := do
  let value ← Channel.add (M := RecordM) acc.2.2.1 (← Channel.mul (M := RecordM) acc.2.2.2 relation.value)
  let pt ← relation.terms.foldlM (innerR acc.2.2.2) (acc.1, acc.2.1)
  pure (pt.1, pt.2, value, ← Channel.mul (M := RecordM) acc.2.2.2 rho)

/-- `combine`'s prefix test on the recorder's points. -/
def isPrefixN (points : Array (List ℕ)) (q p : ℕ) : Bool :=
  let (pq, pp) := (points[q]!, points[p]!)
  pq.length ≥ pp.length && samePoint (M := RecordM) (pq.take pp.length) pp

/-- `combine`'s longest points, on the recorder. -/
def longestN (points : Array (List ℕ)) : Array ℕ := (Array.range points.size).map fun p ↦
  let candidates := (List.range points.size).filter fun q ↦ isPrefixN points q p
  let top := candidates.foldl (fun m q ↦ max m points[q]!.length) 0
  (candidates.find? fun q ↦ points[q]!.length == top).getD p

/-- `combine`'s kept points, on the recorder. -/
def keptN (points : Array (List ℕ)) : List ℕ := (List.range points.size).filter fun p ↦ (longestN points)[p]! == p

/-- `combine`'s last merge and its claim, on the recorder. -/
def finishR (points : Array (List ℕ)) (terms : Array NTerm) (value len : ℕ) : RecordM (Option (Combined ℕ)) := do
  let merged ← terms.foldlM (fun merged x ↦
    mergeTerm (M := RecordM) merged x.1 ((keptN points).idxOf (longestN points)[x.2.1]!) x.2.2.1 x.2.2.2) #[]
  pure (some ⟨(keptN points).map (points[·]!), merged.toList, value, len⟩)

/-- `combine` on the recorder, by its steps. -/
def combineR (relations : List (Relation ℕ)) (commitment : Commitment) (rho : ℕ) : RecordM (Option (Combined ℕ)) :=
  if (relations.filter (·.commitment == commitment)).isEmpty then pure none
  else do
    let value ← zero (S := ℕ) (M := RecordM)
    let scale ← one (S := ℕ) (M := RecordM)
    let acc ← (relations.filter (·.commitment == commitment)).foldlM (outerR rho) (#[], #[], value, scale)
    finishR acc.1 acc.2.1 acc.2.2.1 (relations.filter (·.commitment == commitment)).length

theorem combine_eq_R (relations : List (Relation ℕ)) (commitment : Commitment) (rho : ℕ) :
    combine (M := RecordM) relations commitment rho = combineR relations commitment rho := rfl

/-! ## Terms -/

/-- A recorder term read at values. -/
def mt (f : ℕ → E) (x : NTerm) : TermT := (x.1, x.2.1, x.2.2.1, f x.2.2.2)

/-- A term's key is `(column, p, twist)`. -/
def keyP {α : Type} (col : Column) (p tw : ℕ) (x : Column × ℕ × ℕ × α) : Bool :=
  x.1 == col && x.2.1 == p && x.2.2.1 == tw

theorem mergeTermE_eq (arr : Array TermT) (col : Column) (p tw : ℕ) (c : E) :
    mergeTermE arr col p tw c = match arr.findIdx? (keyP col p tw) with
      | some i => arr.set! i (arr[i]!.1, arr[i]!.2.1, arr[i]!.2.2.1, arr[i]!.2.2.2 + c)
      | none => arr.push (col, p, tw, c) := rfl

theorem mergeTermR_eq (terms : Array NTerm) (col : Column) (p tw c : ℕ) :
    mergeTerm (M := RecordM) terms col p tw c = match terms.findIdx? (keyP col p tw) with
      | some i => Record.add terms[i]!.2.2.2 c >>= fun x ↦
          pure (terms.set! i (terms[i]!.1, terms[i]!.2.1, terms[i]!.2.2.1, x))
      | none => pure (terms.push (col, p, tw, c)) := rfl

variable {env : Env}

theorem size_le {r r' : Recorder} (h : Le r r') : r.nodes.size ≤ r'.nodes.size := by
  simpa using h.nodes.length_le

/-- **Terms read at a recorder's values keep them in an extension.** -/
theorem mapMt_of_le {rc rc' : Recorder} (hg : Good rc) (hle : Le rc rc') {terms : Array NTerm}
    (h : ∀ y ∈ terms.toList, y.2.2.2 < rc.nodes.size) :
    terms.map (mt (valE env rc')) = terms.map (mt (valE env rc)) := by
  rw [← Array.toList_inj, Array.toList_map, Array.toList_map]
  exact List.map_congr_left fun y hy ↦ by simp only [mt, valE_of_le hg hle (h y hy)]

/-- **`mergeTerm` on the recorder is `mergeTermE` at its values.** -/
theorem mergeTerm_spec {rc : Recorder} (hg : Good rc) {terms : Array NTerm}
    (hT : ∀ y ∈ terms.toList, y.2.2.2 < rc.nodes.size) (col : Column) (p tw : ℕ) {c : ℕ}
    (hc : c < rc.nodes.size) :
    ∃ terms' rc', runR (mergeTerm (M := RecordM) terms col p tw c) rc = (.ok terms', rc') ∧ Good rc' ∧
      Le rc rc' ∧ Fixed rc rc' ∧ (∀ y ∈ terms'.toList, y.2.2.2 < rc'.nodes.size) ∧
      terms'.map (mt (valE env rc')) = mergeTermE (terms.map (mt (valE env rc))) col p tw (valE env rc c) := by
  have hfi : (terms.map (mt (valE env rc))).findIdx? (keyP col p tw) = terms.findIdx? (keyP col p tw) := by
    rw [Array.findIdx?_map]; rfl
  rw [mergeTermR_eq, mergeTermE_eq, hfi]
  rcases hf : terms.findIdx? (keyP col p tw) with _ | i
  · refine ⟨terms.push (col, p, tw, c), rc, rfl, hg, Le.refl rc, Fixed.refl rc, fun y hy ↦ ?_, ?_⟩
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hT y hy
      · exact hc
    · rw [Array.map_push]; rfl
  · obtain ⟨hlt, -, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    have he : terms[i]!.2.2.2 < rc.nodes.size := by
      rw [getElem!_pos terms i hlt]; exact hT _ (Array.getElem_mem_toList _)
    obtain ⟨a, rc', hadd, hg', hle, hfix, ha, hva⟩ := add_spec (env := env) hg he hc
    refine ⟨terms.set! i (terms[i]!.1, terms[i]!.2.1, terms[i]!.2.2.1, a), rc', ?_, hg', hle, hfix,
      fun y hy ↦ ?_, ?_⟩
    · show runR (Record.add terms[i]!.2.2.2 c >>= fun x ↦
        pure (terms.set! i (terms[i]!.1, terms[i]!.2.1, terms[i]!.2.2.1, x))) rc = _
      rw [runR_bind, hadd]; rfl
    · simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · exact lt_of_lt_of_le (hT y hy) (size_le hle)
      · exact ha
    · have hgi : (terms.map (mt (valE env rc)))[i]! = mt (valE env rc) terms[i]! := by
        rw [getElem!_pos _ i (by simpa using hlt), getElem!_pos terms i hlt, Array.getElem_map]
      simp only [Array.set!_eq_setIfInBounds, Array.map_setIfInBounds, hgi, mapMt_of_le hg hle hT, mt, hva]

/-! ## Points -/

/-- A recorder point tagged with values. -/
def tagP (v : ℕ → E) (p : List ℕ) : TPoint := p.map (tagS v)

theorem same_rec (a b : ℕ) : Channel.same (S := ℕ) (M := RecordM) a b = (a == b) := rfl

theorem samePointN_iff (a b : List ℕ) : samePoint (S := ℕ) (M := RecordM) a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [samePoint]
  | cons x a ih =>
    cases b with
    | nil => simp [samePoint]
    | cons y b =>
      have h := ih b
      simp only [samePoint, same_rec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      simp only [samePoint, same_rec, List.length_cons, List.zip_cons_cons, List.all_cons, List.cons.injEq,
        Bool.and_eq_true, beq_iff_eq, Nat.add_right_cancel_iff, List.all_eq_true] at h ⊢
      rw [← h]
      tauto

theorem keyOf_tagP (v : ℕ → E) (a : List ℕ) : keyOf (tagP v a) = a := by
  unfold keyOf tagP
  rw [List.map_map]
  exact List.map_id a

/-- **`samePoint` by node is `samePointT` by tag.** -/
theorem samePointT_tagP (v : ℕ → E) (a b : List ℕ) :
    samePointT (tagP v a) (tagP v b) = samePoint (S := ℕ) (M := RecordM) a b :=
  Bool.eq_iff_iff.mpr (by rw [samePointT_iff, samePointN_iff, keyOf_tagP, keyOf_tagP])

theorem findT_tagP (v : ℕ → E) (P : Array (List ℕ)) (q : List ℕ) :
    findT (P.map (tagP v)) (tagP v q) = ((findN P q).1.map (tagP v), (findN P q).2) := by
  unfold findT findN
  rw [Array.findIdx?_map]
  have : ((fun x ↦ samePointT x (tagP v q)) ∘ tagP v) = fun x ↦ samePoint (M := RecordM) x q :=
    funext fun x ↦ samePointT_tagP v x q
  rw [this]
  rcases P.findIdx? (fun x ↦ samePoint (M := RecordM) x q) with _ | p
  · simp [Array.map_push]
  · rfl

theorem getElem!_tagP (v : ℕ → E) (points : Array (List ℕ)) (q : ℕ) :
    (points.map (tagP v))[q]! = tagP v points[q]! := by
  by_cases hq : q < points.size
  · rw [getElem!_pos _ q (by simpa using hq), getElem!_pos _ q hq, Array.getElem_map]
  · rw [getElem!_neg _ q (by simpa using hq), getElem!_neg _ q hq]
    rfl

theorem take_tagP (v : ℕ → E) (a : List ℕ) (n : ℕ) : (tagP v a).take n = tagP v (a.take n) := by
  simp [tagP, List.map_take]

theorem length_tagP (v : ℕ → E) (a : List ℕ) : (tagP v a).length = a.length := by simp [tagP]

/-- **The longest points by node are those by tag.** -/
theorem longestN_eq (v : ℕ → E) (points : Array (List ℕ)) :
    longestN points = longestArrT (points.map (tagP v)) := by
  unfold longestN longestArrT
  simp only [Array.size_map]
  congr 1
  funext p
  simp only [longestIdxT, isPrefixN, getElem!_tagP, length_tagP, take_tagP, samePointT_tagP, Array.size_map]

theorem keptN_eq (v : ℕ → E) (points : Array (List ℕ)) : keptN points = keptOfT (points.map (tagP v)) := by
  unfold keptN keptOfT
  rw [longestN_eq v, Array.size_map]

theorem renum_eq (v : ℕ → E) (points : Array (List ℕ)) (p : ℕ) :
    (keptN points).idxOf (longestN points)[p]! = renumT (points.map (tagP v)) p := by
  rw [keptN_eq v, longestN_eq v]; rfl

/-! ## Folds on the recorder -/

/-- **A fold on the recorder that follows a pure fold** at every step follows it to the end. -/
theorem runR_foldlM {α β γ : Type} (f : β → α → RecordM β) (g : γ → α → γ) (R : γ → β → Recorder → Prop) :
    ∀ (l : List α) (c : γ) (b : β) (rc : Recorder), R c b rc →
      (∀ a ∈ l, ∀ c b rc, R c b rc → ∃ b' rc', runR (f b a) rc = (.ok b', rc') ∧ R (g c a) b' rc') →
      ∃ b' rc', runR (l.foldlM f b) rc = (.ok b', rc') ∧ R (l.foldl g c) b' rc'
  | [], c, b, rc, h, _ => ⟨b, rc, rfl, h⟩
  | a :: l, c, b, rc, h, hs => by
    obtain ⟨b1, rc1, h1, hR1⟩ := hs a List.mem_cons_self c b rc h
    rw [List.foldlM_cons, runR_bind, h1]
    exact runR_foldlM f g R l (g c a) b1 rc1 hR1 fun a' ha' ↦ hs a' (List.mem_cons_of_mem _ ha')

/-- **Every node of the relations is a node of `r`.** -/
def NodesIn (r : Recorder) (rels : List (Relation ℕ)) : Prop :=
  ∀ rel ∈ rels, rel.value < r.nodes.size ∧
    ∀ tm ∈ rel.terms, tm.coefficient < r.nodes.size ∧ ∀ a ∈ tm.point, a < r.nodes.size

/-- **The inner fold's states, related**: a recorder extending `r`, the points tagged at `r`'s values, the terms read
at the recorder's values, the power of `ρ`'s node and value. -/
structure InRel (env : Env) (r : Recorder) (s : ℕ) (S : E) (ptT : Array TPoint × Array TermT)
    (pt : Array (List ℕ) × Array NTerm) (rc : Recorder) : Prop where
  good : Good rc
  le : Le r rc
  fixed : Fixed r rc
  pts : ∀ p ∈ pt.1.toList, ∀ a ∈ p, a < r.nodes.size
  ptsT : ptT.1 = pt.1.map (tagP (valE env r))
  terms : ∀ y ∈ pt.2.toList, y.2.2.2 < rc.nodes.size
  termsT : ptT.2 = pt.2.map (mt (valE env rc))
  scale : s < rc.nodes.size
  scaleT : valE env rc s = S

/-- **The outer fold's states, related.** -/
structure OutRel (env : Env) (r : Recorder) (accT : TAcc) (acc : NAcc) (rc : Recorder) : Prop where
  good : Good rc
  le : Le r rc
  fixed : Fixed r rc
  pts : ∀ p ∈ acc.1.toList, ∀ a ∈ p, a < r.nodes.size
  ptsT : accT.1 = acc.1.map (tagP (valE env r))
  terms : ∀ y ∈ acc.2.1.toList, y.2.2.2 < rc.nodes.size
  termsT : accT.2.1 = acc.2.1.map (mt (valE env rc))
  value : acc.2.2.1 < rc.nodes.size
  valueT : accT.2.2.1 = valE env rc acc.2.2.1
  scale : acc.2.2.2 < rc.nodes.size
  scaleT : accT.2.2.2 = valE env rc acc.2.2.2

theorem innerR_spec {r : Recorder} (hg : Good r) {s : ℕ} {S : E} {t : Term ℕ}
    (ht : t.coefficient < r.nodes.size ∧ ∀ a ∈ t.point, a < r.nodes.size)
    {ptT : Array TPoint × Array TermT} {pt : Array (List ℕ) × Array NTerm} {rc : Recorder}
    (h : InRel env r s S ptT pt rc) :
    ∃ pt' rc', runR (innerR s pt t) rc = (.ok pt', rc') ∧ Le rc rc' ∧
      InRel env r s S (innerStepT S ptT (tagTerm (valE env r) t)) pt' rc' := by
  obtain ⟨m, rc1, hm, hg1, hle1, hfix1, hmlt, hmv⟩ :=
    mul_spec (env := env) h.good h.scale (lt_of_lt_of_le ht.1 (size_le h.le))
  have hm' : runR (Channel.mul (S := ℕ) (M := RecordM) s t.coefficient) rc = (.ok m, rc1) := hm
  have hcoef : valE env rc t.coefficient = valE env r t.coefficient := valE_of_le hg h.le ht.1
  have hfT : findT ptT.1 (tagTerm (valE env r) t).point =
      ((findN pt.1 t.point).1.map (tagP (valE env r)), (findN pt.1 t.point).2) := by
    rw [h.ptsT]; exact findT_tagP _ _ _
  have hP' : ∀ q ∈ (findN pt.1 t.point).1.toList, ∀ a ∈ q, a < r.nodes.size := by
    unfold findN
    split
    · exact h.pts
    · intro q hq
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact h.pts q hq
      · exact ht.2
  obtain ⟨T', rc2, hmt, hg2, hle2, hfix2, hT2, hTv⟩ := mergeTerm_spec (env := env) hg1
    (fun y hy ↦ lt_of_lt_of_le (h.terms y hy) (size_le hle1)) t.column (findN pt.1 t.point).2 t.twist hmlt
  refine ⟨((findN pt.1 t.point).1, T'), rc2, ?_, hle1.trans hle2, ?_⟩
  · simp only [innerR]
    rw [runR_bind, hm']
    dsimp only
    rw [runR_bind, hmt]
    rfl
  · have hpure : innerStepT S ptT (tagTerm (valE env r) t) =
        ((findN pt.1 t.point).1.map (tagP (valE env r)), mergeTermE ptT.2 t.column (findN pt.1 t.point).2 t.twist
          (S * (tagTerm (valE env r) t).coefficient.2)) := by
      rw [innerStepT_def, hfT]
      rfl
    rw [hpure]
    refine ⟨hg2, h.le.trans (hle1.trans hle2), h.fixed.trans (hfix1.trans hfix2), hP', rfl, hT2, ?_, ?_, ?_⟩
    · rw [hTv, mapMt_of_le h.good hle1 h.terms, ← h.termsT, hmv, h.scaleT, hcoef]
      rfl
    · exact lt_of_lt_of_le h.scale (size_le (hle1.trans hle2))
    · rw [valE_of_le hg1 hle2 (lt_of_lt_of_le h.scale (size_le hle1)), valE_of_le h.good hle1 h.scale, h.scaleT]

theorem outerR_spec {r : Recorder} (hg : Good r) {rho : ℕ} (hrho : rho < r.nodes.size) {rel : Relation ℕ}
    (hrel : rel.value < r.nodes.size ∧
      ∀ tm ∈ rel.terms, tm.coefficient < r.nodes.size ∧ ∀ a ∈ tm.point, a < r.nodes.size)
    {accT : TAcc} {acc : NAcc} {rc : Recorder} (h : OutRel env r accT acc rc) :
    ∃ acc' rc', runR (outerR rho acc rel) rc = (.ok acc', rc') ∧
      OutRel env r (outerStepT (valE env r rho) accT (tagRel (valE env r) rel)) acc' rc' := by
  have hsz := size_le h.le
  obtain ⟨m1, rc1, h1, hg1, hle1, hfix1, hm1, hv1⟩ :=
    mul_spec (env := env) h.good h.scale (lt_of_lt_of_le hrel.1 hsz)
  have h1' : runR (Channel.mul (S := ℕ) (M := RecordM) acc.2.2.2 rel.value) rc = (.ok m1, rc1) := h1
  obtain ⟨m2, rc2, h2, hg2, hle2, hfix2, hm2, hv2⟩ :=
    add_spec (env := env) hg1 (lt_of_lt_of_le h.value (size_le hle1)) hm1
  have h2' : runR (Channel.add (S := ℕ) (M := RecordM) acc.2.2.1 m1) rc1 = (.ok m2, rc2) := h2
  have hsc2 : acc.2.2.2 < rc2.nodes.size := lt_of_lt_of_le h.scale (size_le (hle1.trans hle2))
  have hscv2 : valE env rc2 acc.2.2.2 = accT.2.2.2 := by
    rw [valE_of_le hg1 hle2 (lt_of_lt_of_le h.scale (size_le hle1)), valE_of_le h.good hle1 h.scale, h.scaleT]
  have hin0 : InRel env r acc.2.2.2 accT.2.2.2 (accT.1, accT.2.1) (acc.1, acc.2.1) rc2 :=
    ⟨hg2, h.le.trans (hle1.trans hle2), h.fixed.trans (hfix1.trans hfix2), h.pts, h.ptsT,
      fun y hy ↦ lt_of_lt_of_le (h.terms y hy) (size_le (hle1.trans hle2)),
      by rw [h.termsT, mapMt_of_le hg1 hle2 (fun y hy ↦ lt_of_lt_of_le (h.terms y hy) (size_le hle1)),
        mapMt_of_le h.good hle1 h.terms], hsc2, hscv2⟩
  obtain ⟨pt, rc3, h3, hin, hle23⟩ := runR_foldlM (innerR acc.2.2.2)
    (fun ptT t ↦ innerStepT accT.2.2.2 ptT (tagTerm (valE env r) t))
    (fun ptT pt rc ↦ InRel env r acc.2.2.2 accT.2.2.2 ptT pt rc ∧ Le rc2 rc)
    rel.terms _ _ rc2 ⟨hin0, Le.refl _⟩ fun t ht _ _ _ hR ↦ by
      obtain ⟨pt', rc', hrun, hle', hR'⟩ := innerR_spec hg (hrel.2 t ht) hR.1
      exact ⟨pt', rc', hrun, hR', hR.2.trans hle'⟩
  obtain ⟨m3, rc4, h4, hg4, hle4, hfix4, hm4, hv4⟩ :=
    mul_spec (env := env) hin.good hin.scale (lt_of_lt_of_le hrho (size_le hin.le))
  have h4' : runR (Channel.mul (S := ℕ) (M := RecordM) acc.2.2.2 rho) rc3 = (.ok m3, rc4) := h4
  refine ⟨(pt.1, pt.2, m2, m3), rc4, ?_, ?_⟩
  · simp only [outerR]
    rw [runR_bind, h1']
    dsimp only
    rw [runR_bind, h2']
    dsimp only
    rw [runR_bind, h3]
    dsimp only
    rw [runR_bind, h4']
    rfl
  · rw [outerStepT_eq, show (tagRel (valE env r) rel).terms = rel.terms.map (tagTerm (valE env r)) from rfl,
      List.foldl_map]
    refine ⟨hg4, hin.le.trans hle4, hin.fixed.trans hfix4, hin.pts, hin.ptsT,
      fun y hy ↦ lt_of_lt_of_le (hin.terms y hy) (size_le hle4),
      hin.termsT.trans (mapMt_of_le hin.good hle4 hin.terms).symm,
      lt_of_lt_of_le hm2 (size_le (hle23.trans hle4)), ?_, hm4, ?_⟩
    · show accT.2.2.1 + accT.2.2.2 * valE env r rel.value = valE env rc4 m2
      rw [valE_of_le hg2 (hle23.trans hle4) hm2, hv2, valE_of_le h.good hle1 h.value, hv1, ← h.valueT,
        ← h.scaleT, valE_of_le hg h.le hrel.1]
    · show accT.2.2.2 * valE env r rho = valE env rc4 m3
      rw [hv4, hin.scaleT, valE_of_le hg hin.le hrho]

/-! ## The claim -/

/-- **A recorder claim's nodes are below `n`.** -/
def CombinedBelow (n : ℕ) (cb : Combined ℕ) : Prop :=
  (∀ p ∈ cb.points, ∀ a ∈ p, a < n) ∧ (∀ x ∈ cb.terms, x.2.2.2 < n) ∧ cb.value < n

theorem combinedBelow_mono {n m : ℕ} {cb : Combined ℕ} (h : CombinedBelow n cb) (hnm : n ≤ m) :
    CombinedBelow m cb :=
  ⟨fun p hp a ha ↦ lt_of_lt_of_le (h.1 p hp a ha) hnm, fun x hx ↦ lt_of_lt_of_le (h.2.1 x hx) hnm,
    lt_of_lt_of_le h.2.2 hnm⟩

/-- **A claim read at a recorder's values keeps them in an extension.** -/
theorem mapS_of_le {r r' : Recorder} (hg : Good r) (hle : Le r r') {cb : Combined ℕ}
    (h : CombinedBelow r.nodes.size cb) : cb.mapS (valE env r') = cb.mapS (valE env r) := by
  have h1 : cb.points.map (·.map (valE env r')) = cb.points.map (·.map (valE env r)) :=
    List.map_congr_left fun p hp ↦ List.map_congr_left fun a ha ↦ valE_of_le hg hle (h.1 p hp a ha)
  have h2 : (cb.terms.map fun x ↦ (x.1, x.2.1, x.2.2.1, valE env r' x.2.2.2)) =
      cb.terms.map fun x ↦ (x.1, x.2.1, x.2.2.1, valE env r x.2.2.2) :=
    List.map_congr_left fun x hx ↦ by rw [valE_of_le hg hle (h.2.1 x hx)]
  unfold Combined.mapS
  rw [h1, h2, valE_of_le hg hle h.2.2]

theorem finishR_spec {r : Recorder} (hg : Good r) {accT : TAcc} {acc : NAcc} {rc : Recorder}
    (h : OutRel env r accT acc rc) (len : ℕ) :
    ∃ cb r', runR (finishR acc.1 acc.2.1 acc.2.2.1 len) rc = (.ok (some cb), r') ∧ Good r' ∧ Le rc r' ∧
      Fixed rc r' ∧ CombinedBelow r'.nodes.size cb ∧ cb.mapS (valE env r') = finalizeT len accT := by
  have hren := renum_eq (valE env r) acc.1
  obtain ⟨merged, r', hrun, hg', hle', hfix', hb, hmT⟩ := runR_foldlM
    (fun merged x ↦
      mergeTerm (M := RecordM) merged x.1 ((keptN acc.1).idxOf (longestN acc.1)[x.2.1]!) x.2.2.1 x.2.2.2)
    (fun mT y ↦ mstep (renumT (acc.1.map (tagP (valE env r)))) mT (mt (valE env rc) y))
    (fun mT m rc' ↦ Good rc' ∧ Le rc rc' ∧ Fixed rc rc' ∧ (∀ y ∈ m.toList, y.2.2.2 < rc'.nodes.size) ∧
      mT = m.map (mt (valE env rc')))
    acc.2.1.toList #[] #[] rc ⟨h.good, Le.refl _, Fixed.refl _, by simp, by simp⟩
    fun y hy mT m rc' ⟨hg1, hle1, hfix1, hb1, hm1⟩ ↦ by
      obtain ⟨m'', rc'', hmt, hg2, hle2, hfix2, hb2, hv2⟩ := mergeTerm_spec (env := env) hg1 hb1 y.1
        ((keptN acc.1).idxOf (longestN acc.1)[y.2.1]!) y.2.2.1 (lt_of_lt_of_le (h.terms y hy) (size_le hle1))
      refine ⟨m'', rc'', hmt, hg2, hle1.trans hle2, hfix1.trans hfix2, hb2, ?_⟩
      show mergeTermE mT y.1 (renumT (acc.1.map (tagP (valE env r))) y.2.1) y.2.2.1 (valE env rc y.2.2.2) = _
      rw [hv2, ← hm1, hren, valE_of_le h.good hle1 (h.terms y hy)]
  have hidx : ∀ i : ℕ, ∀ a ∈ acc.1[i]!, a < r.nodes.size := by
    intro i a ha
    by_cases hi : i < acc.1.size
    · rw [getElem!_pos _ i hi] at ha; exact h.pts _ (Array.getElem_mem_toList _) a ha
    · rw [getElem!_neg _ i hi] at ha; exact absurd ha List.not_mem_nil
  have hler := h.le.trans hle'
  refine ⟨⟨(keptN acc.1).map (acc.1[·]!), merged.toList, acc.2.2.1, len⟩, r', ?_, hg', hle', hfix', ⟨?_, hb, ?_⟩, ?_⟩
  · unfold finishR
    rw [runR_bind, ← Array.foldlM_toList, hrun]
    rfl
  · intro p hp a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    exact lt_of_lt_of_le (hidx i a ha) (size_le hler)
  · exact lt_of_lt_of_le h.value (size_le hle')
  · have hfold : accT.2.1.foldl (mstep (renumT accT.1)) #[] = merged.map (mt (valE env r')) := by
      rw [h.termsT, h.ptsT, Array.foldl_map, ← Array.foldl_toList]; exact hmT
    have hpts : ((keptN acc.1).map (acc.1[·]!)).map (·.map (valE env r')) =
        (keptOfT accT.1).map fun i ↦ valsOf accT.1[i]! := by
      rw [h.ptsT, ← keptN_eq, List.map_map]
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp_apply, getElem!_tagP, valsOf, tagP, List.map_map]
      exact List.map_congr_left fun a ha ↦ valE_of_le hg hler (hidx i a ha)
    have hterms : merged.toList.map (fun x ↦ (x.1, x.2.1, x.2.2.1, valE env r' x.2.2.2)) =
        (accT.2.1.foldl (mstep (renumT accT.1)) #[]).toList := by
      rw [hfold, Array.toList_map]; rfl
    have hval : valE env r' acc.2.2.1 = accT.2.2.1 := by rw [valE_of_le h.good hle' h.value, h.valueT]
    simp only [Combined.mapS, finalizeT, hpts, hterms, hval]

theorem tagRel_commitment (v : ℕ → E) (r : Relation ℕ) : (tagRel v r).commitment = r.commitment := by
  rcases r with ⟨_ | ⟨t, ts⟩, x⟩ <;> rfl

/-- **`combine` on the recorder is `combineT`**: on a well-formed recorder holding every node of the relations and
`ρ`, it succeeds, only adds nodes (its checks, state and stream untouched), its claim's nodes are nodes, and its claim
read at the new recorder's values is `combineT` of the relations tagged with the recorder's values. -/
theorem combine_record (env : Env) {r : Recorder} (hg : Good r) {rels : List (Relation ℕ)}
    (hrels : NodesIn r rels) (c : Commitment) {rho : ℕ} (hrho : rho < r.nodes.size) :
    ∃ cb r', runR (combine (M := RecordM) rels c rho) r = (.ok cb, r') ∧ Good r' ∧ Le r r' ∧ Fixed r r' ∧
      (∀ x ∈ cb, CombinedBelow r'.nodes.size x) ∧
      cb.map (Combined.mapS (valE env r')) = combineT (tagRels (valE env r) rels) c (valE env r rho) := by
  have hmine : mineT (tagRels (valE env r) rels) c =
      (rels.filter (·.commitment == c)).map (tagRel (valE env r)) := by
    unfold mineT tagRels
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp only [Function.comp_apply, tagRel_commitment]
  rw [combine_eq_R, combineT_eq, hmine]
  unfold combineR
  by_cases hm : (rels.filter (·.commitment == c)).isEmpty
  · simp only [List.isEmpty_map, hm]
    exact ⟨none, r, rfl, hg, Le.refl r, Fixed.refl r, by simp, rfl⟩
  · simp only [List.isEmpty_map, hm, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨z, r1, hz, hg1, hle1, hfix1, hzlt, hzv⟩ := const_spec (env := env) hg 0
    obtain ⟨o, r2, ho, hg2, hle2, hfix2, holt, hov⟩ := const_spec (env := env) hg1 1
    have hz' : runR (zero (S := ℕ) (M := RecordM)) r = (.ok z, r1) := hz
    have ho' : runR (one (S := ℕ) (M := RecordM)) r1 = (.ok o, r2) := ho
    have hout0 : OutRel env r (#[], #[], 0, 1) (#[], #[], z, o) r2 :=
      ⟨hg2, hle1.trans hle2, hfix1.trans hfix2, by simp, by simp, by simp, by simp, lt_of_lt_of_le hzlt (size_le hle2),
        by show (0 : E) = valE env r2 z; rw [valE_of_le hg1 hle2 hzlt, hzv], holt, hov.symm⟩
    obtain ⟨acc, r3, h3, hR⟩ := runR_foldlM (outerR rho)
      (fun accT rel ↦ outerStepT (valE env r rho) accT (tagRel (valE env r) rel)) (OutRel env r)
      (rels.filter (·.commitment == c)) _ _ r2 hout0 fun rel hrel _ _ _ hR ↦
        outerR_spec hg hrho (hrels rel (List.mem_filter.mp hrel).1) hR
    obtain ⟨cb, r4, h4, hg4, hle4, hfix4, hcb, hcbv⟩ := finishR_spec hg hR (rels.filter (·.commitment == c)).length
    refine ⟨some cb, r4, ?_, hg4, hR.le.trans hle4, hR.fixed.trans hfix4, fun x hx ↦ ?_, ?_⟩
    · rw [runR_bind, hz']
      dsimp only
      rw [runR_bind, ho']
      dsimp only
      rw [runR_bind, h3]
      exact h4
    · rw [Option.mem_def, Option.some.injEq] at hx
      exact hx ▸ hcb
    · rw [Option.map_some, hcbv, List.length_map, List.foldl_map]

/-- `combineAll` read at values, by tag. -/
def combineAllT (trels : List (Relation (ℕ × E))) (ρ : E) : List (Commitment × Combined E) :=
  commitments.filterMap fun c ↦ (combineT trels c ρ).map (c, ·)

theorem nodesIn_of_le {r r' : Recorder} (hle : Le r r') {rels : List (Relation ℕ)} (h : NodesIn r rels) :
    NodesIn r' rels := by
  have hs := size_le hle
  intro rel hrel
  obtain ⟨h1, h2⟩ := h rel hrel
  exact ⟨lt_of_lt_of_le h1 hs, fun tm htm ↦
    ⟨lt_of_lt_of_le (h2 tm htm).1 hs, fun a ha ↦ lt_of_lt_of_le ((h2 tm htm).2 a ha) hs⟩⟩

theorem tagRels_of_le {r r' : Recorder} (hg : Good r) (hle : Le r r') {rels : List (Relation ℕ)}
    (h : NodesIn r rels) : tagRels (valE env r') rels = tagRels (valE env r) rels := by
  unfold tagRels
  refine List.map_congr_left fun rel hrel ↦ ?_
  obtain ⟨h1, h2⟩ := h rel hrel
  have hterms : rel.terms.map (tagTerm (valE env r')) = rel.terms.map (tagTerm (valE env r)) :=
    List.map_congr_left fun tm htm ↦ by
      have hp : tm.point.map (tagS (valE env r')) = tm.point.map (tagS (valE env r)) :=
        List.map_congr_left fun a ha ↦ by unfold tagS; rw [valE_of_le hg hle ((h2 tm htm).2 a ha)]
      unfold tagTerm
      rw [hp]
      unfold tagS
      rw [valE_of_le hg hle (h2 tm htm).1]
  unfold tagRel
  rw [hterms]
  unfold tagS
  rw [valE_of_le hg hle h1]

theorem filterMapM_record (env : Env) (rels : List (Relation ℕ)) (rho : ℕ)
    (f : Commitment → RecordM (Option (Commitment × Combined ℕ)))
    (hf : ∀ c (r : Recorder), Good r → NodesIn r rels → rho < r.nodes.size →
      ∃ o r', runR (f c) r = (.ok o, r') ∧ Good r' ∧ Le r r' ∧ Fixed r r' ∧
        (∀ x ∈ o, CombinedBelow r'.nodes.size x.2) ∧
        o.map (fun x ↦ (x.1, x.2.mapS (valE env r'))) =
          (combineT (tagRels (valE env r) rels) c (valE env r rho)).map (c, ·)) :
    ∀ (cs : List Commitment) (r : Recorder), Good r → NodesIn r rels → rho < r.nodes.size →
      ∃ out r', runR (cs.filterMapM f) r = (.ok out, r') ∧ Good r' ∧ Le r r' ∧ Fixed r r' ∧
        (∀ x ∈ out, CombinedBelow r'.nodes.size x.2) ∧
        out.map (fun x ↦ (x.1, x.2.mapS (valE env r'))) =
          cs.filterMap fun c ↦ (combineT (tagRels (valE env r) rels) c (valE env r rho)).map (c, ·)
  | [], r, hg, _, _ => ⟨[], r, rfl, hg, Le.refl r, Fixed.refl r, by simp, rfl⟩
  | c :: cs, r, hg, hn, hrho => by
    obtain ⟨o, r1, h1, hg1, hle1, hfix1, hb1, hv1⟩ := hf c r hg hn hrho
    obtain ⟨out, r2, h2, hg2, hle2, hfix2, hb2, hv2⟩ := filterMapM_record env rels rho f hf cs r1 hg1
      (nodesIn_of_le hle1 hn) (lt_of_lt_of_le hrho (size_le hle1))
    rw [tagRels_of_le hg hle1 hn, valE_of_le hg hle1 hrho] at hv2
    rw [List.filterMapM_cons, runR_bind, h1]
    rcases o with _ | ⟨c', cb⟩
    · refine ⟨out, r2, h2, hg2, hle1.trans hle2, hfix1.trans hfix2, hb2, ?_⟩
      simp only [List.filterMap_cons, ← hv1]
      exact hv2
    · have hb := hb1 (c', cb) rfl
      refine ⟨(c', cb) :: out, r2, ?_, hg2, hle1.trans hle2, hfix1.trans hfix2, fun x hx ↦ ?_, ?_⟩
      · show runR (cs.filterMapM f >>= fun bs ↦ pure ((c', cb) :: bs)) r1 = _
        rw [runR_bind, h2]
        rfl
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact combinedBelow_mono hb (size_le hle2)
        · exact hb2 x hx
      · simp only [List.map_cons, List.filterMap_cons, ← hv1]
        rw [hv2, mapS_of_le hg1 hle2 hb]
        rfl

/-- **`combineAll` on the recorder is `combineAllT`**: as `combine_record`, one claim a commitment. -/
theorem combineAll_record (env : Env) {r : Recorder} (hg : Good r) {rels : List (Relation ℕ)}
    (hrels : NodesIn r rels) {rho : ℕ} (hrho : rho < r.nodes.size) :
    ∃ out r', runR (combineAll (M := RecordM) rels rho) r = (.ok out, r') ∧ Good r' ∧ Le r r' ∧ Fixed r r' ∧
      (∀ x ∈ out, CombinedBelow r'.nodes.size x.2) ∧
      out.map (fun x ↦ (x.1, x.2.mapS (valE env r'))) = combineAllT (tagRels (valE env r) rels) (valE env r rho) := by
  unfold combineAll combineAllT
  refine filterMapM_record env rels rho _ (fun c r hg hn hrho ↦ ?_) commitments r hg hrels hrho
  obtain ⟨cb, r1, h1, hg1, hle1, hfix1, hb1, hv1⟩ := combine_record env hg hn c hrho
  refine ⟨cb.map (c, ·), r1, ?_, hg1, hle1, hfix1, fun x hx ↦ ?_, ?_⟩
  · show runR (combine (M := RecordM) rels c rho >>= fun y ↦ pure (y.map (c, ·))) r = _
    rw [runR_bind, h1]
    rfl
  · rcases cb with _ | cb
    · cases hx
    · rw [Option.map_some, Option.mem_def, Option.some.injEq] at hx
      exact hx ▸ hb1 cb rfl
  · rw [← hv1, Option.map_map, Option.map_map]
    rfl

end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.combine_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.combine_record

/-- info: 'Pi1.Hazard.combineAll_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.combineAll_record
