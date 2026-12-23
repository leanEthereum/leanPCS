module

public import Pi1.Graph.GTables

/-!
# The generic helpers simulate: the verifier's parts (`Verifier.lean`, `Tables.lean`)
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

variable {env : Env}

theorem sim_eqCacheSelector (offset : Nat) :
    ∀ (fuel : Nat) {w : Val} {c : EqCache (Nat × E)} {c' : EqCache E}, Rel.R w c c' →
    ∀ start, SimAt env w (EqCache.selector (M := PM env) c start offset fuel)
      (EqCache.selector (M := ChannelM Id) c' start offset fuel)
  | 0, _, _, _, hc, _ => by
    unfold EqCache.selector
    sauto
  | fuel + 1, w, c, c', hc, start => by
    have hl : c'.r.length = c.r.length := (rel_length' hc.1).symm
    unfold EqCache.selector
    simp only [hl]
    sauto
    sstep (sim_eqCacheSelector offset fuel ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩ (start + 1))
    sauto

theorem sim_mergeTerm {w : Val} {terms : Array (Column × Nat × Nat × (Nat × E))} {terms' : Array (Column × Nat × Nat × E)}
    (h : Rel.R w terms terms') {column column' : Column} (hcol : column = column') {p p' : Nat} (hp : p = p')
    {twist twist' : Nat} (htw : twist = twist') {c : Nat × E} {c' : E} (hc : Rel.R w c c') :
    SimAt env w (mergeTerm (M := PM env) terms column p twist c)
      (mergeTerm (M := ChannelM Id) terms' column' p' twist' c') := by
  subst hcol hp htw
  unfold mergeTerm
  smatch
  · sauto
  · have hd : Rel.R w (default : Column × Nat × Nat × (Nat × E)) (default : Column × Nat × Nat × E) :=
      ⟨rfl, rfl, rfl, Rel.default⟩
    have hi := rel_arr_getElem! hd h o0
    refine SimAt.bind (sim_add (rel_snd (rel_snd (rel_snd hi))) hc) fun w1 x x' hw1 hx ↦ ?_
    exact SimAt.pure (rel_set! (Rel.mono hw1 h) o0 ⟨(Rel.mono hw1 hi).1, (Rel.mono hw1 hi).2.1,
      (Rel.mono hw1 hi).2.2.1, hx⟩)

theorem sim_equalRelation {w : Val} (column : Column) {point : List (Nat × E)} {point' : List E}
    (hp : Rel.R w point point') {v : Nat × E} {v' : E} (hv : Rel.R w v v') :
    SimAt env w (equalRelation (M := PM env) column point v) (equalRelation (M := ChannelM Id) column point' v') := by
  unfold equalRelation
  sauto

theorem sim_quotientTerms {w : Val} (column : Nat → Column) (sizes : List Nat) {ws : List (Nat × E)} {ws' : List E}
    (hw : Rel.R w ws ws') {scale : Nat × E} {scale' : E} (hs : Rel.R w scale scale') :
    SimAt env w (quotientTerms (M := PM env) column sizes ws scale)
      (quotientTerms (M := ChannelM Id) column sizes ws' scale') := by
  unfold quotientTerms
  sauto

theorem sim_linearise {w : Val} (tuple : List KeccakVm.Form) {weights : List (Nat × E)} {weights' : List E}
    (hw : Rel.R w weights weights') {sent : Array (Option (Nat × E))} {sent' : Array (Option E)}
    (hs : Rel.R w sent sent') :
    SimAt env w (linearise (M := PM env) tuple weights sent) (linearise (M := ChannelM Id) tuple weights' sent') := by
  unfold linearise
  sauto

theorem sim_tablePart {w : Val} (t : KeccakVm.Table) (logHeight : Nat) {weights : List (Nat × E)}
    {weights' : List E} (hw : Rel.R w weights weights') {beta : Nat × E} {beta' : E} (hb : Rel.R w beta beta')
    {point : List (Nat × E)} {point' : List E} (hp : Rel.R w point point') :
    SimAt env w (tablePart (M := PM env) t logHeight weights beta point)
      (tablePart (M := ChannelM Id) t logHeight weights' beta' point') := by
  unfold tablePart
  sauto

theorem sim_weightPart {w : Val} (layout : StackLayout) {basis : List (Nat × E)} {basis' : List E}
    (hb : Rel.R w basis basis') {parts : List (Column × Nat × (Nat × E))} {parts' : List (Column × Nat × E)}
    (hp : Rel.R w parts parts') {c : EqCache (Nat × E)} {c' : EqCache E} (hc : Rel.R w c c') (column : Column) :
    SimAt env w (weightPart (M := PM env) layout basis parts c column)
      (weightPart (M := ChannelM Id) layout basis' parts' c' column) := by
  unfold weightPart
  sauto

theorem sim_weightAt {w : Val} {claim : Combined (Nat × E)} {claim' : Combined E} (hc : Rel.R w claim claim')
    (layout : StackLayout) {r : List (Nat × E)} {r' : List E} (hr : Rel.R w r r') (baseId : Nat)
    {ringMap : List (Nat × E)} {ringMap' : List E} (hm : Rel.R w ringMap ringMap') :
    SimAt env w (weightAt (M := PM env) claim layout r baseId ringMap)
      (weightAt (M := ChannelM Id) claim' layout r' baseId ringMap') := by
  have hl : ∀ p, (claim'.points.getD p []).length = (claim.points.getD p []).length := fun p ↦
    (rel_length' (rel_getD hc.1 p (List.Forall₂.nil))).symm
  unfold weightAt
  simp only [hl]
  sauto

theorem sim_batch {w : Val} {combined : List (Commitment × Combined (Nat × E))}
    {combined' : List (Commitment × Combined E)} (hc : Rel.R w combined combined')
    (layouts : List (Commitment × StackLayout)) {ringMap : List (Nat × E)} {ringMap' : List E}
    (hm : Rel.R w ringMap ringMap') {lambda : Nat × E} {lambda' : E} (hl : Rel.R w lambda lambda') :
    SimAt env w (batch (M := PM env) combined layouts ringMap lambda)
      (batch (M := ChannelM Id) combined' layouts ringMap' lambda') := by
  have hlen : combined'.length = combined.length := (rel_length' hc).symm
  unfold batch
  simp only [hlen]
  sauto

theorem sim_constraintRelation {w : Val} (shape : Shape) {parts : List (TablePart (Nat × E))}
    {parts' : List (TablePart E)} (hp : Rel.R w parts parts') {pub : List (Nat × E)} {pub' : List E}
    (hpub : Rel.R w pub pub') {gamma t : Nat × E} {gamma' t' : E} (hg : Rel.R w gamma gamma')
    (ht : Rel.R w t t') {ws : List (Nat × E)} {ws' : List E} (hw : Rel.R w ws ws') {cv : Nat × E} {cv' : E}
    (hcv : Rel.R w cv cv') :
    SimAt env w (constraintRelation (M := PM env) shape parts pub gamma t ws cv)
      (constraintRelation (M := ChannelM Id) shape parts' pub' gamma' t' ws' cv') := by
  unfold constraintRelation
  sauto

theorem sim_combine {w : Val} {relations : List (Relation (Nat × E))} {relations' : List (Relation E)}
    (hr : Rel.R w relations relations') (commitment : Commitment) {rho : Nat × E} {rho' : E}
    (hrho : Rel.R w rho rho') :
    SimAt env w (combine (M := PM env) relations commitment rho) (combine (M := ChannelM Id) relations' commitment rho') := by
  unfold combine
  sauto
  -- The points merged alike on both sides: the verifier's points are the paired run's values.
  sproj
  refine SimAt.pure (rel_some ⟨?_, ?_, ?_, ?_⟩) <;> dsimp only
  · exact rel_map (rel_data_list _) fun x _ h ↦ by cases Rel.Data.eq h; exact rel_get_proj ‹_› x
  · srel
  · srel
  · exact rel_length' (by srel)

end Pi1.Graph

end
