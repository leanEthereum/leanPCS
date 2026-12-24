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
    ∀ (fuel : Nat) {w : Val} {c : EqCache Nat} {c' : EqCache E}, Rel.R w c c' →
    ∀ start, SimAt env w (EqCache.selector (M := RecordM) c start offset fuel)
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

/-- `equalRelation` on the recorder simulates it on `E`. -/
theorem sim_equalRelation {w : Val} (column : Column) {point : List Nat} {point' : List E}
    (hp : Rel.R w point point') {v : Nat} {v' : E} (hv : Rel.R w v v') :
    SimAt env w (equalRelation (M := RecordM) column point v) (equalRelation (M := ChannelM Id) column point' v') := by
  unfold equalRelation
  sauto

/-- `quotientTerms` on the recorder simulates it on `E`. -/
theorem sim_quotientTerms {w : Val} (column : Nat → Column) (sizes : List Nat) {ws : List Nat} {ws' : List E}
    (hw : Rel.R w ws ws') {scale : Nat} {scale' : E} (hs : Rel.R w scale scale') :
    SimAt env w (quotientTerms (M := RecordM) column sizes ws scale)
      (quotientTerms (M := ChannelM Id) column sizes ws' scale') := by
  unfold quotientTerms
  sauto

theorem sim_linearise {w : Val} (tuple : List KeccakVm.Form) {weights : List Nat} {weights' : List E}
    (hw : Rel.R w weights weights') {sent : Array (Option Nat)} {sent' : Array (Option E)}
    (hs : Rel.R w sent sent') :
    SimAt env w (linearise (M := RecordM) tuple weights sent) (linearise (M := ChannelM Id) tuple weights' sent') := by
  unfold linearise
  sauto

/-- `tablePart` on the recorder simulates `tablePart` on `E`. -/
theorem sim_tablePart {w : Val} (t : KeccakVm.Table) (logHeight : Nat) {weights : List Nat}
    {weights' : List E} (hw : Rel.R w weights weights') {beta : Nat} {beta' : E} (hb : Rel.R w beta beta')
    {point : List Nat} {point' : List E} (hp : Rel.R w point point') :
    SimAt env w (tablePart (M := RecordM) t logHeight weights beta point)
      (tablePart (M := ChannelM Id) t logHeight weights' beta' point') := by
  unfold tablePart
  sauto

/-- `weightPart` on the recorder simulates `weightPart` on `E`. -/
theorem sim_weightPart {w : Val} (layout : StackLayout) {basis : List Nat} {basis' : List E}
    (hb : Rel.R w basis basis') {parts : List (Column × Nat × Nat)} {parts' : List (Column × Nat × E)}
    (hp : Rel.R w parts parts') {c : EqCache Nat} {c' : EqCache E} (hc : Rel.R w c c') (column : Column) :
    SimAt env w (weightPart (M := RecordM) layout basis parts c column)
      (weightPart (M := ChannelM Id) layout basis' parts' c' column) := by
  unfold weightPart
  sauto

/-- `constraintRelation` on the recorder simulates it on `E`. -/
theorem sim_constraintRelation {w : Val} (shape : Shape) {parts : List (TablePart Nat)}
    {parts' : List (TablePart E)} (hp : Rel.R w parts parts') {pub : List Nat} {pub' : List E}
    (hpub : Rel.R w pub pub') {gamma t : Nat} {gamma' t' : E} (hg : Rel.R w gamma gamma')
    (ht : Rel.R w t t') {ws : List Nat} {ws' : List E} (hw : Rel.R w ws ws') {cv : Nat} {cv' : E}
    (hcv : Rel.R w cv cv') :
    SimAt env w (constraintRelation (M := RecordM) shape parts pub gamma t ws cv)
      (constraintRelation (M := ChannelM Id) shape parts' pub' gamma' t' ws' cv') := by
  unfold constraintRelation
  sauto

end Pi1.Graph

end
