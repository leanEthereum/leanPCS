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
    (h : Rel.R w terms terms') (column : Column) (p twist : Nat) {c : Nat × E} {c' : E} (hc : Rel.R w c c') :
    SimAt env w (mergeTerm (M := PM env) terms column p twist c) (mergeTerm (M := ChannelM Id) terms' column p twist c') := by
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

end Pi1.Graph

end
