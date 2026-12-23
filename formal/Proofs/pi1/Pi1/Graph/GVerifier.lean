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
  · rename_i i _ _ _
    have hd : Rel.R w (default : Column × Nat × Nat × (Nat × E)) (default : Column × Nat × Nat × E) :=
      ⟨rfl, rfl, rfl, Rel.default⟩
    have hi := rel_arr_getElem! hd h i
    refine SimAt.bind (sim_add (rel_snd (rel_snd (rel_snd hi))) hc) fun w1 x x' hw1 hx ↦ ?_
    exact SimAt.pure (rel_set! (Rel.mono hw1 h) i ⟨(Rel.mono hw1 hi).1, (Rel.mono hw1 hi).2.1,
      (Rel.mono hw1 hi).2.2.1, hx⟩)

end Pi1.Graph

end
