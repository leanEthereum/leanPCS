module

public import Pi1.Graph.GFlock

/-!
# The generic helpers simulate: the Keccak-f block's terminal and Flock's verifier
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

variable {env : Env}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem sim_structuredTerminal {w : Val} {zSkip : Option (Nat × E)} {zSkip' : Option E}
    (hz : Rel.R w zSkip zSkip') {rowLow chiIn chiInPrime s : List (Nat × E)}
    {rowLow' chiIn' chiInPrime' s' : List E} (h1 : Rel.R w rowLow rowLow') (h2 : Rel.R w chiIn chiIn')
    (h3 : Rel.R w chiInPrime chiInPrime') (h4 : Rel.R w s s') {alpha : Nat × E} {alpha' : E}
    (ha : Rel.R w alpha alpha') :
    SimAt env w (structuredTerminal (M := PM env) zSkip rowLow chiIn chiInPrime s alpha)
      (structuredTerminal (M := ChannelM Id) zSkip' rowLow' chiIn' chiInPrime' s' alpha') := by
  have hlen : rowLow'.length = rowLow.length := (rel_length' h1).symm
  unfold structuredTerminal
  simp only [hlen]
  sop
  rcases zSkip with _ | z <;> rcases zSkip' with _ | z' <;> (try exact (hz : False).elim) <;>
    (try replace hz := rel_of_some hz) <;> dsimp only <;>
    first | sstep (SimAt.pure (rel_cons ?_ rel_nil)) | sop
  all_goals
    sop
    refine SimAt.bind (SimAt.flatMapM (fun w1 m m' hw1 hm ↦ ?_) ?_) fun w2 eL eL' hw2 heL ↦ ?_
    · rel_up hw1
      exact SimAt.mapM (fun w3 l l' hw3 hl ↦ by rel_up hw3; exact sim_mul hl hm) (by srel)
    · srel
    rel_up hw2
    sop
    sop
    -- The correlations.
    refine SimAt.bind (SimAt.forIn (σ := Array (Option (Array (Nat × E))) × Array (Nat × E))
      (σ' := Array (Option (Array E)) × Array E) (ι := Nat) (ι' := Nat)
      (fun w3 off off' p p' hw3 hoff hp ↦ ?_) (rel_data_list _) ?_) fun w4 cr cr' hw4 hcr ↦ ?_
    · obtain rfl := Rel.Data.eq hoff
      rel_up hw3
      obtain ⟨hp1, hp2⟩ := hp
      obtain ⟨o, o', ho, hpo, hpo'⟩ : ∃ o o', Rel.R w3 o o' ∧ p.1[off % 2 ^ max (packing - rowLow.length) 3]! = o ∧
          p'.1[off % 2 ^ max (packing - rowLow.length) 3]! = o' :=
        ⟨_, _, rel_arr_getElem! (by exact trivial) hp1 _, rfl, rfl⟩
      rw [hpo, hpo']
      rcases o with _ | q <;> rcases o' with _ | q' <;> (try exact (ho : False).elim) <;>
        (try replace ho := rel_of_some ho) <;> dsimp only <;> sauto
    · exact ⟨rel_arr_replicate _ (by exact trivial), rel_arr_replicate _ (by assumption)⟩
    rel_up hw4
    obtain ⟨hcr1, hcr2⟩ := hcr
    sauto
    -- The round constants.
    refine SimAt.bind (SimAt.forIn (σ := (Nat × E) × (Nat × E)) (σ' := E × E) (ι := Nat) (ι' := Nat)
      (fun w5 z z' p p' hw5 hzz hp ↦ ?_) (rel_data_list _) ⟨?_, ?_⟩) fun w6 rc rc' hw6 hrc ↦ ?_
    · obtain rfl := Rel.Data.eq hzz
      rel_up hw5
      obtain ⟨hp1, hp2⟩ := hp
      sauto
    · assumption
    · assumption
    rel_up hw6
    obtain ⟨hrc1, hrc2⟩ := hrc
    sauto
    -- `b`'s terms.
    refine SimAt.bind (SimAt.forIn (σ := Array (Nat × E)) (σ' := Array E) (ι := Nat) (ι' := Nat)
      (fun w7 i i' p p' hw7 hii hp ↦ ?_) (rel_data_list _) (rel_arr_replicate _ (by assumption)))
      fun w8 g g' hw8 hg ↦ ?_
    · obtain rfl := Rel.Data.eq hii
      rel_up hw7
      sauto
    rel_up hw8
    sauto

theorem sim_zerocheck {w : Val} (logN k : Nat) {eqFirst : Nat × E} {eqFirst' : E} (h : Rel.R w eqFirst eqFirst') :
    SimAt env w (zerocheck (M := PM env) logN k eqFirst) (zerocheck (M := ChannelM Id) logN k eqFirst') := by
  unfold zerocheck
  sauto

theorem sim_verifyWalked {w : Val} (logN k : Nat) {eqFirst : Nat × E} {eqFirst' : E}
    (h : Rel.R w eqFirst eqFirst') :
    SimAt env w (verifyWalked (M := PM env) logN k eqFirst) (verifyWalked (M := ChannelM Id) logN k eqFirst') := by
  unfold verifyWalked
  sauto

end Pi1.Graph

end
