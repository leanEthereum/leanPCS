module

public import Pi1.Graph.GTranscript

/-!
# The generic helpers simulate: Flock's weights, the ring switch's target (`Flock.lean`, `Terminal.lean`,
`Tower.lean`)
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization

variable {env : Env}

/-- `lagrangeWeights` on the recorder simulates `lagrangeWeights` on `E`. -/
theorem sim_lagrangeWeights {w : Val} (count : Nat) {point : Nat} {point' : E} (h : Rel.R w point point') :
    SimAt env w (lagrangeWeights (M := RecordM) count point) (lagrangeWeights (M := ChannelM Id) count point') := by
  unfold lagrangeWeights
  dsimp only
  refine SimAt.bind (SimAt.mapM_arr (fun w1 x x' hw1 hx ↦ ?_) (rel_toArray (rel_data_list (List.range count))))
    fun w1 d d' hw1 hd ↦ ?_
  · obtain rfl := Rel.Data.eq hx
    rel_up hw1
    sstep (sim_const _)
    exact sim_add (by assumption) (by assumption)
  rel_up hw1
  sstep sim_one
  sstep sim_one
  refine SimAt.bind (SimAt.forIn (σ := Array Nat × Array Nat) (σ' := Array E × Array E)
    (ι := Nat) (ι' := Nat) (fun w2 i i' p p' hw2 hi hp ↦ ?_) (rel_data_list _)
    ⟨rel_arr_replicate _ (by assumption), rel_arr_replicate _ (by assumption)⟩) fun w3 p p' hw3 hp ↦ ?_
  · obtain rfl := Rel.Data.eq hi
    rel_up hw2
    obtain ⟨hp1, hp2⟩ := hp
    sauto
  rel_up hw3
  sstep (sim_const _)
  refine SimAt.mapM (fun w4 i i' hw4 hi ↦ ?_) (rel_data_list _)
  obtain rfl := Rel.Data.eq hi
  rel_up hw4
  sauto

/-- `lagrangeInterpolate` on the recorder simulates `lagrangeInterpolate` on `E`. -/
theorem sim_lagrangeInterpolate {w : Val} (count : Nat) {values : List Nat} {values' : List E}
    (hv : Rel.R w values values') {point : Nat} {point' : E} (h : Rel.R w point point') :
    SimAt env w (lagrangeInterpolate (M := RecordM) count values point)
      (lagrangeInterpolate (M := ChannelM Id) count values' point') := by
  unfold lagrangeInterpolate
  sstep (sim_lagrangeWeights count h)
  exact sim_dot (by assumption) hv

/-- `grouped` on the recorder simulates `grouped` on `E`. -/
theorem sim_grouped {w : Val} (n : Nat) {weights : Array Nat} {weights' : Array E}
    (hw : Rel.R w weights weights') {x : Nat → RecordM Nat} {x' : Nat → ChannelM Id E}
    (hx : ∀ w' q, w.Le w' → SimAt env w' (x q) (x' q)) :
    SimAt env w (grouped (M := RecordM) n weights x) (grouped (M := ChannelM Id) n weights' x') := by
  unfold grouped
  refine sim_sumMap (rel_data_list _) fun w1 g g' hw1 hg ↦ ?_
  obtain rfl := Rel.Data.eq hg
  rel_up hw1
  refine SimAt.bind (sim_sumMap (rel_data_list _) fun w2 q q' hw2 hq ↦ ?_) fun w3 s s' hw3 hs ↦ ?_
  · obtain rfl := Rel.Data.eq hq
    exact hx w2 q (hw1.trans hw2)
  · rel_up hw3
    exact sim_mul (rel_arr_getElem! Rel.default (by assumption) _) hs

/-! ## The ring switch's target -/

theorem sim_targetPairs {w : Val} (j : Nat) {f t : Nat} {f' t' : E} (hf : Rel.R w f f') (ht : Rel.R w t t') :
    ∀ {nodes : List Nat} {nodes' : List E}, Rel.R w nodes nodes' →
      SimAt env w (Tower.targetLevel.pairs (M := RecordM) j f t nodes)
        (Tower.targetLevel.pairs (M := ChannelM Id) j f' t' nodes')
  | [], [], _ => by unfold Tower.targetLevel.pairs; exact SimAt.pure List.Forall₂.nil
  | [_], [_], _ => by unfold Tower.targetLevel.pairs; exact SimAt.pure List.Forall₂.nil
  | a :: b :: rest, a' :: b' :: rest', h => by
    obtain ⟨ha, hb, hrest⟩ : Rel.R w a a' ∧ Rel.R w b b' ∧ Rel.R w rest rest' := by
      cases h with | cons ha h => cases h with | cons hb hrest => exact ⟨ha, hb, hrest⟩
    unfold Tower.targetLevel.pairs
    sstep (sim_mul ht hb)
    sstep (sim_add ha (by assumption))
    sstep (sim_squareN _ ha)
    sstep (sim_squareN _ hb)
    sstep (sim_mul ht (by assumption))
    sstep (sim_add (by assumption) (by assumption))
    sstep (sim_mul hf (by assumption))
    sstep (sim_add (by assumption) (by assumption))
    sstep (sim_targetPairs j hf ht hrest)
    sdone

theorem sim_targetLevel {w : Val} {nodes : List Nat} {nodes' : List E} (h : Rel.R w nodes nodes') (j : Nat)
    {f : Nat} {f' : E} (hf : Rel.R w f f') :
    SimAt env w (Tower.targetLevel (M := RecordM) nodes j f) (Tower.targetLevel (M := ChannelM Id) nodes' j f') := by
  unfold Tower.targetLevel
  sstep (sim_const _)
  exact sim_targetPairs j hf (by assumption) h

/-- `Tower.target` on the recorder simulates `Tower.target` on `E`. -/
theorem sim_target {w : Val} {slices map : List Nat} {slices' map' : List E} (hs : Rel.R w slices slices')
    (hm : Rel.R w map map') :
    SimAt env w (Tower.target (M := RecordM) slices map) (Tower.target (M := ChannelM Id) slices' map') := by
  unfold Tower.target
  dsimp only
  refine SimAt.bind (SimAt.foldlM_arr (σ := Array Nat) (σ' := Array E) (fun w1 v v' x x' hw1 hv hx ↦ ?_)
    (Rel.Data.refl _ _) (rel_toArray hs)) fun w1 vars vars' hw1 hvars ↦ ?_
  · obtain rfl := Rel.Data.eq hx
    sstep (sim_add (rel_arr_getElem! Rel.default hv _) (rel_arr_getElem! Rel.default hv _))
    sdone
  rel_up hw1
  refine SimAt.bind (SimAt.mapM (fun w2 sum sum' hw2 hsum ↦ ?_) (rel_data_list _)) fun w3 nodes nodes' hw3 hn ↦ ?_
  · obtain rfl := Rel.Data.eq hsum
    rel_up hw2
    sstep sim_zero
    refine SimAt.foldlM (fun w4 acc acc' v v' hw4 hacc hv ↦ ?_) (rel_data_list _) (by assumption)
    obtain rfl := Rel.Data.eq hv
    rel_up hw4
    exact sim_add hacc (rel_arr_getElem! Rel.default hvars _)
  rel_up hw3
  have hlen := rel_length' hm
  refine SimAt.bind (SimAt.foldlM (fun w4 acc acc' p p' hw4 hacc hp ↦ ?_)
    (rel_zip hm (hlen ▸ rel_data_list (List.range map.length))) hn) fun w5 roots roots' hw5 hn2 ↦ ?_
  · obtain ⟨f, j⟩ := p
    obtain ⟨f', j'⟩ := p'
    obtain ⟨hf, hj⟩ := hp
    obtain rfl := Rel.Data.eq hj
    exact sim_targetLevel hacc j hf
  rel_up hw5
  have hn' : List.Forall₂ (Rel.R w5) roots roots' := hn2
  match roots, roots', hn' with
  | [], [], _ => exact sim_zero
  | _ :: _, _ :: _, .cons hr _ => exact SimAt.pure hr

macro_rules | `(tactic| sgroup) => `(tactic|
    ((refine SimAt.bind (sim_grouped _ ?_ (fun _ _ hw ↦ ?_))
        (fun _ _ _ hw' _ ↦ ?_)) <;> first | srel | (rel_up hw; sauto) | rel_up hw'))

end Pi1.Graph

end
