module

public import Pi1.Graph.GScalar

/-!
# The generic helpers simulate: the sumchecks (`Transcript.lean`)
-/

@[expose] public section

namespace Pi1.Graph

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

variable {env : Env}

theorem sim_challengeOf {w : Val} (narrowed : Bool) :
    SimAt env w (if narrowed then Channel.sampleNarrow (S := Nat) (M := RecordM)
      else Channel.sample (S := Nat) (M := RecordM))
      (if narrowed then Channel.sampleNarrow (S := E) (M := ChannelM Id)
        else Channel.sample (S := E) (M := ChannelM Id)) :=
  SimAt.ite _ (fun _ ↦ sim_sampleNarrow) fun _ ↦ sim_sample

theorem sim_sumcheckRoundPoly {w : Val} (count : Nat) {claim : Nat} {claim' : E} (hc : Rel.R w claim claim')
    {eq : Option Nat} {eq' : Option E} (he : Rel.R w eq eq') :
    SimAt env w (sumcheckRoundPoly (M := RecordM) count claim eq)
        (sumcheckRoundPoly (M := ChannelM Id) count claim' eq') := by
  unfold sumcheckRoundPoly
  cases eq with
  | none =>
    cases eq' with
    | some => exact (he : False).elim
    | none =>
    sstep sim_nextScalar
    sstep (sim_nextScalars _)
    sstep (sim_sumList (by assumption))
    sstep (sim_add hc (by assumption))
    sdone
  | some r =>
    cases eq' with
    | none => exact (he : False).elim
    | some r' =>
    have hr : Rel.R w r r' := he
    clear he
    sstep (sim_nextScalars _)
    sstep (sim_sumList (by assumption))
    sstep (sim_mul hr (by assumption))
    sstep (sim_add hc (by assumption))
    sdone

theorem sim_sumcheckDrawn {w : Val} {claim : Nat} {claim' : E} (hc : Rel.R w claim claim') (count : Nat)
    {eqs : List (Option Nat)} {eqs' : List (Option E)} (he : Rel.R w eqs eqs') (narrowed : Bool) :
    SimAt env w (sumcheckDrawn (M := RecordM) claim count eqs narrowed)
      (sumcheckDrawn (M := ChannelM Id) claim' count eqs' narrowed) := by
  unfold sumcheckDrawn
  refine SimAt.bind (SimAt.foldlM (σ := Array Nat × Nat) (σ' := Array E × E)
    (ι := Option Nat) (ι' := Option E)
    (fun w1 p p' e e' hw1 hp he ↦ ?_) he ⟨List.Forall₂.nil, hc⟩) fun w2 p p' _ hp ↦ ?_
  · obtain ⟨pt, cl⟩ := p
    obtain ⟨pt', cl'⟩ := p'
    obtain ⟨hpt, hcl⟩ := hp
    dsimp only
    sstep (sim_sumcheckRoundPoly count hcl he)
    refine SimAt.jp_ite _ (sim_challengeOf narrowed) fun w3 c c' hw3 hcc ↦ ?_
    rel_up hw3
    sstep (sim_polyEval (by assumption) hcc)
    sdone
  · obtain ⟨pt, cl⟩ := p
    obtain ⟨pt', cl'⟩ := p'
    exact SimAt.pure ⟨hp.1, hp.2⟩

/-- `sumcheck` on the recorder simulates `sumcheck` on `E`. -/
theorem sim_sumcheck {w : Val} {claim : Nat} {claim' : E} (hc : Rel.R w claim claim') (count : Nat)
    {eqs : List (Option Nat)} {eqs' : List (Option E)} (he : Rel.R w eqs eqs') :
    SimAt env w (sumcheck (M := RecordM) claim count eqs) (sumcheck (M := ChannelM Id) claim' count eqs') :=
  sim_sumcheckDrawn hc count he false

theorem sim_pairPoint {w : Val} {z : Nat} {z' : E} (h : Rel.R w z z') :
    SimAt env w (pairPoint (M := RecordM) z) (pairPoint (M := ChannelM Id) z') := by
  unfold pairPoint
  sstep (sim_square h)
  sstep (sim_add (by assumption) h)
  sstep (sim_const _)
  sstep (sim_mul (by assumption) (by assumption))
  sstep (sim_add h (by assumption))
  sdone

theorem sim_pairRoundPoly {w : Val} (degree : Nat) {claim : Nat} {claim' : E} (hc : Rel.R w claim claim') :
    SimAt env w (pairRoundPoly (M := RecordM) degree claim) (pairRoundPoly (M := ChannelM Id) degree claim') := by
  unfold pairRoundPoly
  sstep (sim_nextScalars _)
  refine SimAt.bind (sim_nextScalars _) fun w1 high high' hw1 hhigh ↦ ?_
  rel_up hw1
  have hlen := rel_length' hhigh
  refine SimAt.bind (SimAt.foldlM (fun w2 c3 c3' p p' hw2 hc3 hp ↦ ?_)
    (rel_zip hhigh (hlen ▸ rel_data_list (List.range high.length))) hc) fun w3 c3 c3' hw3 hc3 ↦ ?_
  · obtain ⟨c, k⟩ := p
    obtain ⟨c', k'⟩ := p'
    obtain ⟨hcc, hk⟩ := hp
    obtain rfl := Rel.Data.eq hk
    dsimp only
    exact SimAt.ite _ (fun _ ↦ sim_add hc3 hcc) fun _ ↦ SimAt.pure hc3
  · rel_up hw3
    sdone

/-- `sumcheckPairsDrawn` on the recorder simulates it on `E`. -/
theorem sim_sumcheckPairsDrawn {w : Val} {claim : Nat} {claim' : E} (hc : Rel.R w claim claim')
    (degree vars : Nat) (narrowed : Bool) :
    SimAt env w (sumcheckPairsDrawn (M := RecordM) claim degree vars narrowed)
      (sumcheckPairsDrawn (M := ChannelM Id) claim' degree vars narrowed) := by
  unfold sumcheckPairsDrawn
  refine SimAt.bind (SimAt.foldlM (σ := Array Nat × Array Nat × Nat) (σ' := Array E × Array E × E)
    (ι := Nat) (ι' := Nat) (fun w1 p p' x x' hw1 hp _ ↦ ?_) (rel_data_list _) ⟨List.Forall₂.nil, List.Forall₂.nil, hc⟩)
    fun w2 p p' _ hp ↦ ?_
  · obtain ⟨pt, ch, cl⟩ := p
    obtain ⟨pt', ch', cl'⟩ := p'
    obtain ⟨hpt, hch, hcl⟩ := hp
    dsimp only
    sstep (sim_pairRoundPoly degree hcl)
    refine SimAt.jp_ite _ (sim_challengeOf narrowed) fun w4 c c' hw4 hcc ↦ ?_
    rel_up hw4
    refine SimAt.bind (sim_pairPoint hcc) fun w3 q q' hw3 hq ↦ ?_
    rel_up hw3
    obtain ⟨y0, y1⟩ := q
    obtain ⟨y0', y1'⟩ := q'
    obtain ⟨hy0, hy1⟩ := hq
    dsimp only
    sstep (sim_polyEval (by assumption) (by assumption))
    sdone
  · obtain ⟨pt, ch, cl⟩ := p
    obtain ⟨pt', ch', cl'⟩ := p'
    obtain ⟨hpt, hch, hcl⟩ := hp
    dsimp only
    refine SimAt.ite _ (fun _ ↦ ?_) fun _ ↦ ?_
    · refine SimAt.bind (sim_sumcheckDrawn hcl (degree + 1) (rel_cons (show Rel.R _ (none : Option Nat)
        (none : Option E) from trivial) rel_nil) narrowed) fun w3 q q' hw3 hq ↦ ?_
      rel_up hw3
      obtain ⟨last, cl2⟩ := q
      obtain ⟨last', cl2'⟩ := q'
      obtain ⟨hlast, hcl2⟩ := hq
      dsimp only
      refine SimAt.pure ⟨?_, ?_, hcl2⟩
      · exact rel_toList (rel_arr_append hpt (rel_toArray hlast))
      · exact rel_toList (rel_arr_append hch (rel_toArray hlast))
    · exact SimAt.pure ⟨rel_toList hpt, rel_toList hch, hcl⟩

end Pi1.Graph

end
