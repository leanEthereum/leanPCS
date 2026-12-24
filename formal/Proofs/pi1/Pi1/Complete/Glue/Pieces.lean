-- New here: the deterministic core's pieces filled with what is proved, the open ones taken as hypotheses.
module

public import Pi1.Complete.Glue.End
public import Pi1.Complete.Glue.Prefix
public import Pi1.Complete.Glue.FlockForm
public import Pi1.Complete.Glue.Flushes
public import Pi1.Complete.Core.Flock.Lin
public import Pi1.Complete.Core.Flock.Skip
public import Pi1.Complete.Core.Flock.Witness.Holds
public import Pi1.Complete.Core.Batch.Good.Pieces
public import Pi1.Complete.Core.Trace.Honest
public import Pi1.Complete.Core.Trace.Copies.Names
public import Pi1.Complete.Core.Rel.AtT.Constraint.Honest
public import Pi1.Complete.Phase.Order
public import Pi1.Complete.Phase.Count

/-!
# The deterministic core's pieces, filled

`CorePieces` (`Main.lean`) with every field proved filled (**`corePieces_of`**):

* `traceFacts`: the honest trace's facts (`Core.Trace.traceFacts_honest`);
* `c2Layout`: `c2Of`'s chunks are the verifier's at the reference shapes (`c2Layout_holds`, fork D4's `c2Layout_of`);
* `order`: the honest relations have a relation on each commitment (Flock's on `C1`, the heap's value on `C2`, the
  memory's addresses on the setup), so the combined claims are `C1`'s, `C2`'s, the setup's (`order_holds`);
* `prefixRun`: the verifier's prefix on the honest stream (fork PR's `prefixRun_of`, `readsAgree_eq`);
* `ring`: Flock's ring-switch relation read by the batch (`ringReads_holds`, fork FL3's `ringInnerHolds_dep` on the
  form of Flock's point and slices, `FlockCore.flockProve_form`, and `C1`'s `q_flock` block, fork D4's `c1Of_qflock`);
* `good`: the honest claims' terms well placed off the slots' degenerate point draw (`termsGood_holds`, fork D4's
  `termsGood_stages`, `slotsCheck_eq`);
* `sizes`: fork D4's `stackSizes`.

The open ones are hypotheses: the relations at `t` (`RelationsAtT`), Flock's completeness (`FlockComplete`; of fork
FL2's three facts `QflockSize` and `ZcInitHolds` are proved, `LinInitHolds` follows from `q_flock`'s rows, `RowsAt`),
the batch's reading of the relations' terms (`TermsRead`) (`flushesAgree` is proved by the kernel, `flushesAgree_eq`).
**`coreFacts_of_open`**: those → `CoreFacts Bad`; **`coreFacts_of_open_flock`**: the same with Flock's completeness
from `RowsAt` alone.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code Pi1.Ids Pi1.Complete.Weights

/-! ## The `SHA3` lanes' slots -/

/-- **The `SHA3` lanes' slots are below `2^11`** (`Good.slotsCheck`), from the lanes' slots (`keccakSlot_sha3`). -/
theorem slotsCheck_eq : Pi1.Complete.Good.slotsCheck = true := by
  unfold Pi1.Complete.Good.slotsCheck
  rw [List.all_eq_true]
  intro name hn
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hn
  have hc' : c < 86 := by rw [← Core.Trace.Copies.length_sha3Columns]; exact hc
  rw [← List.getD_eq_getElem _ "" hc, Core.Trace.Copies.keccakSlot_sha3 c hc']
  split_ifs with h1 h2
  · simp only [Option.all_some, decide_eq_true_eq]; omega
  · simp only [Option.all_some, decide_eq_true_eq]; omega
  · rfl

/-! ## `C2`'s layout -/

/-- **`C2Layout`**: at the reference shapes, `c2Of`'s chunks are the verifier's. -/
theorem c2Layout_holds : C2Layout := by
  intro S hS trace h1 h2 h3 program z alphas beta gamma c2 hc2
  refine Pi1.Complete.Good.c2Layout_of trace program z alphas beta gamma c2 hc2 ?_
  rw [Pi1.Complete.Good.heap_congr h1 h2 h3]
  exact Pi1.Complete.Good.blocks_r_shapes S hS

/-! ## The claims' order -/

variable {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}

/-- The memory's addresses' relation, on the setup, is among the main relations. -/
theorem setup_rel_mem (shape : Shape) (publicWords alphas weights : List E) (beta gamma t : E) (w vals : List E) :
    ∃ r ∈ (mainRelsE shape publicWords alphas weights beta gamma t w vals).relations, r.commitment = .setup := by
  unfold mainRelsE
  simp only []
  generalize foldReads (mainTableStepE shape.heights weights beta w) tableReadsE tables (#[], #[]) vals = fr
  obtain ⟨parts, relations⟩ := fr
  exact ⟨_, Array.mem_push_of_mem _ (Array.mem_push_of_mem _ (Array.mem_push_of_mem _
    (Array.mem_push_of_mem _ Array.mem_push_self))), rfl⟩

/-- The heap's value relation, on `C2`, is among the heap's relations. -/
theorem c2_rel_mem (shape : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (relations : Array (Relation E)) :
    ∃ r ∈ (heapRelationsE shape active weights beta w m relations).1, r.commitment = .c2 := by
  unfold heapRelationsE
  simp only []
  exact ⟨_, Array.mem_push_of_mem _ (Pi1.Complete.Core.AtT.mem_foldl_heapBlockStepE _ _ _ _ _ _ _
    (Array.mem_push_of_mem _ (Array.mem_push_of_mem _ Array.mem_push_self))), rfl⟩

/-- **The honest relations have a relation on each commitment.** -/
theorem rels_hasRel (s : Stages g deployment choice) (c : Commitment) : HasRel s.rels.toArray c := by
  unfold HasRel
  rw [List.toList_toArray]
  cases c
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
  · obtain ⟨r, hr, hc⟩ := c2_rel_mem _ _ _ _ _ _ _
    refine ⟨r, List.mem_append_left _ ?_, hc⟩
    unfold honestRelations relationsWith
    rw [Array.mem_toList_iff]
    exact hr
  · obtain ⟨r, hr, hc⟩ := setup_rel_mem _ _ _ _ _ _ _ _ _
    refine ⟨r, List.mem_append_left _ ?_, hc⟩
    unfold honestRelations relationsWith
    rw [Array.mem_toList_iff]
    exact Pi1.Complete.Core.AtT.mem_heapRelationsE _ _ _ _ _ _ _ _ hr

/-- **`HonestOrder`**: the honest combined claims are `C1`'s, `C2`'s, the setup's. -/
theorem order_holds : HonestOrder := by
  intro g deployment _ choice _ s
  have h := combined_fst s.rels.toArray (s.late.getD 0 0) (rels_hasRel s .c1) (rels_hasRel s .c2)
    (rels_hasRel s .setup)
  rw [List.toList_toArray] at h
  exact h

/-! ## Flock on the stages -/

/-- **Flock's point and slices on the stages**, in form. -/
theorem stages_flock (s : Stages g deployment choice) :
    ∃ new c : List E, new.length = 11 ∧ c.length = deployment.shape.heights.getD opSha3 0 ∧
      s.point = new.reverse ++ c ∧
      s.slices = (new.foldl FlockProver.foldTop (FlockProver.zFold ((qflockOf s.trace).map (·.lane))
        (FlockProver.eqTable c))).toList :=
  FlockCore.flockProve_form g _ _ _ _ s.hF

/-- The ring switch's map has six coordinates. -/
theorem ringMap_length (s : Stages g deployment choice) : (ringMapOf s.pointDraw s.late).length = 6 := by
  have hP := s.hP
  rw [backPre_run] at hP
  have h1 := congrArg (fun x : (List E × List E) × KeccakChannel ↦ x.1.1) hP
  change _ = s.pointDraw at h1
  unfold ringMapOf
  rw [List.length_append, List.length_drop, ← h1]
  simp [drawW, KeccakChannel.sampleWideWith]

/-- **`RingReads`**: the batch reads Flock's ring-switch relation on `C1`'s words. -/
theorem ringReads_holds : RingReads := by
  intro g deployment hD choice _ s
  obtain ⟨h1, h2, h3⟩ := traceOf_shape s.htrace
  have hL := Pi1.Complete.Good.layoutsOf_congr h1 h2 h3
  obtain ⟨new, c, hnew, hc, hpt, hsl⟩ := stages_flock s
  let D : Dep := ⟨s.trace.shape, deployment.program⟩
  have hV64 : batchV D.shape ≤ 64 := by
    show batchVarsOf (layoutsOf s.trace.shape) ≤ 64
    rw [hL]; exact batchVars_shapes _ hD
  have hκ : c.length = D.κ := by
    rw [hc]; show _ = s.trace.shape.heights.getD opSha3 0; rw [h3]
  have hmem : ringRelation s.point s.slices (ringMapOf s.pointDraw s.late) ∈ mine s.rels .c1 := by
    unfold mine
    rw [List.mem_filter]
    exact ⟨List.mem_append_right _ (List.mem_singleton_self _),
      by simp [ringRelation, Relation.commitment, Column.commitment]⟩
  have hMPt : (mergedPoint (mine s.rels .c1) s.point).take (11 + D.κ) = new.reverse ++ c := by
    have ht := mergedPoint_take (mine s.rels .c1) _ hmem ⟨.qflock, s.point, ringTwist, 1⟩
      (List.mem_singleton_self _)
    have hl : s.point.length = 11 + D.κ := by
      rw [hpt, List.length_append, List.length_reverse, hnew, hκ]
    rw [hl] at ht
    rw [ht, hpt]
  have hq : ∀ x < 2 ^ (11 + D.κ), s.c1.words.toArray.getD (qfOff D.shape + x) 0 =
      K.ofLane ((qflockOf s.trace).map (·.lane))[x]! := by
    intro x hx
    rw [commit_words s.hc1]
    exact Pi1.Complete.Good.c1Of_qflock s.trace x hx
  have hring := FlockCore.ringInnerHolds_dep D hV64 (ringMapOf s.pointDraw s.late)
    (mergedPoint (mine s.rels .c1) s.point) s.c1.words.toArray ((qflockOf s.trace).map (·.lane)) new c hnew
    (ringMap_length s) hκ hMPt hq
  have e1 : Pi1.Ids.layoutOf D.shape .c1 = Pi1.Complete.layoutOf (layoutsOf deployment.shape) .c1 := by
    show Pi1.Ids.layoutOf s.trace.shape .c1 = _
    unfold Pi1.Ids.layoutOf
    rw [hL]
    rfl
  have e2 : batchV D.shape = batchVarsOf (layoutsOf deployment.shape) := by
    show batchVarsOf (layoutsOf s.trace.shape) = _
    rw [hL]
  rw [e1, e2] at hring
  rw [hsl]
  exact hring

/-! ## The terms well placed -/

/-- **`TermsGood`**: off the slots' degenerate point draw, the honest claims' terms are well placed. -/
theorem termsGood_holds : TermsGood := by
  intro g deployment hD choice _ s hy
  obtain ⟨new, c, hnew, hc, hpt, -⟩ := stages_flock s
  exact Pi1.Complete.Good.termsGood_stages slotsCheck_eq g deployment hD choice s
    (by rw [hpt, List.length_append, List.length_reverse, hnew, hc])
    ⟨fun h ↦ hy (Or.inl h), fun h ↦ hy (Or.inr h)⟩

/-! ## The pieces and the core -/

/-- **The pieces of the deterministic core**, from the open ones: the relations at `t`, Flock's completeness, the
batch's reading of the relations' terms. -/
theorem corePieces_of (hrel : RelationsAtT) (hF : FlockComplete) (hterms : TermsRead) : CorePieces :=
  ⟨Core.Trace.traceFacts_honest, hrel, c2Layout_holds, order_holds, hF, prefixRun_of hF readsAgree_eq flushesAgree_eq,
    ringReads_holds, hterms, termsGood_holds, Pi1.Complete.Good.stackSizes⟩

/-- **The deterministic core from the open pieces.** -/
theorem coreFacts_of_open (hrel : RelationsAtT) (hF : FlockComplete) (hterms : TermsRead) : CoreFacts Bad :=
  coreFacts_of_pieces (corePieces_of hrel hF hterms)

/-- **The deterministic core from the open pieces**, Flock's completeness from fork FL2's three facts. -/
theorem coreFacts_of_open' (hrel : RelationsAtT) (hq : FlockCore.QflockSize) (hZ : FlockCore.ZcInitHolds)
    (hL : FlockCore.LinInitHolds) (hterms : TermsRead) : CoreFacts Bad :=
  coreFacts_of_open hrel (FlockCore.flockComplete_of hq hZ hL) hterms

/-- **The deterministic core from the open pieces**, Flock's completeness from `q_flock`'s rows (fork ZC1's
`zcInitHolds`, fork FL4's `qflockSize`, `linInitHolds_of_rows`). -/
theorem coreFacts_of_open_flock (hrel : RelationsAtT)
    (hrows : ∀ trace : Trace, trace.shape.validate = true →
      FlockCore.RowsAt ((qflockOf trace).map (·.lane)) (FlockBlock.abWords ((qflockOf trace).map (·.lane))).1
        (FlockBlock.abWords ((qflockOf trace).map (·.lane))).2 (FlockCore.sha3H trace))
    (hterms : TermsRead) : CoreFacts Bad :=
  coreFacts_of_open' hrel FlockCore.qflockSize FlockCore.zcInitHolds (FlockCore.linInitHolds_of_rows hrows) hterms

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.slotsCheck_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.slotsCheck_eq

/-- info: 'Pi1.Complete.Glue.c2Layout_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.c2Layout_holds

/-- info: 'Pi1.Complete.Glue.order_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.order_holds

/-- info: 'Pi1.Complete.Glue.ringReads_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.ringReads_holds

/-- info: 'Pi1.Complete.Glue.termsGood_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.termsGood_holds

/-- info: 'Pi1.Complete.Glue.corePieces_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.corePieces_of

/-- info: 'Pi1.Complete.Glue.coreFacts_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.coreFacts_of_open

/-- info: 'Pi1.Complete.Glue.coreFacts_of_open'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.coreFacts_of_open'

/-- info: 'Pi1.Complete.Glue.coreFacts_of_open_flock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.coreFacts_of_open_flock
