-- New here: the batch reads the honest relations' terms, from the column terms' placement.
module

public import Pi1.Complete.Glue.Pieces

/-!
# The batch reads the honest relations' terms

`TermsRead` (`Defs.lean`) from one fact about the relations at `t` alone, **`TermsPlaced`**: at a reference shape's
sizes, each column term (not a `q_flock` slot) of an honest relation is on its relation's commitment, its column in one
aligned block or three of that commitment's layout (`ColBlocks`), its point of at least the column's variables
(**`termsRead_of`**). The rest is the stages':

* the honest stacks are the layouts' at the deployment's shape and the committed words (`honestStacks_eq`);
* a slot term is read at its own point `y(t)`, off the slots' degenerate point draw (`slot_self`), on `q_flock`'s block
  (`Pi1.Ids.qfBlock`), by fork D3's `termReads_slot`;
* a column term by fork D3's `termReads_column`, at the merged point it is a prefix of (`mergedPoint_take`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code Pi1.Ids Pi1.Complete.Weights

/-- **The honest relations' column terms are placed**: at a reference shape's sizes, each column term (not a slot) of
an honest relation at `t` is on its relation's commitment, its column in one aligned block or three of that
commitment's layout, its point of at least the column's variables. -/
def TermsPlaced : Prop :=
  ∀ S ∈ shapes, ∀ (trace : Trace), trace.shape.logMemory = S.logMemory → trace.shape.logBytecode = S.logBytecode →
  trace.shape.heights = S.heights →
  ∀ (program : Spec.KeccakVm.Program) (c2 : C2Data) (c beta gamma t : E),
  ∀ r ∈ honestRelations trace program c2 (busSquares c 4) beta gamma t, ∀ tm ∈ r.terms,
    (∀ j, tm.column ≠ .qflockSlot j) →
      tm.column.commitment = r.commitment ∧
      ColBlocks (Pi1.Complete.layoutOf (layoutsOf S) r.commitment) tm.column ∧
      lv (Pi1.Complete.layoutOf (layoutsOf S) r.commitment) tm.column ≤ tm.point.length

variable {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}

/-- The setup's words depend on the shape's sizes only. -/
theorem setupWords_congr (program : Spec.KeccakVm.Program) :
    ∀ (S S' : Shape), S.logMemory = S'.logMemory → S.logBytecode = S'.logBytecode →
      (setupWords program S).toArray = (setupWords program S').toArray
  | ⟨a, b, _⟩, ⟨a', b', _⟩, h1, h2 => by
    simp only at h1 h2
    subst h1 h2
    rfl

/-- **The honest stacks are the layouts' at the deployment's shape and the committed words.** -/
theorem honestStacks_eq (hD : deployment.shape ∈ shapes) (s : Stages g deployment choice) (c : Commitment) :
    honestStacks s.trace.shape (c1Of s.trace) (setupOf s.trace deployment.program) s.c2 c =
      (Pi1.Complete.layoutOf (layoutsOf deployment.shape) c, s.stacks c) := by
  obtain ⟨h1, h2, h3⟩ := traceOf_shape s.htrace
  cases c
  · refine Prod.ext ?_ ?_
    · show StackLayout.new (c1Columns s.trace.shape) = _
      rw [layoutOf_c1]
      unfold c1Columns
      rw [h1, h2, h3]
    · show c1Of s.trace = s.c1.words.toArray
      rw [commit_words s.hc1]
      rfl
  · refine Prod.ext ?_ rfl
    obtain ⟨hcc, hlc⟩ := Pi1.Complete.Good.c2Layout_stages g deployment hD choice s
    have hheap : s.trace.shape.heap = deployment.shape.heap := Pi1.Complete.Good.heap_congr h1 h2 h3
    have hcv : constraintCount s.trace.shape = constraintCount deployment.shape :=
      Pi1.Complete.Good.constraintCount_congr h1 h3
    have hlc' : Pi1.Ids.leafChunksOf s.trace.shape = Pi1.Sound.Code.leafChunksOf deployment.shape := by
      rw [Pi1.Ids.leafChunksOf_code]
      unfold Pi1.Sound.Code.leafChunksOf
      rw [hheap]
    show StackLayout.new (c2Columns s.trace.shape.heap.h s.c2.constraintChunks s.c2.leafChunks) = _
    rw [layoutOf_c2, hcc, hlc, hcv, hlc', hheap]
    rfl
  · refine Prod.ext ?_ ?_
    · show StackLayout.new (setupColumns s.trace.shape) = _
      rw [layoutOf_setup]
      unfold setupColumns
      rw [h1, h2]
    · show (setupWords deployment.program s.trace.shape).toArray = s.f.words.toArray
      rw [commit_words s.hf]
      exact setupWords_congr _ _ _ h1 h2

theorem getD_zero_prefix {y P : List E} (h : y <+: P) (hy : y ≠ []) : P.getD 0 0 = y.getD 0 0 := by
  obtain ⟨u, rfl⟩ := h
  rcases y with _ | ⟨a, y⟩
  · exact absurd rfl hy
  · rfl

/-- **A slot term is read at its own point**, `y(t)`, off the slots' degenerate point draw: no other point of `C1`'s
relations extends it. -/
theorem slot_self (s : Stages g deployment choice) (hy : ¬ s.BadY) {r : Relation E}
    (hr : r ∈ mine s.rels .c1) {tm : Term E} (htm : tm ∈ r.terms)
    (hpt : tm.point = yOf s.trace.shape (s.pointDraw.getD 0 0))
    (hκ : 1 ≤ s.trace.shape.heights.getD opSha3 0) :
    mergedPoint (mine s.rels .c1) tm.point = tm.point := by
  set S := s.trace.shape
  set t := s.pointDraw.getD 0 0
  have hyl : (yOf S t).length = S.heights.getD opSha3 0 := yOf_length S t
  have hyne : yOf S t ≠ [] := fun h ↦ by
    have h2 := hyl; rw [h, List.length_nil] at h2; omega
  refine Pi1.Complete.Good.mergedPoint_self _ r hr tm htm fun r' hr' tm' htm' hpre ↦ ?_
  rw [hpt] at hpre ⊢
  obtain ⟨hrel', hrc''⟩ := List.mem_filter.mp hr'
  have hr1 : r'.commitment = .c1 := by simpa using hrc''
  rcases List.mem_append.mp hrel' with h | h
  · rcases (Pi1.Complete.Good.relationsWith_good slotsCheck_eq S s.trace.publicInput _ _ _ t _ r' h).points hr1
        tm' htm' with ⟨k, hk⟩ | hk
    · exfalso
      rw [hk] at hpre
      have hk0 : k ≠ 0 := fun h0 ↦ by
        rw [h0, List.take_zero] at hpre
        exact hyne (List.prefix_nil.mp hpre)
      have := getD_zero_prefix hpre hyne
      rw [Pi1.Complete.Good.take_getD_zero _ _ hk0, digitsAt, digitsE_getD _ _ 0 (by omega)] at this
      exact hy ((badY_iff s hκ).mpr (Or.inl (by rw [← this]; simp [digitP]; rfl)))
    · exact hk
  · rw [List.mem_singleton] at h
    subst h
    simp only [ringRelation, List.mem_singleton] at htm'
    subst htm'
    exfalso
    exact hy ((badY_iff s hκ).mpr (Or.inr (getD_zero_prefix hpre hyne).symm))

/-- **`TermsRead`** from the honest relations' column terms' placement. -/
theorem termsRead_of (hP : TermsPlaced) : TermsRead := by
  intro g deployment hD choice hV s hy c r hr hrel tm htm
  obtain ⟨h1, h2, h3⟩ := traceOf_shape s.htrace
  have hrc : r.commitment = c := by
    have := (List.mem_filter.mp hr).2
    simpa using this
  have hG := Pi1.Complete.Good.relationsWith_good slotsCheck_eq s.trace.shape s.trace.publicInput
    (busSquares (s.bus.getD 0 0) 4) (s.bus.getD 1 0) (s.bus.getD 2 0) (s.pointDraw.getD 0 0) _ r hrel
  have htw : tm.twist = 0 := (hG.twsl tm htm).1
  have hV64 : batchVarsOf (layoutsOf deployment.shape) ≤ 64 := batchVars_shapes _ hD
  have hLs : LimbsSmall (Pi1.Complete.layoutOf (layoutsOf deployment.shape) c) :=
    limbsSmall_of deployment.shape hV64 c
  have hLV := Pi1.Complete.layoutOf_le (layouts := layoutsOf deployment.shape) c
  have hsize := Pi1.Complete.Good.stackSizes g deployment hD choice hV s c
  have hst := honestStacks_eq hD s
  by_cases hcol : ∃ j, tm.column = .qflockSlot j
  · obtain ⟨j, hj⟩ := hcol
    obtain ⟨hpy, hr1⟩ := hG.slot tm htm j hj
    have hc1 : c = .c1 := hrc.symm.trans hr1
    subst hc1
    have hjlt : j < 2 ^ 11 := (hG.twsl tm htm).2 j hj
    set D : Dep := ⟨deployment.shape, deployment.program⟩
    have hDκ : D.κ = s.trace.shape.heights.getD opSha3 0 := by
      show deployment.shape.heights.getD opSha3 0 = _; rw [h3]
    have hκ : 1 ≤ s.trace.shape.heights.getD opSha3 0 := by
      rw [h3]; exact (evalShape_of D hD).kappa
    have hb := qfBlock D
    have hyl : tm.point.length = D.κ := by rw [hpy, yOf_length, hDκ]
    refine termReads_slot _ _ _ _ _ tm _ j hj (slot_self s hy hr htm hpy hκ) _ _ hb.limbs hb.aligned hb.inside
      hV64 hLs hLV hsize (by rw [hyl]; omega) ?_ (hst .c1)
    rw [hyl, show _root_.KeccakVm.kWords + D.κ - D.κ = 11 by simp [_root_.KeccakVm.kWords]]
    exact hjlt
  · have hcol' : ∀ j, tm.column ≠ .qflockSlot j := fun j h ↦ hcol ⟨j, h⟩
    obtain ⟨hcc, hblk, hp⟩ := hP deployment.shape hD s.trace h1 h2 h3 deployment.program s.c2 (s.bus.getD 0 0)
      (s.bus.getD 1 0) (s.bus.getD 2 0) (s.pointDraw.getD 0 0) r hrel tm htm hcol'
    rw [hrc] at hcc hblk hp
    refine termReads_column _ _ _ _ _ tm _ (mergedPoint_take _ r hr tm htm) hcol' (by rw [htw]; decide) hV64 hLs
      hLV hblk hsize hp ?_
    rw [hcc]
    exact hst c

/-- **The deterministic core from the open pieces**, the batch's reading from the column terms' placement. -/
theorem coreFacts_of_placed (hrel : RelationsAtT) (hP : TermsPlaced) : CoreFacts Bad :=
  coreFacts_of_open hrel (termsRead_of hP)

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.honestStacks_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.honestStacks_eq

/-- info: 'Pi1.Complete.Glue.slot_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.slot_self

/-- info: 'Pi1.Complete.Glue.termsRead_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.termsRead_of

/-- info: 'Pi1.Complete.Glue.coreFacts_of_placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.coreFacts_of_placed
