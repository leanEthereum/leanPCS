-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Inst.Claims
public import Pi1.Sound.Code.Link

/-!
# What the chain program's result opens

**`outFacts`** (`Pi1.Sound.Inst.OutFacts`): on a transcript that fits π1-rec4's rounds and a tail of three values,
the chain program's result opens `C1`, `C2` and the setup, in that order, at points of their stacks' variables (the
batch's point cut to each stack), on the roots and out-of-domain answers rounds `0` and `c2Round` read.

* `filterMap_combine_get`: the relations give one combined claim a commitment, in `commitments`' order;
* `batchEndE_fst`: the batch's openings are its claims' commitments, the point cut to each stack, the stacks' values;
* `length_sumcheckPairsE`: the paired sumcheck's point has the batch's variables.
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 LeanVM.Parameters UniSound

/-! ## One claim a commitment -/

/-- Combining gives one claim each for `C1`, `C2` and the setup, in that order. -/
theorem filterMap_combine_get (rels : List (Relation E)) (rho : E) (h1 : (combineE rels .c1 rho).isSome)
    (h2 : (combineE rels .c2 rho).isSome) (h3 : (combineE rels .setup rho).isSome) :
    (commitments.filterMap fun c ↦ (combineE rels c rho).map fun x ↦ (c, x)) =
      [(.c1, (combineE rels .c1 rho).get h1), (.c2, (combineE rels .c2 rho).get h2),
        (.setup, (combineE rels .setup rho).get h3)] := by
  rw [Option.isSome_iff_exists] at h1 h2 h3
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨d, hd⟩ := h3
  simp [commitments, ha, hb, hd]

/-! ## The batch's openings -/

/-- A stack's layout by its commitment (`batch`'s lookup). -/
def layoutOf (layouts : List (Commitment × StackLayout)) (c : Commitment) : StackLayout :=
  ((layouts.find? (·.1 == c)).map (·.2)).getD default

theorem map_zipIdx_fst {α β : Type} (f : α → β) :
    ∀ (l : List α) (n : Nat), (l.zipIdx n).map (fun x ↦ f x.1) = l.map f
  | [], _ => rfl
  | a :: l, n => by simp [List.zipIdx_cons, map_zipIdx_fst f l (n + 1)]

theorem batchEndE_fst (combined : List (Commitment × Combined E)) (layouts : List (Commitment × StackLayout))
    (ringMap : List E) (lambda : E) (r : List E) (last : E) (values : List E) :
    (batchEndE combined layouts ringMap lambda r last values).1 =
      (combined.zip values).map fun cv ↦ (cv.1.1, r.take (layoutOf layouts cv.1.1).vars, cv.2) := by
  have key : ∀ (l : List (((Commitment × Combined E) × E) × Nat)) (acc : E × E × Array (Commitment × List E × E)),
      (l.foldl (batchStepE layouts ringMap lambda r) acc).2.2.toList =
        acc.2.2.toList ++ l.map fun x ↦ (x.1.1.1, r.take (layoutOf layouts x.1.1.1).vars, x.1.2) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      obtain ⟨sum, scale, openings⟩ := acc
      obtain ⟨⟨⟨c, claim⟩, v⟩, k⟩ := x
      simp [batchStepE, layoutOf]
  unfold batchEndE
  simp only [key, List.nil_append]
  exact map_zipIdx_fst (fun cv : (Commitment × Combined E) × E ↦ (cv.1.1, r.take (layoutOf layouts cv.1.1).vars, cv.2))
    _ 0

/-! ## The batch's point -/

theorem size_foldl_pairStepE : ∀ (l : List (List E × E)) (acc : Array E × Array E × E),
    (l.foldl pairStepE acc).1.size = acc.1.size + 2 * l.length
  | [], _ => by simp
  | x :: l, acc => by
    rw [List.foldl_cons, size_foldl_pairStepE l]
    obtain ⟨p, c, cl⟩ := acc
    simp [pairStepE]
    omega

theorem length_sumcheckFold_one (rs : List (List E × E)) (c : E) (h : rs ≠ []) :
    (sumcheckFold [none] rs c).1.length = 1 := by
  obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [sumcheckFold]

/-- **The paired sumcheck's point has the batch's variables.** -/
theorem length_sumcheckPairsE (claim : E) (vars : Nat) (rounds : List (List E × E))
    (h : rounds.length = vars / 2 + vars % 2) : (sumcheckPairsE claim 2 vars rounds).1.length = vars := by
  rw [sumcheckPairsE_eq]
  have hs := size_foldl_pairStepE (rounds.take (vars / 2)) (#[], #[], claim)
  have ht : (rounds.take (vars / 2)).length = vars / 2 := by simp; omega
  split_ifs with hodd
  · have hne : rounds.drop (vars / 2) ≠ [] := by
      intro he; have := congrArg List.length he; simp at this; omega
    simp only [Array.toList_append, List.length_append, Array.length_toList, hs, ht,
      length_sumcheckFold_one _ _ hne]
    simp; omega
  · simp only [Array.length_toList, hs, ht]
    simp; omega

theorem heapRelationsE_snd (shape : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (rels : Array (Relation E)) :
    (heapRelationsE shape active weights beta w m rels).2 = (leafChunksOf shape).toArray := by
  simp [heapRelationsE, heapFold_snd, leafChunksOf_eq]

theorem heapRelationsE_mono (shape : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (rels : Array (Relation E)) {c : Commitment} (h : ∃ r ∈ rels.toList, r.commitment = c) :
    ∃ r ∈ (heapRelationsE shape active weights beta w m rels).1.toList, r.commitment = c := by
  unfold heapRelationsE
  refine exists_push _ _ (exists_heapFold _ _ _ _ _ _ ?_)
  exact exists_push _ _ (exists_push _ _ (exists_push _ _ h))

theorem heapRelationsE_c2 (shape : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (rels : Array (Relation E)) :
    ∃ r ∈ (heapRelationsE shape active weights beta w m rels).1.toList, r.commitment = .c2 := by
  unfold heapRelationsE
  refine exists_push _ _ (exists_heapFold _ _ _ _ _ _ ?_)
  exact exists_push _ _ (exists_push _ _ (exists_push_self _ _ (by simp [Relation.commitment, Column.commitment,
    term])))

theorem mainRelsE_setup (shape : Shape) (publicWords alphas weights : List E) (beta gamma t : E) (w vals : List E) :
    ∃ r ∈ (mainRelsE shape publicWords alphas weights beta gamma t w vals).relations.toList, r.commitment = .setup := by
  unfold mainRelsE
  dsimp only
  repeat (first
    | (refine exists_push_self _ _ ?_; simp [Relation.commitment, Column.commitment, term]; done)
    | refine exists_push _ _ ?_)

theorem stack_le_batchVars (shape : Shape) (c : Commitment × StackLayout)
    (hc : c ∈ stackLayouts shape (c2ColumnsOf shape)) : c.2.vars ≤ batchVars shape := by
  unfold batchVars
  have key : ∀ (l : List (Commitment × StackLayout)) (a : Nat), a ≤ l.foldl (fun m x ↦ max m x.2.vars) a ∧
      ∀ x ∈ l, x.2.vars ≤ l.foldl (fun m x ↦ max m x.2.vars) a := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons y l ih =>
      intro a
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      obtain ⟨h1, h2⟩ := ih (max a y.2.vars)
      exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩
  exact (key _ 0).2 c hc

/-! ## The result's openings -/

theorem getLast?_eq_getD {l : List E} {n : Nat} (h : l.length = n + 1) : l.getLast? = some (l.getD n 0) := by
  rw [List.getLast?_eq_getElem?, h, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
  have : n < l.length := by omega
  simp [List.getElem?_eq_getElem this]

/-- **What the chain program's result opens** (`Pi1.Sound.Inst.OutFacts`). -/
theorem outFacts (shape : Shape) : Pi1.Sound.Inst.OutFacts shape := by
  intro pw done tl hd htl
  have hr : rounds shape = ([⟨true, shape.heights.length + 1, 3⟩] ++ flockRounds shape ++
      [⟨true, Spec.Pi1.kBits + 1, 4⟩, ⟨false, valuesCount, 3⟩]) ++ batchRounds (batchVars shape) := rfl
  rw [hr] at hd
  obtain ⟨dA, dB, rfl, hA, hB⟩ := Pi1.Ids.doneFits_append_split _ _ _ hd
  obtain ⟨d01, dCV, rfl, h01, hCV⟩ := Pi1.Ids.doneFits_append_split _ _ _ hA
  obtain ⟨d0, dF, rfl, h0, hF⟩ := Pi1.Ids.doneFits_append_split _ _ _ h01
  rcases d0 with _ | ⟨x0, _ | ⟨_, _⟩⟩ <;> simp only [DoneFits, Nat.reduceAdd, and_false] at h0
  rcases dCV with _ | ⟨xc, _ | ⟨xv, _ | ⟨_, _⟩⟩⟩ <;> simp only [DoneFits, Nat.reduceAdd, and_false] at hCV
  rcases tl with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at htl
  have hFl := hF.length_eq
  have hBl := hB.length_eq
  have hc2 : c2Round shape = 1 + dF.length := by rw [hFl]; rfl
  have hD : [x0] ++ dF ++ [xc, xv] ++ dB = ([x0] ++ dF) ++ (xc :: xv :: dB) := by simp
  have hP : ([x0] ++ dF).length = c2Round shape := by simp [hc2]; omega
  have hr0 : roundAt ([x0] ++ dF ++ [xc, xv] ++ dB) 0 = x0 := by simp [roundAt]
  have hr2 : roundAt ([x0] ++ dF ++ [xc, xv] ++ dB) (c2Round shape) = xc := by
    rw [hD, ← hP, roundAt, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]; rfl
  have hdr : ([x0] ++ dF ++ [xc, xv] ++ dB).drop (c2Round shape + 2) = dB := by
    rw [hD, ← hP, drop_length_add]; rfl
  have hrs : ((dB.map finalE.valsChalOf).length = (batchVars shape) / 2 + (batchVars shape) % 2) := by
    rw [List.length_map, hBl]; unfold batchRounds; split_ifs with h <;> simp <;> omega
  simp only [prog, finalE, hr0, hr2, hdr, heapRelationsE_snd, List.toList_toArray]
  have hbv : batchVarsOf (stackLayouts shape (c2Columns shape.heap.h (chunks (constraintCount shape))
      (leafChunksOf shape))) = batchVars shape := rfl
  rw [filterMap_combine_get _ _ ?h1 ?h2 ?h3, batchEndE_fst, hbv]
  case h1 => exact combineE_isSome _ _ _ (exists_push_self _ _ (by simp [Relation.commitment, Column.commitment]))
  case h2 => exact combineE_isSome _ _ _ (exists_push _ _ (heapRelationsE_c2 _ _ _ _ _ _ _))
  case h3 => exact combineE_isSome _ _ _ (exists_push _ _ (heapRelationsE_mono _ _ _ _ _ _ _ (mainRelsE_setup _ _ _ _ _ _
    _ _ _)))
  simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil]
  have hlen : ∀ c, (sumcheckPairsE c 2 (batchVars shape) (dB.map finalE.valsChalOf)).1.length = batchVars shape :=
    fun c ↦ length_sumcheckPairsE c _ _ hrs
  have h1 := stack_le_batchVars shape (.c1, StackLayout.new (c1Columns shape)) (by simp [stackLayouts])
  have h2 := stack_le_batchVars shape (.c2, StackLayout.new (c2ColumnsOf shape)) (by simp [stackLayouts])
  have h3 := stack_le_batchVars shape (.setup, StackLayout.new (setupColumns shape)) (by simp [stackLayouts])
  obtain ⟨⟨hs0, hl0⟩, -⟩ := h0
  obtain ⟨⟨hsc, hlc⟩, -⟩ := hCV
  refine ⟨_, _, _, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [layoutOf, stackLayouts, List.length_take, hlen]
    simp only [BEq.rfl, List.find?_cons_of_pos, Option.map_some, Option.getD_some, c1Shape, inf_eq_left]; exact h1
  · simp only [layoutOf, stackLayouts, List.length_take, hlen]
    simp only [c2Vars, c2ColumnsOf] at h2 ⊢
    simp at h2 ⊢
    omega
  · simp only [layoutOf, stackLayouts, List.length_take, hlen]
    simp only [beq_iff_eq, reduceCtorEq, not_false_eq_true, List.find?_cons_of_neg, BEq.rfl, List.find?_cons_of_pos,
        Option.map_some, Option.getD_some, setupShape, inf_eq_left]; exact h3
  · simp only [Option.isSome_iff_exists] at hs0
    obtain ⟨a, ha⟩ := hs0
    simp [ha]
  · rw [getLast?_eq_getD hl0]
  · simp only [Option.isSome_iff_exists] at hsc
    obtain ⟨a, ha⟩ := hsc
    simp [ha]
  · rw [getLast?_eq_getD hlc]

end Pi1.Sound.Code

end

/-- info: 'Pi1.Sound.Code.outFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.outFacts
