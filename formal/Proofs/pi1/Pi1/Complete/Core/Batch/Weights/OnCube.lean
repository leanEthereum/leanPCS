-- New here: `WeightsOnCube` and the batch's side conditions, on π1's layouts.
module

public import Pi1.Complete.Core.Batch.Weights.Layout

/-!
# The batch's weights on the cube, at π1's layouts

* **`weightsOnCube_of`**: `WeightsOnCube` (hypothesis of `batchEnd_honest`), when the batch has at most `64`
  variables, every layout's blocks are good (`LayoutGood`) and every combined claim's terms are read as written
  (`TermGood`);
* at π1's layouts at a shape (`layoutsOf S`): every layout is good (`layoutGood_layoutsOf`), every stack has at least
  `2^16` words (`vars_layoutsOf`), every layout's limbs are small (`limbsSmall_layoutsOf`), and a claim's `TermGood`
  terms have short slots (`slotsShortIn_of`);
* **`weightsOnCube_layoutsOf`**: at the two reference shapes, `WeightsOnCube` from the claims' `TermGood` alone.
-/

@[expose] public section

namespace Pi1.Complete.Weights

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Finset Pi1.Ids UniSound Pi1.Sound.Code

section Batch

variable (combined : List (Commitment × Combined E)) (layouts : List (Commitment × StackLayout))
  (ringMap : List E) (lambda : E) (stk : Commitment → Array K)

/-- **Each weight table is its claim's weight on the cube**, on good layouts, the claims' terms read as written. -/
theorem weightsOnCube_of (hV : batchVarsOf layouts ≤ 64) (hL : ∀ x ∈ layouts, LayoutGood x.2)
    (hT : ∀ x ∈ combined, ∀ tm ∈ x.2.terms, TermGood x.2 (Pi1.Complete.layoutOf layouts x.1) tm) :
    WeightsOnCube combined layouts ringMap lambda stk := by
  intro k hk u hu
  show ((tables0 combined layouts ringMap stk).weights.getD k #[]).getD u 0 = _
  simp only [tables0]
  rw [getD_toArray_map _ _ _ _ hk]
  exact weightTable_cube _ _ ringMap _ hV (layoutOf_le layouts _) (layoutGood_layoutOf layouts hL _)
    (hT _ (List.get_mem _ _)) u hu

end Batch

/-- Every deployed shape's batch has at most `64` variables. -/
theorem batchVars_shapes (S : Shape) (hS : S ∈ Security.Pi1.shapes) : batchVarsOf (layoutsOf S) ≤ 64 := by
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl
  · exact batchSmall_reference
  · exact batchSmall_bench8

/-- **The weights on the cube at the reference shapes**, the claims' terms read as written. -/
theorem weightsOnCube_layoutsOf (S : Shape) (hS : S ∈ Security.Pi1.shapes)
    (combined : List (Commitment × Combined E)) (ringMap : List E) (lambda : E) (stk : Commitment → Array K)
    (hT : ∀ x ∈ combined, ∀ tm ∈ x.2.terms, TermGood x.2 (Pi1.Complete.layoutOf (layoutsOf S) x.1) tm) :
    WeightsOnCube combined (layoutsOf S) ringMap lambda stk :=
  weightsOnCube_of combined (layoutsOf S) ringMap lambda stk (batchVars_shapes S hS) (layoutGood_layoutsOf S) hT

end Pi1.Complete.Weights

end

/-- info: 'Pi1.Complete.Weights.weightsOnCube_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Weights.weightsOnCube_of

/-- info: 'Pi1.Complete.Weights.weightsOnCube_layoutsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Weights.weightsOnCube_layoutsOf
