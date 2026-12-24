-- New here: fork D's `WeightsOnCube` and the batch's side conditions, on π1's layouts.
module

public import Pi1.Complete.Core.Batch.Weights.Layout

/-!
# The batch's weights on the cube, at π1's layouts

* **`weightsOnCube_of`**: `WeightsOnCube` (fork D's hypothesis of `batchEnd_honest`), when the batch has at most `64`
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

/-- **`TermGood` terms have short slots** (fork D's `SlotsShortIn`). -/
theorem slotsShortIn_of (claim : Combined E) (L : StackLayout) (hT : ∀ tm ∈ claim.terms, TermGood claim L tm) :
    SlotsShortIn claim L := by
  intro tm htm j hj
  obtain ⟨_, _, h, _⟩ := (hT tm htm).slot j hj
  exact h

end Batch

/-- A good layout of at most `64` variables has small limbs. -/
theorem limbsSmall_of_good (L : StackLayout) (hL : LayoutGood L) (hv : L.vars ≤ 64) : LimbsSmall L := by
  intro col x hx
  obtain ⟨-, -, h3⟩ := hL col x hx
  have h1 : 2 ^ x.2.1 ≤ 2 ^ L.vars := by omega
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
  calc x.2.1 ≤ 64 := by omega
    _ < 2 ^ 62 := by norm_num

/-- **Every stack of π1's layouts has at least `2^16` words.** -/
theorem vars_layoutsOf (S : Shape) (c : Commitment) :
    minVariables ≤ (Pi1.Complete.layoutOf (layoutsOf S) c).vars := by
  have h : ∀ cols : List (Column × ℕ × Bool), minVariables ≤ (StackLayout.new cols).vars := fun cols ↦ by
    rw [stackLayout_new_eq]
    exact le_max_right _ _
  cases c <;> exact h _

/-- **π1's layouts' limbs are small** where the batch has at most `64` variables. -/
theorem limbsSmall_layoutsOf (S : Shape) (hV : batchVarsOf (layoutsOf S) ≤ 64) (c : Commitment) :
    LimbsSmall (Pi1.Complete.layoutOf (layoutsOf S) c) :=
  limbsSmall_of_good _ (layoutGood_layoutOf _ (layoutGood_layoutsOf S) c)
    ((layoutOf_le (layoutsOf S) c).trans hV)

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

/-- info: 'Pi1.Complete.Weights.limbsSmall_layoutsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Weights.limbsSmall_layoutsOf

/-- info: 'Pi1.Complete.Weights.vars_layoutsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Weights.vars_layoutsOf

/-- info: 'Pi1.Complete.Weights.slotsShortIn_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms Pi1.Complete.Weights.slotsShortIn_of
