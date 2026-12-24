-- New here: a row's padded tuples are the polynomials' values on it.
module

public import Pi1.Complete.Core.Trace.Bus.Forms

/-!
# A row's tuples, evaluated

On a row of its table's width, a table's padded tuples (`rowTuples`) are `rawSide`'s polynomials evaluated at the
row's columns (`rowTuples_push`, `rowTuples_pull`): a form's value is its normal form's (`KeccakVmProofs.Tables`'
`evaluate_eq`), and the normal forms are `rawSide`'s (`Forms.lean`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core
open KeccakVmProofs.Tables (SP spEval spNorm tupSP formSP rowE CoeffsInK specTable specSide sideForms)

/-- A form at a row whose columns past `n` are zero is its evaluation on the row's first `n` columns. -/
theorem formAt_eq_evaluate (f : Form) (n : ℕ) (R : ℕ → K) (hR : ∀ i, n ≤ i → R i = 0) :
    formAt f (fun c ↦ ofK (R c)) = f.evaluate (rowE n R) := by
  have h : (fun c ↦ ofK (R c)) = fun i ↦ (rowE n R).getD i 0 := by
    funext i
    rw [KeccakVmProofs.Tables.getD_rowE]
    split_ifs with hi
    · rfl
    · rw [hR i (by omega), ofK_zero]
  rw [h]
  rfl

/-- **A padded tuple of forms** at a row: its normal forms' values. -/
theorem pad16_tupleAt (tup : List Form) (n : ℕ) (R : ℕ → K) (hR : ∀ i, n ≤ i → R i = 0)
    (hK : ∀ f ∈ tup, CoeffsInK f) :
    pad16 (tupleAt tup fun c ↦ ofK (R c)) = (tupSP n tup).map fun p ↦ ofK (spEval R (spNorm p)) := by
  unfold pad16 tupSP
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply, KeccakVmProofs.Tables.spEval_spNorm]
  have hf : ∀ f, f = tup.getD s default → (tupleAt tup fun c ↦ ofK (R c)).getD s 0 = formAt f fun c ↦ ofK (R c) := by
    intro f hf
    subst hf
    unfold tupleAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases tup[s]? <;> rfl
  rw [hf _ rfl, formAt_eq_evaluate _ n R hR, KeccakVmProofs.Tables.evaluate_eq]
  rw [List.getD_eq_getElem?_getD]
  cases ht : tup[s]? with
  | none => intro mc hmc; cases hmc
  | some f => exact hK f (List.mem_of_getElem? ht)

/-- The normal forms of table `j`'s side, by `Bool`. -/
theorem specSide_eq : ∀ (j : Fin 6) (push : Bool),
    specSide j (if push then .push else .pull) = (rawSide j push).map (·.map spNorm)
  | ⟨0, _⟩, true => side_eq_0.1
  | ⟨0, _⟩, false => side_eq_0.2
  | ⟨1, _⟩, true => side_eq_1.1
  | ⟨1, _⟩, false => side_eq_1.2
  | ⟨2, _⟩, true => side_eq_2.1
  | ⟨2, _⟩, false => side_eq_2.2
  | ⟨3, _⟩, true => side_eq_3.1
  | ⟨3, _⟩, false => side_eq_3.2
  | ⟨4, _⟩, true => side_eq_4.1
  | ⟨4, _⟩, false => side_eq_4.2
  | ⟨5, _⟩, true => side_eq_5.1
  | ⟨5, _⟩, false => side_eq_5.2
  | ⟨_ + 6, h⟩, _ => absurd h (by omega)

/-- **A row's padded tuples** of table `j` on a row of the table's width: `rawSide`'s polynomials at the row. -/
theorem rowTuples_eq (j : Fin 6) (push : Bool) (row : Array K) (hw : row.size = (tables.getD j default).width) :
    rowTuples j (if push then (·.push) else (·.pull)) row =
      (rawSide j push).map (·.map fun p ↦ ofK (spEval (fun c ↦ row.getD c 0) p)) := by
  have hR : ∀ i, (tables.getD j default).width ≤ i → row.getD i 0 = 0 := by
    intro i hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    rfl
  have hK : ∀ tup ∈ (tables.getD j default).flushes.push ++ (tables.getD j default).flushes.pull,
      ∀ f ∈ tup, CoeffsInK f := KeccakVmProofs.Tables.coeffs_inK j
  have hs := specSide_eq j push
  unfold specSide sideForms at hs
  have hs' := congrArg (List.map (·.map fun p ↦ ofK (spEval (fun c ↦ row.getD c 0) p))) hs
  simp only [List.map_map] at hs'
  unfold rowTuples
  cases push
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs' ⊢
    rw [show (rawSide j false).map (·.map fun p ↦ ofK (spEval (fun c ↦ row.getD c 0) p)) =
      (rawSide j false).map ((·.map fun p ↦ ofK (spEval (fun c ↦ row.getD c 0) p)) ∘ (·.map spNorm)) by
      apply List.map_congr_left; intro x _
      simp [KeccakVmProofs.Tables.spEval_spNorm]]
    rw [← hs']
    apply List.map_congr_left
    intro tup htup
    simp only [Function.comp_apply, List.map_map]
    rw [pad16_tupleAt tup _ _ hR (hK tup (List.mem_append_right _ htup))]
    rfl
  · simp only [↓reduceIte] at hs' ⊢
    rw [show (rawSide j true).map (·.map fun p ↦ ofK (spEval (fun c ↦ row.getD c 0) p)) =
      (rawSide j true).map ((·.map fun p ↦ ofK (spEval (fun c ↦ row.getD c 0) p)) ∘ (·.map spNorm)) by
      apply List.map_congr_left; intro x _
      simp [KeccakVmProofs.Tables.spEval_spNorm]]
    rw [← hs']
    apply List.map_congr_left
    intro tup htup
    simp only [Function.comp_apply, List.map_map]
    rw [pad16_tupleAt tup _ _ hR (hK tup (List.mem_append_left _ htup))]
    rfl

end Pi1.Complete.Core.Trace.Bus

end
