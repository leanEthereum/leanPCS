-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.PureEq
public import Pi1.Sound.Code.Sumcheck

/-!
# The values at `t`: a table's part reads a fixed number of values

`Spec.Pi1.tablePart` reads a fingerprint where `linearise` leaves terms in unsent columns; which columns it leaves
depends on which columns are sent, not on the values (`lineariseE_cols`: the columns `linearise` leaves are
`lineariseColsE`'s, a function of the tuple, the weights' number and the sent columns). So a table part reads
`tableReadsE t` values (`tablePart_eq`), whatever the stream.
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 Spec.KeccakVm LeanVM.Parameters

/-! ## The columns `linearise` leaves -/

/-- `linearise`'s `add` on the columns alone. -/
def addColE (cols : Array Nat) (column : Nat) : Array Nat :=
  match cols.findIdx? (· == column) with
  | some _ => cols
  | none => cols.push column

/-- One monomial's step of `linearise` on the columns alone (`sent` the sent columns). -/
def lineariseColStepE (sent : Array Bool) (cols : Array Nat) (mc : List Nat × E) : Array Nat :=
  if mc.2 = 0 then cols
  else
    match mc.1 with
    | [i] => if sent.getD i false then cols else addColE cols i
    | [i, j] => match sent.getD i false, sent.getD j false with
      | true, false => addColE cols j
      | false, true => addColE cols i
      | _, _ => cols
    | _ => cols

/-- **The columns `linearise(tuple, weights, sent)` leaves**, from the weights' number and the sent columns. -/
def lineariseColsE (tuple : List Form) (nw : Nat) (sent : Array Bool) : Array Nat :=
  (tuple.take nw).foldl (fun cols form ↦ form.terms.foldl (lineariseColStepE sent) cols) #[]

theorem findIdx?_map_fst (terms : Array (Nat × E)) (column : Nat) :
    (terms.map Prod.fst).findIdx? (· == column) = terms.findIdx? (·.1 == column) := by
  rw [Array.findIdx?_map]
  rfl

theorem map_fst_addTermE (terms : Array (Nat × E)) (column : Nat) (c : E) :
    (addTermE terms column c).map Prod.fst = addColE (terms.map Prod.fst) column := by
  unfold addTermE addColE
  rw [findIdx?_map_fst]
  split
  · rename_i i hi
    simp only [hi]
    have hlt : i < terms.size := (Array.findIdx?_eq_some_iff_getElem.mp hi).1
    have hcol : terms[i].1 = column := by
      have := (Array.findIdx?_eq_some_iff_getElem.mp hi).2.1
      simpa using this
    refine Array.ext (by simp) fun k h1 h2 ↦ ?_
    simp only [Array.getElem_map, Array.set!_eq_setIfInBounds]
    by_cases hk : i = k
    · subst hk; simp [hcol]
    · rw [Array.getElem_setIfInBounds_ne _ hk]
  · rename_i hi
    simp [hi]



theorem isSome_join (sent : Array (Option E)) (i : Nat) :
    (sent[i]?.join).isSome = (sent.map Option.isSome).getD i false := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases sent[i]? <;> rfl

theorem map_fst_zip_take {α β : Type} : ∀ (l₁ : List α) (l₂ : List β), (l₁.zip l₂).map Prod.fst = l₁.take l₂.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, b :: l₂ => by simp [map_fst_zip_take l₁ l₂]

theorem lineariseStepE_cols (sent : Array (Option E)) (weight : E) (acc : E × Array (Nat × E)) (mc : List Nat × E) :
    (lineariseStepE sent weight acc mc).2.map Prod.fst =
      lineariseColStepE (sent.map Option.isSome) (acc.2.map Prod.fst) mc := by
  obtain ⟨known, terms⟩ := acc
  obtain ⟨monomial, coefficient⟩ := mc
  by_cases hc : coefficient = 0
  · simp [lineariseStepE, lineariseColStepE, hc]
  · rcases monomial with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
    · simp [lineariseStepE, lineariseColStepE, hc]
    · simp only [lineariseStepE, lineariseColStepE, hc, ↓reduceIte, ← isSome_join]
      rcases sent[i]?.join with _ | a <;> simp [map_fst_addTermE]
    · simp only [lineariseStepE, lineariseColStepE, hc, ↓reduceIte, ← isSome_join]
      rcases sent[i]?.join with _ | a <;> rcases sent[j]?.join with _ | b <;> simp [map_fst_addTermE]
    · simp [lineariseStepE, lineariseColStepE, hc]

/-- **The columns `linearise` leaves do not depend on the values.** -/
theorem lineariseE_cols (tuple : List Form) (weights : List E) (sent : Array (Option E)) :
    (lineariseE tuple weights sent).2.map Prod.fst =
      (lineariseColsE tuple weights.length (sent.map Option.isSome)).toList := by
  have hform : ∀ (weight : E) (ts : List (List Nat × E)) (acc : E × Array (Nat × E)),
      (ts.foldl (lineariseStepE sent weight) acc).2.map Prod.fst =
        ts.foldl (lineariseColStepE (sent.map Option.isSome)) (acc.2.map Prod.fst) := by
    intro weight ts
    induction ts with
    | nil => intro acc; rfl
    | cons mc l ih => intro acc; rw [List.foldl_cons, List.foldl_cons, ih, lineariseStepE_cols]
  have hall : ∀ (l : List (Form × E)) (acc : E × Array (Nat × E)),
      (l.foldl (fun acc fw ↦ fw.1.terms.foldl (lineariseStepE sent fw.2) acc) acc).2.map Prod.fst =
        (l.map Prod.fst).foldl (fun cols form ↦ form.terms.foldl (lineariseColStepE (sent.map Option.isSome)) cols)
          (acc.2.map Prod.fst) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons fw l ih => intro acc; rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih, hform]
  unfold lineariseE lineariseColsE
  simp only [Array.toList_map.symm]
  rw [hall, map_fst_zip_take]
  simp


end Pi1.Sound.Code

end
