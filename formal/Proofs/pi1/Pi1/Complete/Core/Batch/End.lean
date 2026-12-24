-- New here: the batch's terminal on the honest proof, and its openings.
module

public import Pi1.Complete.Core.Batch.Prove
public import Pi1.Ids.WMle
public import Pi1.Ids.Proved

/-!
# The batch's end on the honest proof

At the prover's point `r` (every variable) with the sumcheck's claim `P.T r` and the prover's values (each stack's
fold at its own variables), **`batchEnd_honest`**: the batch's terminal (`batchEndE`'s value required zero) is zero and
its openings are the commitments at `r` cut to their stacks' variables, each with its stack's multilinear extension
there (`multilinearEval`, what `openingWith` proves). Given that each weight table is the claim's weight on the cube
(`weightAtE` at the cube's points, `WeightsOnCube`), that weight is multilinear (`Pi1.Ids.mle_weightAt`: at most `64`
variables, every limb's variables below `2^62`, every `q_flock` slot's point at most `q_flock`'s variables), and the
cache's base id is not read (`Pi1.Ids.weightBase_of_linear Pi1.Ids.weightAtLinear`).
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound UniStatement Finset Pi1.Sound.Code Pi1.Ids

section Batch

variable (combined : List (Commitment × Combined E)) (layouts : List (Commitment × StackLayout))
  (ringMap : List E) (lambda : E) (stk : Commitment → Array K)

/-- **Each claim's weight table is its weight on the cube** (`weightAtE` at the cube's points). -/
def WeightsOnCube : Prop :=
  ∀ k (hk : k < combined.length), ∀ u < 2 ^ batchVarsOf layouts,
    (prodOf combined layouts ringMap lambda stk).A k u =
      weightAtE (combined.get ⟨k, hk⟩).2 (layoutOf layouts (combined.get ⟨k, hk⟩).1)
        (bitsE u (batchVarsOf layouts)) 0 ringMap

/-- **A claim's `q_flock` slots' points are short** in its stack. -/
def SlotsShortIn (claim : Combined E) (L : StackLayout) : Prop :=
  ∀ tm ∈ claim.terms, ∀ j, tm.1 = .qflockSlot j → (claim.points.getD tm.2.1 []).length ≤ lv L .qflock

/-- A stack's words as `Words`. -/
def wordsOf (a : Array K) (n : ℕ) (h : a.size = 2 ^ n) : Pi1.Sound.Chain.Words := ⟨n, ⟨a, h⟩⟩

/-- **A zero-extended table of words** is `stE` of them. -/
theorem extendTo_getD (V : ℕ) (a : Array K) (n : ℕ) (h : a.size = 2 ^ n) (u : ℕ) :
    (extendTo V (a.map ofK)).getD u 0 = stE (Pi1.Piop.stk (wordsOf a n h)) n u := by
  simp only [extendTo, stE, Pi1.Piop.stk, wordsOf, Array.getD_eq_getD_getElem?]
  by_cases hu : u < 2 ^ n
  · rw [Array.getElem?_append_left (by simp [h, hu])]
    simp [hu, Array.getElem?_eq_getElem (show u < a.size by omega)]
  · simp only [hu, ↓reduceIte]
    rw [Array.getElem?_append_right (by simp [h]; omega)]
    simp only [Array.size_map, h, Array.getElem?_replicate]
    split_ifs <;> rfl

/-- **A stack's table is its words zero-extended.** -/
theorem B_eq_stE (hsize : ∀ x ∈ combined, (stk x.1).size = 2 ^ (layoutOf layouts x.1).vars) (k : ℕ)
    (hk : k < combined.length) :
    (prodOf combined layouts ringMap lambda stk).B k =
      stE (Pi1.Piop.stk (wordsOf (stk (combined.get ⟨k, hk⟩).1) _ (hsize _ (List.get_mem _ _))))
        (layoutOf layouts (combined.get ⟨k, hk⟩).1).vars := by
  funext u
  simp only [prodOf, tables0]
  rw [getD_toArray_map _ _ _ _ hk, extendTo_getD]

end Batch

end Pi1.Complete

end
