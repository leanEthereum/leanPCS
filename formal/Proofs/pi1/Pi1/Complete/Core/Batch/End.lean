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

/-- **A claim's term in the batch's terminal** (`batchStepE`): `λ^k` times its weight at `r` (cache base `10000 k`),
its extension's factors and its value. -/
def endTerm (r : List E) (x : (Commitment × Combined E) × E) (k : ℕ) : E :=
  lambda ^ k * weightAtE x.1.2 (layoutOf layouts x.1.1) r (10000 * k) ringMap *
    extOf (layoutOf layouts x.1.1).vars (batchVarsOf layouts) r * x.2

/-- **`batchEndE`'s fold**, from index `j`: the terms summed, `λ^(j + length)`, the openings pushed. -/
theorem foldl_batchStepE (r : List E) : ∀ (l : List ((Commitment × Combined E) × E)) (j : ℕ) (s : E)
    (O : Array (Commitment × List E × E)),
    (l.zipIdx j).foldl (batchStepE layouts ringMap lambda r) (s, lambda ^ j, O) =
      (s + ∑ i ∈ range l.length, endTerm layouts ringMap lambda r (l.getD i default) (j + i),
        lambda ^ (j + l.length),
        O ++ (l.map fun x ↦ (x.1.1, r.take (layoutOf layouts x.1.1).vars, x.2)).toArray)
  | [], j, s, O => by simp
  | x :: l, j, s, O => by
    rw [List.zipIdx_cons, List.foldl_cons]
    have hstep : batchStepE layouts ringMap lambda r (s, lambda ^ j, O) (x, j) =
        (s + endTerm layouts ringMap lambda r x j, lambda ^ (j + 1),
          O.push (x.1.1, r.take (layoutOf layouts x.1.1).vars, x.2)) := by
      unfold batchStepE endTerm
      simp only [pow_succ]
      rfl
    rw [hstep, foldl_batchStepE r l (j + 1)]
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, add_zero,
      List.map_cons]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [show j + 1 + i = j + (i + 1) by omega]]
      ring
    · simp only; rw [show j + 1 + l.length = j + (l.length + 1) by omega]
    · simp

theorem extOf_self (n : ℕ) (r : List E) : extOf n n r = 1 := by simp [extOf]

/-- **A value at the stack's own variables** is its multilinear extension there. -/
theorem fold_take_eq_mle (a : Array K) (n V : ℕ) (h : a.size = 2 ^ n) (r : List E) (hn : n ≤ V)
    (hr : r.length = V) :
    foldAll (stE (Pi1.Piop.stk (wordsOf a n h)) n) (r.take n) 0 =
      LeanVM.Protocol.Verifier.multilinearEval (a.toList.map ofK) (r.take n) := by
  have := stackFold (wordsOf a n h) n (r.take n) le_rfl (by simp; omega)
  refine this.trans ?_
  show extOf n n (r.take n) * LeanVM.Protocol.Verifier.multilinearEval (a.toList.map ofK) ((r.take n).take n) = _
  rw [extOf_self, one_mul, List.take_take, min_self]

/-- **The batch's end on the honest proof**: its terminal is zero, its openings the commitments at the point cut to
their stacks' variables with the values, each its stack's multilinear extension there. -/
theorem batchEnd_honest (r values : List E) (hr : r.length = batchVarsOf layouts)
    (hvl : values.length = combined.length)
    (hsize : ∀ x ∈ combined, (stk x.1).size = 2 ^ (layoutOf layouts x.1).vars)
    (hvals : ∀ k (hk : k < combined.length), values.getD k 0 = foldAll ((prodOf combined layouts ringMap lambda stk).B k)
      (r.take (layoutOf layouts (combined.get ⟨k, hk⟩).1).vars) 0)
    (hV : batchVarsOf layouts ≤ 64) (hL : ∀ x ∈ combined, LimbsSmall (layoutOf layouts x.1))
    (hS : ∀ x ∈ combined, SlotsShortIn x.2 (layoutOf layouts x.1))
    (hW : WeightsOnCube combined layouts ringMap lambda stk) :
    (batchEndE combined layouts ringMap lambda r ((prodOf combined layouts ringMap lambda stk).T r) values).2 = 0 ∧
    (batchEndE combined layouts ringMap lambda r ((prodOf combined layouts ringMap lambda stk).T r) values).1 =
      (combined.zip values).map (fun x ↦ (x.1.1, r.take (layoutOf layouts x.1.1).vars, x.2)) ∧
    ∀ k (hk : k < combined.length), values.getD k 0 =
      LeanVM.Protocol.Verifier.multilinearEval ((stk (combined.get ⟨k, hk⟩).1).toList.map ofK)
        (r.take (layoutOf layouts (combined.get ⟨k, hk⟩).1).vars) := by
  set P := prodOf combined layouts ringMap lambda stk
  have hval : ∀ k (hk : k < combined.length), values.getD k 0 =
      LeanVM.Protocol.Verifier.multilinearEval ((stk (combined.get ⟨k, hk⟩).1).toList.map ofK)
        (r.take (layoutOf layouts (combined.get ⟨k, hk⟩).1).vars) := fun k hk ↦ by
    rw [hvals k hk, B_eq_stE combined layouts ringMap lambda stk hsize k hk,
      fold_take_eq_mle _ _ _ _ r (layoutOf_le layouts _) hr]
  have hzip : (combined.zip values).length = combined.length := by simp [hvl]
  unfold batchEndE
  rw [show ((0 : E), (1 : E), (#[] : Array (Commitment × List E × E))) = (0, lambda ^ 0, #[]) by simp,
    foldl_batchStepE layouts ringMap lambda r (combined.zip values) 0 0 #[]]
  refine ⟨?_, by simp, hval⟩
  dsimp only
  rw [P.T_full r hr, hzip, zero_add]
  have hP : P.n = combined.length := rfl
  rw [hP, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  set x := combined.get ⟨k, hk'⟩
  have hx : (combined.zip values).getD k default = (x, values.getD k 0) := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_zip, List.getD_eq_getElem _ _ (by omega)]
    rfl
  have hA : foldAll (P.A k) r 0 = weightAtE x.2 (layoutOf layouts x.1) r (10000 * k) ringMap := by
    rw [foldAll_congr0 _ (fun u ↦ weightAtE x.2 (layoutOf layouts x.1) (bitsE u (batchVarsOf layouts)) 0 ringMap) r
      (fun u hu ↦ hW k hk' u (by rw [← hr]; exact hu)),
      mle_weightAt _ hV x.2 _ (hL x (List.get_mem _ _)) ringMap (hS x (List.get_mem _ _)) r hr,
      weightBase_of_linear weightAtLinear x.2 _ r (10000 * k) ringMap (by omega) (hL x (List.get_mem _ _))]
  have hB : foldAll (P.B k) r 0 = extOf (layoutOf layouts x.1).vars (batchVarsOf layouts) r * values.getD k 0 := by
    rw [hval k hk', B_eq_stE combined layouts ringMap lambda stk hsize k hk']
    exact stackFold _ _ r (layoutOf_le layouts _) hr
  have hc : P.coef k = lambda ^ k := rfl
  rw [hx, hA, hB, hc]
  unfold endTerm
  simp only [zero_add]
  linear_combination (lambda ^ k * weightAtE x.2 (layoutOf layouts x.1) r (10000 * k) ringMap *
    extOf (layoutOf layouts x.1).vars (batchVarsOf layouts) r * values.getD k 0) * Base.two_eq_zero_E

end Batch

end Pi1.Complete

end

/-- info: 'Pi1.Complete.batchEnd_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.batchEnd_honest
