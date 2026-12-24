-- New here: the prover's batch tables as the folds of a sum of products (`UniSound.ProdSum`).
module

public import Pi1.Complete.Core.Batch.Pair

/-!
# The batch's tables along its rounds

The prover's batch (`Spec.Pi1.Prover.batchRounds`) keeps each claim's weight and stack table, bound at the point so
far (`BatchTables`). **`TabsAt P r t`**: they are the folds at `r` (`UniSound.foldAll`) of the sum of products `P`
(`UniSound.ProdSum`: the tables at the start, `λ^k` their coefficients), each stack's value its fold at its own
variables once they are bound.

* **`TabsAt.fold`**: binding one more variable keeps it (`BatchTables.fold`).
* **`roundG_form`**: a pair round's coefficients (the prover's sum over the claims of `pairCoefficients`) are the
  form of `P.T` two variables later: `pairPolynomial`'s value at `x` is `P.T (r ++ pair_point(x))`
  (`pairPolynomial_roundG`).
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound UniStatement Finset

/-- **The tables at the point `r`**: the folds of `P`'s tables, each stack's value taken at its own variables. -/
structure TabsAt (P : ProdSum) (r : List E) (t : Spec.Pi1.Prover.BatchTables) : Prop where
  len : r.length ≤ P.vars
  nw : t.weights.size = P.n
  ns : t.stacks.size = P.n
  nvars : t.vars.size = P.n
  nvalues : t.values.size = P.n
  sizeW : ∀ k < P.n, (t.weights.getD k #[]).size = 2 ^ (P.vars - r.length)
  sizeS : ∀ k < P.n, (t.stacks.getD k #[]).size = 2 ^ (P.vars - r.length)
  getW : ∀ k < P.n, ∀ i < 2 ^ (P.vars - r.length), (t.weights.getD k #[]).getD i 0 = foldAll (P.A k) r i
  getS : ∀ k < P.n, ∀ i < 2 ^ (P.vars - r.length), (t.stacks.getD k #[]).getD i 0 = foldAll (P.B k) r i
  vals : ∀ k < P.n, 0 < t.vars.getD k 0 → t.vars.getD k 0 ≤ r.length →
    t.values.getD k 0 = foldAll (P.B k) (r.take (t.vars.getD k 0)) 0

theorem getD_map_arr {α β : Type} (a : Array α) (f : α → β) (k : ℕ) (d : α) (hk : k < a.size) :
    (a.map f).getD k (f d) = f (a.getD k d) := by
  simp [Array.getD_eq_getD_getElem?, hk]

theorem getD_ofFn_E {n : ℕ} (f : Fin n → E) (i : ℕ) (hi : i < n) :
    (Array.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  simp [Array.getD_eq_getD_getElem?, hi]

/-- **A table of `2^(m+1)` words bound at its low variable.** -/
theorem foldLow_spec (t : Array E) (m : ℕ) (ht : t.size = 2 ^ (m + 1)) (x : E) :
    (Spec.Pi1.Prover.foldLow t x).size = 2 ^ m ∧
      ∀ i < 2 ^ m, (Spec.Pi1.Prover.foldLow t x).getD i 0 = foldT (fun j ↦ t.getD j 0) x i := by
  have h1 : t.size ≠ 1 := by rw [ht, pow_succ]; have := Nat.one_le_two_pow (n := m); omega
  have h2 : t.size / 2 = 2 ^ m := by rw [ht, pow_succ]; omega
  unfold Spec.Pi1.Prover.foldLow
  simp only [h1, ↓reduceIte]
  refine ⟨by simp [h2], fun i hi ↦ ?_⟩
  rw [getD_ofFn_E _ i (by omega)]
  rfl

theorem map_getD_arr (a : Array (Array E)) (f : Array E → Array E) (k : ℕ) (hk : k < a.size) :
    (a.map f).getD k #[] = f (a.getD k #[]) := by
  simp [Array.getD_eq_getD_getElem?, hk]

theorem take_append_one (r : List E) (x : E) : (r ++ [x]).take (r.length + 1) = r ++ [x] :=
  List.take_of_length_le (by simp)

/-- **Binding one more variable keeps the tables the folds.** -/
theorem TabsAt.fold {P : ProdSum} {r : List E} {t : Spec.Pi1.Prover.BatchTables} (h : TabsAt P r t)
    (hr : r.length < P.vars) (x : E) : TabsAt P (r ++ [x]) (t.fold x r.length) := by
  obtain ⟨m, hm⟩ : ∃ m, P.vars - r.length = m + 1 := ⟨P.vars - r.length - 1, by omega⟩
  have hm' : P.vars - (r ++ [x]).length = m := by simp; omega
  have hp : 2 ^ (P.vars - r.length) = 2 * 2 ^ m := by rw [hm, pow_succ]; ring
  have hW : ∀ k < P.n, (t.weights.getD k #[]).size = 2 ^ (m + 1) := fun k hk ↦ by rw [← hm]; exact h.sizeW k hk
  have hS : ∀ k < P.n, (t.stacks.getD k #[]).size = 2 ^ (m + 1) := fun k hk ↦ by rw [← hm]; exact h.sizeS k hk
  have fW := fun k (hk : k < P.n) ↦ foldLow_spec _ m (hW k hk) x
  have fS := fun k (hk : k < P.n) ↦ foldLow_spec _ m (hS k hk) x
  have gS : ∀ k (hk : k < P.n), (((t.stacks.map (Spec.Pi1.Prover.foldLow · x)).getD k #[])) =
      Spec.Pi1.Prover.foldLow (t.stacks.getD k #[]) x := fun k hk ↦ map_getD_arr _ _ k (by rw [h.ns]; exact hk)
  have gW : ∀ k (hk : k < P.n), (((t.weights.map (Spec.Pi1.Prover.foldLow · x)).getD k #[])) =
      Spec.Pi1.Prover.foldLow (t.weights.getD k #[]) x := fun k hk ↦ map_getD_arr _ _ k (by rw [h.nw]; exact hk)
  refine ⟨by simp; omega, by simp [Spec.Pi1.Prover.BatchTables.fold, h.nw],
    by simp [Spec.Pi1.Prover.BatchTables.fold, h.ns], by simp [Spec.Pi1.Prover.BatchTables.fold, h.nvars],
    by simp [Spec.Pi1.Prover.BatchTables.fold, h.nvalues], fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk i hi ↦ ?_,
    fun k hk i hi ↦ ?_, fun k hk hv0 hv ↦ ?_⟩
  · simp only [Spec.Pi1.Prover.BatchTables.fold, gW k hk, hm']; exact (fW k hk).1
  · simp only [Spec.Pi1.Prover.BatchTables.fold, gS k hk, hm']; exact (fS k hk).1
  · rw [hm'] at hi
    simp only [Spec.Pi1.Prover.BatchTables.fold, gW k hk, (fW k hk).2 i hi, foldAll_append]
    simp only [foldT]
    rw [h.getW k hk (2 * i) (by omega), h.getW k hk (2 * i + 1) (by omega)]
  · rw [hm'] at hi
    simp only [Spec.Pi1.Prover.BatchTables.fold, gS k hk, (fS k hk).2 i hi, foldAll_append]
    simp only [foldT]
    rw [h.getS k hk (2 * i) (by omega), h.getS k hk (2 * i + 1) (by omega)]
  · simp only [Spec.Pi1.Prover.BatchTables.fold] at hv0 hv ⊢
    rw [getD_ofFn_E _ k (by rw [h.nvalues]; exact hk)]
    simp only [List.length_append, List.length_singleton] at hv
    by_cases he : r.length + 1 = t.vars.getD k 0
    · simp only [he, ↓reduceIte]
      rw [gS k hk, ← he, take_append_one, Array.getD_eq_getD_getElem?]
      have := (fS k hk).2 0 (Nat.two_pow_pos m)
      rw [Array.getD_eq_getD_getElem?] at this
      rw [this, foldAll_append]
      simp only [foldT]
      have h2 := Nat.two_pow_pos m
      rw [h.getS k hk 0 (by omega), h.getS k hk 1 (by omega)]
    · simp only [he, ↓reduceIte]
      rw [h.vals k hk hv0 (by omega), List.take_append_of_le_length (by omega)]

/-! ## A pair round's coefficients -/

/-- **A pair round's coefficients** (`batchRounds`): each claim's `pairCoefficients`, weighted by its scale. -/
def roundG (scales : List E) (t : Spec.Pi1.Prover.BatchTables) : Array E :=
  (List.range t.stacks.size).foldl (fun g k ↦
    let gk := Spec.Pi1.Prover.pairCoefficients (t.weights.getD k #[]) (t.stacks.getD k #[])
    Array.ofFn (n := 9) fun i ↦ g.getD i.val 0 + scales.getD k 0 * gk.getD i.val 0) (Array.replicate 9 0)

theorem pairForm_ofFn_add (g h : Array E) (s u0 u1 : E) :
    pairForm (Array.ofFn (n := 9) fun i ↦ g.getD i.val 0 + s * h.getD i.val 0) u0 u1 =
      pairForm g u0 u1 + s * pairForm h u0 u1 := by
  unfold pairForm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rw [getD_ofFn_E _ _ (by omega)]
  ring

theorem pairForm_replicate (u0 u1 : E) : pairForm (Array.replicate 9 0) u0 u1 = 0 := by
  unfold pairForm
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  simp [Array.getD_eq_getD_getElem?, show 3 * i + j < 9 by omega]

/-- **The round's form** is the scales' combination of each claim's. -/
theorem pairForm_roundG (scales : List E) (t : Spec.Pi1.Prover.BatchTables) (u0 u1 : E) :
    pairForm (roundG scales t) u0 u1 = ∑ k ∈ range t.stacks.size, scales.getD k 0 *
      pairForm (Spec.Pi1.Prover.pairCoefficients (t.weights.getD k #[]) (t.stacks.getD k #[])) u0 u1 := by
  unfold roundG
  induction t.stacks.size with
  | zero => simp [pairForm_replicate]
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pairForm_ofFn_add, ih,
      Finset.sum_range_succ]

/-- **A claim's pair coefficients**: the form is the sum over the quadruples of the tables' forms' products. -/
theorem pairForm_pairCoefficients (w c : Array E) (u0 u1 : E) :
    pairForm (Spec.Pi1.Prover.pairCoefficients w c) u0 u1 =
      ∑ q ∈ range (w.size / 4), quadForm (fun i ↦ w.getD i 0) q u0 u1 * quadForm (fun i ↦ c.getD i 0) q u0 u1 := by
  rw [pairCoefficients_eq]
  induction w.size / 4 with
  | zero => simp [pairForm_replicate]
  | succ n ih => rw [Nat.fold_succ, pairForm_pairStep, ih, Finset.sum_range_succ]

attribute [local irreducible] Spec.Pi1.cantorBeta1 UniStatement.cantorBeta1 in
/-- **A pair round's polynomial** (`pairPolynomial` of `roundG`) is `P.T` two variables later, at `pair_point(x)`,
the scales `P`'s coefficients. -/
theorem pairPolynomial_roundG {P : ProdSum} {r : List E} {t : Spec.Pi1.Prover.BatchTables} (h : TabsAt P r t)
    (hr : r.length + 2 ≤ P.vars) (scales : List E) (hs : ∀ k < P.n, scales.getD k 0 = P.coef k) (x : E) :
    Spec.Pi1.Prover.polyEvalE (Spec.Pi1.Prover.pairPolynomial (roundG scales t)) x =
      P.T (r ++ UniSound.pairPoint UniStatement.cantorBeta1 x) := by
  rw [pairPolynomial_eval, Ids.cantorBeta1_eq, pairForm_roundG, h.ns, ProdSum.T]
  simp only [ProdSum.length_append_pairPoint]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  rw [hs k hk', pairForm_pairCoefficients, h.sizeW k hk']
  obtain ⟨m, hm⟩ : ∃ m, P.vars - r.length = m + 2 := ⟨P.vars - r.length - 2, by omega⟩
  have hq : 2 ^ (P.vars - r.length) / 4 = 2 ^ (P.vars - (r.length + 2)) := by
    rw [hm, show P.vars - (r.length + 2) = m by omega, pow_add]; simp
  rw [hq]
  refine congrArg (P.coef k * ·) (Finset.sum_congr rfl fun q hq' ↦ ?_)
  have hq2 := Finset.mem_range.mp hq'
  have hp : 2 ^ (P.vars - r.length) = 4 * 2 ^ (P.vars - (r.length + 2)) := by
    rw [hm, show P.vars - (r.length + 2) = m by omega, pow_add]; ring
  rw [ProdSum.foldAll_append_pairPoint, ProdSum.foldAll_append_pairPoint, foldT_foldT, foldT_foldT]
  simp only [quadForm]
  rw [h.getW k hk' (4 * q) (by omega), h.getW k hk' (4 * q + 1) (by omega), h.getW k hk' (4 * q + 2) (by omega),
    h.getW k hk' (4 * q + 3) (by omega), h.getS k hk' (4 * q) (by omega), h.getS k hk' (4 * q + 1) (by omega),
    h.getS k hk' (4 * q + 2) (by omega), h.getS k hk' (4 * q + 3) (by omega)]

end Pi1.Complete

end

/-- info: 'Pi1.Complete.pairPolynomial_roundG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.pairPolynomial_roundG

/-- info: 'Pi1.Complete.TabsAt.fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.TabsAt.fold
