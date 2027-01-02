module

public import Pi1.Proof.HonestSpecTablesSecond
public import Pi1.Proof.HonestSpecWeightsScatter
public import Pi1.Proof.Parts.Bus

/-!
# The Spec prover's bus against the model's

A point's weights are `eq` at its coordinates (`pointWeights_spec`), so a read's value and a form's value are the
model's at the stacks as values of `E` (`readValue_spec`, `formValue_spec`). The Spec prover scatters the combined
form's weights to the words of the stacks (`Prover.formTables`), and the model gathers them for each word
(`formWeight`). The two are the same on each word of each stack (`formTables_getD`).
-/

@[expose] public section

namespace Pi1.Proof.Honest

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Finset Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- `eq` reads only the low bits of the index. -/
theorem eqAt_mod (r : List E) (i : ℕ) : eqAt r (i % 2 ^ r.length) = eqAt r i := by
  rw [eqAt_eq_prod, eqAt_eq_prod]
  refine prod_congr rfl fun k hk ↦ ?_
  rw [Nat.testBit_mod_two_pow, decide_eq_true (mem_range.mp hk), Bool.true_and]

theorem pointWeights_spec (p : Point E) : Prover.pointWeights p = pointWeight p := by
  funext i
  cases p with
  | eq p =>
    simp only [Prover.pointWeights, pointWeight]
    rw [size_eqKernel, eqKernel_getD p (Nat.mod_lt _ (by positivity)), eqAt_mod]
  | sum => rfl

theorem readValue_spec (b : Bus E) (S : ℕ → Array K) (j : ℕ) :
    Prover.readValue b S j = readValue b (arrayStacks S) j := by
  simp only [Prover.readValue, readValue, foldl_add_range, zero_add, scale_eq, pointWeights_spec, arrayStacks]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

theorem formValue_spec (b : Bus E) (S : ℕ → Array K) (form : Aff E) :
    Prover.formValue b S (Array.ofFn fun j : Fin b.reads.size ↦ Prover.readValue b S j) form =
      formValue b form (arrayStacks S) := by
  unfold Prover.formValue formValue
  refine congrArg (form.constant + ·) (congrArg List.sum (List.map_congr_left fun jk _ ↦ ?_))
  obtain ⟨j, k⟩ := jk
  dsimp only
  split_ifs with h
  · rw [Array.getElem_ofFn, readValue_spec]
  · rw [readValue_spec]

/-! ## The combined form's weights -/

theorem modify_arrayOf {α : Type} (n : ℕ) (F : ℕ → α) (p : ℕ) (f : α → α) :
    (arrayOf n F).modify p f = arrayOf n fun i ↦ if i = p then f (F i) else F i := by
  refine Array.ext (by simp only [arrayOf, Array.size_modify, Array.size_ofFn]) fun i h₁ h₂ ↦ ?_
  simp only [arrayOf, Array.getElem_modify, Array.getElem_ofFn]
  by_cases h : p = i
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm]

/-- `Σ_(i < M) [x = o + i] f(i)` picks the term of `x − o`. -/
theorem sum_shift (M o x : ℕ) (f : ℕ → E) :
    ∑ i ∈ range M, (if x = o + i then f i else 0) = if o ≤ x ∧ x < o + M then f (x - o) else 0 := by
  split_ifs with h
  · rw [sum_eq_single (x - o) (fun i _ hi ↦ ite_eq_right fun hx ↦ absurd (by omega) hi)
      fun hx ↦ absurd (mem_range.mpr (by omega)) hx, ite_eq_left (by omega)]
  · exact sum_eq_zero fun i hi ↦ ite_eq_right fun hx ↦ absurd ⟨by omega, by have := mem_range.mp hi; omega⟩ h

/-- The scatter of a column's weights into its table. -/
theorem foldl_modify (n M o : ℕ) (F : ℕ → E) (wt : ℕ → E) :
    (List.range M).foldl (fun table i ↦ table.modify (o + i) (· + wt i)) (arrayOf n F) =
      arrayOf n fun x ↦ F x + if o ≤ x ∧ x < o + M then wt (x - o) else 0 := by
  rw [foldl_scatter (arrayOf n) _ (fun i x ↦ if x = o + i then wt i else 0)]
  · congr 1
    funext x
    rw [Pi.add_apply, Finset.sum_apply, sum_shift]
  · intro a i
    rw [modify_arrayOf]
    congr 1
    funext x
    simp only [Pi.add_apply]
    split_ifs <;> simp

theorem foldl_scatter_list {α T : Type} (rep : (ℕ → ℕ → E) → T) (step : T → α → T) (δ : α → ℕ → ℕ → E)
    (h : ∀ F a, step (rep F) a = rep fun g x ↦ F g x + δ a g x) :
    ∀ (l : List α) (F : ℕ → ℕ → E), l.foldl step (rep F) = rep fun g x ↦ F g x + (l.map fun a ↦ δ a g x).sum
  | [], F => by simp
  | a :: l, F => by
    rw [List.foldl_cons, h, foldl_scatter_list rep step δ h l]
    simp only [List.map_cons, List.sum_cons, add_assoc]

theorem getD_map_pointWeights (b : Bus E) (p : ℕ) :
    (b.points.map Prover.pointWeights).getD p (fun _ ↦ 1) = pointWeight (b.points.getD p .sum) := by
  by_cases hp : p < b.points.size
  · simp [Array.getD_eq_getD_getElem?, hp, pointWeights_spec]
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_eq_none (show b.points.size ≤ p by omega), Option.map_none, Option.getD_none]
    rfl

/-- **The combined form's weights** on the words of each of the three stacks are the model's. -/
theorem formTables_getD (b : Bus E) (form : Aff E) (vars : ℕ → ℕ) {g : ℕ} (hg : g < 3) :
    ((Prover.formTables b form vars).getD g #[]).size = 2 ^ vars g ∧
      ∀ x < 2 ^ vars g, ((Prover.formTables b form vars).getD g #[]).getD x 0 = formWeight b form g x := by
  let rep (F : ℕ → ℕ → E) : Array (Array E) := arrayOf 3 fun g ↦ arrayOf (2 ^ vars g) (F g)
  have h0 : (Array.ofFn fun g : Fin 3 ↦ Array.replicate (2 ^ vars g) (0 : E)) = rep fun _ _ ↦ 0 := by
    simp only [rep, replicate_eq]
    rfl
  dsimp only [Prover.formTables]
  rw [h0, foldl_scatter_list rep _ fun jk g x ↦ if g = b.reads[jk.1]!.column.stack then
      if b.reads[jk.1]!.column.offset ≤ x ∧ x < b.reads[jk.1]!.column.offset + 2 ^ b.reads[jk.1]!.column.vars then
        jk.2 * pointWeight (b.points.getD b.reads[jk.1]!.point .sum) (x - b.reads[jk.1]!.column.offset) else 0
    else 0]
  · simp only [rep, arrayOf_getD _ _ hg]
    refine ⟨by simp only [arrayOf, Array.size_ofFn], fun x hx ↦ ?_⟩
    rw [arrayOf_getD _ _ hx, zero_add, formWeight]
    refine congrArg List.sum (List.map_congr_left fun jk _ ↦ ?_)
    obtain ⟨j, k⟩ := jk
    dsimp only
    by_cases hs : g = b.reads[j]!.column.stack
    · simp only [hs, ↓reduceIte, true_and]
    · simp only [hs, ↓reduceIte, show ¬b.reads[j]!.column.stack = g from fun h ↦ hs h.symm, false_and]
  · intro F jk
    obtain ⟨j, k⟩ := jk
    simp only [rep, modify_arrayOf]
    congr 1
    funext g'
    split_ifs with hg'
    · rw [hg', getD_map_pointWeights, foldl_modify]
    · simp only [add_zero]

end Pi1.Proof.Honest

end
