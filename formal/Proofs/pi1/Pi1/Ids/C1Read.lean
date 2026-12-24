-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsMain/Reading.lean (`c1LimbsK`, `c1AbsentK`, `setupLimbsK`) and
-- b928045d:formal/legacy/UniSound/UniSound/Ids/Leaves.lean (`fp_eq`), on `Spec.Pi1.c1Columns`, `setupColumns`
-- (`crates/leanvm/univariate/src/verifier.rs`, `c1_columns`, `setup_columns`).
module

public import Pi1.Ids.Layout1

@[expose] public section

/-!
# `C1`'s and the setup's columns at the points, and the fingerprint at `(c, β)`

* **`C1Single S`**: every column of `C1` the identities read (a table's columns below its width, its inverse, the
  memory's four, the bytecode's final counts) is listed once in `c1Columns S` (kernel, at both reference shapes); so
  each is one limb inside `C1` and **`c1P_eval`**: its polynomial at `ω_x` is `ofK` of `c1Val`. A table's columns
  past its width are absent (`c1P_absent`, every shape).
* **`suP_address_eval`**: the setup's address column at `ω_x` is `g^x`.
* **`fp_expand`**: the heap's fingerprint at `α = (c, c², c⁴, c⁸)` (`expandCh`) is `β + Σ_s eq(α, s) τ_s` with the
  verifier's weights (`weightsOf c`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Stack Pi1.Sound.Code Finset Polynomial

/-! ## `C1`'s columns listed once -/

/-- **`C1`'s columns the identities read are listed once.** -/
def C1Single (S : Shape) : Prop :=
  (∀ o < 6, ∀ i < (tables.getD o default).width,
    (c1Columns S).filter (fun x ↦ x.1 == Column.table o i) = [(.table o i, S.heights.getD o 0, false)]) ∧
  (∀ o < 6, (c1Columns S).filter (fun x ↦ x.1 == Column.inverse o) = [(.inverse o, S.heights.getD o 0, false)]) ∧
  (∀ k < 4, (c1Columns S).filter (fun x ↦ x.1 == Column.memory k) = [(.memory k, S.logMemory, false)]) ∧
  (c1Columns S).filter (fun x ↦ x.1 == Column.bytecodeFinal) = [(.bytecodeFinal, S.logBytecode, false)]

/-- `C1Single` as a boolean. -/
def c1SingleB (S : Shape) : Bool :=
  ((List.range 6).all fun o ↦ (List.range (tables.getD o default).width).all fun i ↦
    (c1Columns S).filter (fun x ↦ x.1 == Column.table o i) == [(.table o i, S.heights.getD o 0, false)]) &&
  ((List.range 6).all fun o ↦
    (c1Columns S).filter (fun x ↦ x.1 == Column.inverse o) == [(.inverse o, S.heights.getD o 0, false)]) &&
  ((List.range 4).all fun k ↦
    (c1Columns S).filter (fun x ↦ x.1 == Column.memory k) == [(.memory k, S.logMemory, false)]) &&
  ((c1Columns S).filter (fun x ↦ x.1 == Column.bytecodeFinal) == [(.bytecodeFinal, S.logBytecode, false)])

theorem c1Single_of_b {S : Shape} (h : c1SingleB S = true) : C1Single S := by
  simp only [c1SingleB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

set_option maxRecDepth 100000 in
theorem c1Single_reference : C1Single Data.reference := c1Single_of_b (by decide +kernel)

set_option maxRecDepth 100000 in
theorem c1Single_bench8 : C1Single Data.bench8 := c1Single_of_b (by decide +kernel)

theorem c1Single_of {S : Shape} (hs : S ∈ Security.Pi1.shapes) : C1Single S := by
  rcases Pi1.Sound.Inst.shape_cases hs with rfl | rfl
  · exact c1Single_reference
  · exact c1Single_bench8

/-- The shapes' heights and sizes are below `32`. -/
def SmallShape (S : Shape) : Prop :=
  (∀ o < 6, S.heights.getD o 0 ≤ 31) ∧ S.logMemory ≤ 31 ∧ S.logBytecode ≤ 27 ∧ S.constraintVars ≤ 28 ∧
    S.heap.h ≤ 32 ∧ 1 ≤ S.logMemory

theorem smallShape_of {S : Shape} (hs : S ∈ Security.Pi1.shapes) : SmallShape S := by
  rcases Pi1.Sound.Inst.shape_cases hs with rfl | rfl
  · refine ⟨by decide, by decide, by decide, by decide +kernel, ?_, by decide⟩
    rw [Pi1.Sound.Link.heap_reference]; decide +kernel
  · refine ⟨by decide, by decide, by decide, by decide +kernel, ?_, by decide⟩
    rw [Pi1.Sound.Link.heap_bench8]; decide +kernel

theorem tables_getD_opcode : ∀ t ∈ tables, tables.getD t.opcode default = t := by
  intro t ht
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **A table's column past its width is not a column of `C1`.** -/
theorem c1_absent (S : Shape) (o i : ℕ) (hi : (tables.getD o default).width ≤ i) :
    ∀ x ∈ c1Columns S, x.1 ≠ Column.table o i := by
  intro x hx he
  simp only [c1Columns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | ⟨t, ht, ⟨k, hk, rfl⟩ | rfl⟩) | ⟨k, -, rfl⟩) | rfl
  · exact Column.noConfusion he
  · simp only [Column.table.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [tables_getD_opcode t ht] at hi
    omega
  · exact Column.noConfusion he
  · exact Column.noConfusion he
  · exact Column.noConfusion he

theorem c1Block_of {S : Shape} {c : Stk} {col : Column} {v off : ℕ}
    (hl : (c1Layout S).limbs col = [(0, v, off)]) :
    c1Block (c1Layout S) c col = Array.ofFn (n := 2 ^ v) fun i ↦ c (off + i.val) := by
  unfold c1Block; rw [hl]

/-- **A `C1` column listed once, at `ω_x`, is `ofK` of its value.** -/
theorem c1P_eval {S : Shape} (c : Stk) {col : Column} {v : ℕ}
    (h : (c1Columns S).filter (fun x ↦ x.1 == col) = [(col, v, false)]) (hv : v ≤ 32) {x : ℕ} (hx : x < 2 ^ v) :
    (c1P S c col).eval (pointE x) = ofK (c1Val S c col v x) := by
  obtain ⟨off, hl, hin⟩ := limbs_single _ col v h
  unfold c1P c1Val
  rw [layoutOf_c1, colPoly_eval_pointE (c1Layout S) c col v off x hl hin hv hx, c1Block_of hl]

/-- **A table's column past its width**: its polynomial is zero. -/
theorem c1P_absent (S : Shape) (c : Stk) {o i : ℕ} (hi : (tables.getD o default).width ≤ i) :
    c1P S c (.table o i) = 0 := by
  unfold c1P colPoly
  rw [layoutOf_c1, show c1Layout S = StackLayout.new (c1Columns S) from rfl,
    limbs_absent _ _ (c1_absent S o i hi)]
  rfl

/-! ## The setup's address column -/

theorem setupFilter_address (S : Shape) :
    (setupColumns S).filter (fun x ↦ x.1 == Column.address) = [(.address, S.logMemory, false)] := by
  simp [setupColumns]

theorem setupFilter_tuple (S : Shape) :
    (setupColumns S).filter (fun x ↦ x.1 == Column.bytecodeTuple) = [(.bytecodeTuple, S.logBytecode + 4, false)] := by
  simp [setupColumns]

theorem layoutOf_setup (S : Shape) : layoutOf S .setup = setupLayout S := rfl

theorem setupStk_eq (D : Dep) : setupStk D = stackOf (setupWords D.program D.shape) := rfl

/-- **The setup's address column at `ω_x` is `g^x`.** -/
theorem suP_address_eval (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) {x : ℕ} (hx : x < 2 ^ D.shape.logMemory) :
    (suP D.shape (setupStk D) .address digitP).eval (pointE x) = ofK (g ^ x) := by
  obtain ⟨off, hl, hin⟩ := limbs_single _ _ _ (setupFilter_address D.shape)
  have hv : D.shape.logMemory ≤ 32 := by have := (smallShape_of hs).2.1; omega
  unfold suP
  rw [layoutOf_setup, colPoly_eval_pointE (setupLayout D.shape) _ _ _ off x hl hin hv hx]
  have hb : c1Block (setupLayout D.shape) (setupStk D) .address =
      Array.ofFn (n := 2 ^ D.shape.logMemory) fun i ↦ setupStk D (off + i.val) := by
    unfold c1Block; rw [show setupLayout D.shape = StackLayout.new (setupColumns D.shape) from rfl, hl]
  rw [← hb, setupStk_eq, setupAddress_value D.program hs hx]
  rfl

/-! ## The fingerprint at `(c, β)` -/

theorem sqPt_getD_squaresE (c : E) (k : ℕ) (hk : k < 4) :
    (squaresE c 4).getD k 0 = FlockSound.sqPt 4 c ⟨k, hk⟩ := by
  rw [Pi1.Sound.Code.squaresE_eq, squares_eq_ofFn, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]

/-- **The heap's fingerprint at the expanded challenges** is `β + Σ_s eq(α, s) τ_s`, `eq(α, ·)` the verifier's
weights. -/
theorem fp_expand (ch : List E) (t : Vector K 16) :
    Heap.fp (fun i ↦ (expandCh ch).getD i.val 0) ((expandCh ch).getD 4 0) t =
      ch.getD 1 0 + ∑ s : Fin 16, (weightsOf (ch.getD 0 0)).getD s.val 0 * ofK t[s] := by
  rw [Heap.fp, expandCh_beta, expandCh_alpha]
  refine congrArg (ch.getD 1 0 + ·) ?_
  rw [LeanVM.Protocol.Eq4.fingerprint, LeanVM.Protocol.Eq4.fingerprintWeights]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  have hl : (squaresE (ch.getD 0 0) 4).length = 4 := Pi1.Sound.Code.length_squaresE _ 4
  have e : (UniStatement.eqKernel (squaresE (ch.getD 0 0) 4)).toList.getD s 0 =
      (UniStatement.eqKernel (squaresE (ch.getD 0 0) 4)).getD s 0 := by
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rw [LeanVM.Protocol.lagrangeBasis_getElem_nat _ (lt_of_lt_of_eq s.isLt (by norm_num)), weightsOf,
    e, FlockSound.Uni.eqKernel_getD _ (by rw [hl]; exact s.isLt), hl, cubeEq,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [one_add_ite, sqPt_getD_squaresE _ _ b.isLt]
  have hv : (Vector.ofFn (FlockSound.sqPt 4 (ch.getD 0 0)))[b] = FlockSound.sqPt 4 (ch.getD 0 0) ⟨b.val, b.isLt⟩ := by
    simp [Fin.getElem_fin]
  rw [hv]
  split_ifs
  · rfl
  · exact (CharTwo.sub_eq_add _ _)

end Pi1.Ids

end

/-- info: 'Pi1.Ids.c1P_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.c1P_eval

/-- info: 'Pi1.Ids.fp_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.fp_expand
