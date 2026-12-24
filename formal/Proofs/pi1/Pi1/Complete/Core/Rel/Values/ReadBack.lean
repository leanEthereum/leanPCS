-- New here: the relations at `t` that read a value back hold on the honest stacks.
module

public import Pi1.Complete.Core.Rel.Values.Sent

/-!
# The read-back relations at `t`

A relation `column(point) = value` holds on the honest stacks when the value is the column's multilinear there
(`holds_single`). The honest prover's values are its stacks' blocks' multilinears at the digits of `t`
(`Sent.lean`), so the verifier's read-back relations hold:

* the memory's final count, the address, the bytecode's final count (`memoryFinal_holds`, `address_holds`,
  `bytecodeFinal_holds`), and the memory's limbs' relation (`memory_holds`: `Σ_k w_(3+k) limb_k(t)` is the pull
  fingerprint less its known part);
* the heap's value (`heapValue_holds`) and the constraint quotient's chunks' value (`constraintChunks_holds`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Core.Values

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code

/-! ## A term's value -/

theorem termValue_eq (st : Stacks) (t : Term E) (h : ∀ j, t.column ≠ .qflockSlot j) :
    termValue st t = t.coefficient * columnAt (st t.column.commitment) t.column (t.point.map (frobN t.twist)) := by
  rcases t with ⟨col, pt, tw, co⟩
  cases col
  case qflockSlot j => exact absurd rfl (h j)
  all_goals rfl

theorem frobN_zero_map (pt : List E) : pt.map (frobN 0) = pt := by
  have : frobN 0 = id := funext fun _ ↦ rfl
  rw [this, List.map_id]

/-- **A term's value**, its column no `q_flock` slot: its coefficient times its column at its point. -/
theorem termValue_term (st : Stacks) (col : Column) (hcol : ∀ j, col ≠ .qflockSlot j) (pt : List E) (c : E) :
    termValue st (term col pt c) = c * columnAt (st col.commitment) col pt := by
  rw [termValue_eq st _ hcol]
  simp only [term, frobN_zero_map]

/-- **A one-term relation holds** when its value is the column at its point. -/
theorem holds_single (st : Stacks) (col : Column) (hcol : ∀ j, col ≠ .qflockSlot j) (pt : List E) (v : E)
    (h : columnAt (st col.commitment) col pt = v) : RelationHolds st ⟨[term col pt 1], v⟩ := by
  unfold RelationHolds
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [termValue_term st col hcol, one_mul, h]

/-! ## The honest stacks' `K` columns -/

/-- The honest stacks of a trace, a program and `C2`. -/
abbrev hst (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) : Stacks :=
  honestStacks trace.shape (c1Of trace) (setupOf trace program) c2

/-- `digitsAt` is `proverDigits` with `digitCount shape` digits. -/
theorem digitsAt_eq (shape : Shape) (t : E) : digitsAt shape t = proverDigits t (digitCount shape) := by
  rw [proverDigits_eq]
  rfl

/-- The memory column's value in `C1` is `memoryAt`. -/
theorem memory_value (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (k : Nat) (w : List E) :
    columnAt (hst trace program c2 .c1) (.memory k) (w.take trace.shape.logMemory) =
      memoryAt trace.shape (c1Of trace) w k :=
  mleLimbs_kColumn _ _ _ w (limbs_kColumn fun _ _ hm ↦ ⟨(c1_memory hm).1.le, (c1_memory hm).2⟩)

theorem address_value (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (w : List E) :
    columnAt (hst trace program c2 .setup) .address (w.take trace.shape.logMemory) =
      addressAt trace.shape (setupOf trace program) w :=
  mleLimbs_kColumn _ _ _ w (limbs_kColumn fun _ _ hm ↦ ⟨(setup_address hm).1.le, (setup_address hm).2⟩)

/-- The `bytecodeFinal` column's value in `C1` is `bytecodeFinalAt`. -/
theorem bytecodeFinal_value (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (w : List E) :
    columnAt (hst trace program c2 .c1) .bytecodeFinal (w.take trace.shape.logBytecode) =
      bytecodeFinalAt trace.shape (c1Of trace) w :=
  mleLimbs_kColumn _ _ _ w (limbs_kColumn fun _ _ hm ↦ ⟨(c1_bytecodeFinal hm).1.le, (c1_bytecodeFinal hm).2⟩)

/-! ## The seven values' relations -/

/-- `memoryPrint` with three limbs, written out. -/
theorem memoryPrint_three (W : Array E) (beta a c l0 l1 l2 : E) :
    memoryPrint W beta a c [l0, l1, l2] = beta + W.getD 0 0 * sepMem + W.getD 1 0 * a + W.getD 2 0 * c +
      W.getD 3 0 * l0 + W.getD 4 0 * l1 + W.getD 5 0 * l2 := rfl

section Seven

variable (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (alphas : List E) (beta t : E)

/-- The seven values the verifier reads after the tables', at the verifier's digits. -/
abbrev seven : List E :=
  sevenOf trace.shape (c1Of trace) (setupOf trace program) c2 alphas beta (digitsAt trace.shape t)

/-- Entry `0` of `seven` is memory column `3`'s value. -/
theorem seven_0 : (seven trace program c2 alphas beta t).getD 0 0 =
    memoryAt trace.shape (c1Of trace) (digitsAt trace.shape t) 3 := rfl

/-- Entry `3` of `seven` is `bytecodeFinal`'s value. -/
theorem seven_3 : (seven trace program c2 alphas beta t).getD 3 0 =
    bytecodeFinalAt trace.shape (c1Of trace) (digitsAt trace.shape t) := rfl

/-- **The memory's final count read back.** -/
theorem memoryFinal_holds : RelationHolds (hst trace program c2)
    ⟨[term (.memory 3) ((digitsAt trace.shape t).take trace.shape.logMemory) 1],
      (seven trace program c2 alphas beta t).getD 0 0⟩ :=
  holds_single _ _ (fun _ h ↦ by cases h) _ _ (memory_value trace program c2 3 _)

/-- **The address read back.** -/
theorem address_holds : RelationHolds (hst trace program c2)
    ⟨[term .address ((digitsAt trace.shape t).take trace.shape.logMemory) 1],
      (seven trace program c2 alphas beta t).getD 1 0⟩ :=
  holds_single _ _ (fun _ h ↦ by cases h) _ _ (address_value trace program c2 _)

/-- **The bytecode's final count read back.** -/
theorem bytecodeFinal_holds : RelationHolds (hst trace program c2)
    ⟨[term .bytecodeFinal ((digitsAt trace.shape t).take trace.shape.logBytecode) 1],
      (seven trace program c2 alphas beta t).getD 3 0⟩ :=
  holds_single _ _ (fun _ h ↦ by cases h) _ _ (bytecodeFinal_value trace program c2 _)

/-- **The memory's limbs' relation**: `Σ_k w_(3+k) limb_k(t)` is the pull fingerprint less its known part. -/
theorem memory_holds :
    let w := digitsAt trace.shape t
    let weights := (UniStatement.eqKernel alphas).toList
    let vals := seven trace program c2 alphas beta t
    RelationHolds (hst trace program c2)
      ⟨(List.range 3).map fun k ↦ term (.memory k) (w.take trace.shape.logMemory) weights[3 + k]!,
        vals.getD 2 0 + beta + weights[0]! * sepMem + weights[1]! * vals.getD 1 0 + weights[2]! * vals.getD 0 0⟩ := by
  intro w weights vals
  have hw : ∀ i, weights[i]! = (eqTableE alphas).getD i 0 := fun i ↦ by
    rw [getElem!_toList, uniEqKernel_eq]
  have hterm : ∀ k c, termValue (hst trace program c2) (term (.memory k) (w.take trace.shape.logMemory) c) =
      c * memoryAt trace.shape (c1Of trace) w k := fun k c ↦ by
    rw [termValue_term _ _ (fun _ h ↦ by cases h)]
    exact congrArg _ (memory_value trace program c2 k w)
  have hv0 : vals.getD 0 0 = memoryAt trace.shape (c1Of trace) w 3 := rfl
  have hv1 : vals.getD 1 0 = addressAt trace.shape (setupOf trace program) w := rfl
  have hv2 : vals.getD 2 0 = memoryPrint (eqTableE alphas) beta (addressAt trace.shape (setupOf trace program) w)
      (memoryAt trace.shape (c1Of trace) w 3) [memoryAt trace.shape (c1Of trace) w 0,
        memoryAt trace.shape (c1Of trace) w 1, memoryAt trace.shape (c1Of trace) w 2] := rfl
  unfold RelationHolds
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hterm, hw, hv0, hv1, hv2,
    memoryPrint_three, Nat.reduceAdd, add_zero]
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination (-(beta + (eqTableE alphas).getD 0 0 * sepMem +
    (eqTableE alphas).getD 1 0 * addressAt trace.shape (setupOf trace program) w +
    (eqTableE alphas).getD 2 0 * memoryAt trace.shape (c1Of trace) w 3)) * h2

end Seven

/-! ## `C2`'s values -/

/-- **The heap's value read back.** -/
theorem heapValue_holds (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (w : List E) :
    RelationHolds (hst trace program c2)
      ⟨[term .heap (w.take trace.shape.heap.h) 1], mleLimbs (c2.layout trace.shape) c2.words .heap w⟩ :=
  holds_single _ _ (fun _ h ↦ by cases h) _ _
    (mleLimbs_take _ _ _ w (limbs_vars fun _ _ hm ↦ (c2_heap hm).le))

/-- The chunks' sum `Σ_c (Π_(c'<c) w_(e_c')) chunk_c(w)` and the next factor, from a sum and a factor. -/
def chunkSum (layout : StackLayout) (words : Array K) (w : List E) (l : List (Nat × Nat)) (acc : E × E) :
    E × E :=
  l.foldl (fun (sum, factor) (e, c) ↦
    (sum + factor * mleLimbs layout words (.constraintQuotient c) w, factor * w.getD e 0)) acc

/-- The verifier's chunk terms (`quotientTermsE`'s fold). -/
def chunkTerms (w : List E) (l : List (Nat × Nat)) (acc : Array (Term E) × E) : Array (Term E) × E :=
  l.foldl (fun (acc : Array (Term E) × E) (e, chunk) ↦
    (acc.1.push (term (Column.constraintQuotient chunk) (w.take e) acc.2), acc.2 * w[e]!)) acc

theorem chunkTerms_sum {L : List (Nat × Nat)} (st : Stacks) (layout : StackLayout) (words : Array K)
    (w : List E) (hcol : ∀ c pt, columnAt (st (Column.constraintQuotient c).commitment) (.constraintQuotient c) pt =
      mleLimbs layout words (.constraintQuotient c) pt)
    (hv : ∀ e c, ∀ x ∈ layout.limbs (.constraintQuotient c), (e, c) ∈ L → x.2.1 ≤ e) :
    ∀ (l : List (Nat × Nat)), (∀ p ∈ l, p ∈ L) → ∀ (terms : Array (Term E)) (sum factor : E),
      (terms.toList.map (termValue st)).sum = sum →
      ((chunkTerms w l (terms, factor)).1.toList.map (termValue st)).sum = (chunkSum layout words w l (sum, factor)).1 ∧
        (chunkTerms w l (terms, factor)).2 = (chunkSum layout words w l (sum, factor)).2
  | [], _, terms, sum, factor, h => ⟨h, rfl⟩
  | (e, c) :: l, hl, terms, sum, factor, h => by
    have e1 : chunkTerms w ((e, c) :: l) (terms, factor) =
        chunkTerms w l (terms.push (term (.constraintQuotient c) (w.take e) factor), factor * w.getD e 0) := by
      rw [← list_getElem!_eq]
      rfl
    have e2 : chunkSum layout words w ((e, c) :: l) (sum, factor) =
        chunkSum layout words w l (sum + factor * mleLimbs layout words (.constraintQuotient c) w,
          factor * w.getD e 0) := rfl
    rw [e1, e2]
    refine chunkTerms_sum st layout words w hcol hv l (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)) _ _ _ ?_
    rw [Array.toList_push, List.map_append, List.sum_append, h, List.map_singleton, List.sum_singleton,
      termValue_term _ _ (fun _ h ↦ by cases h), hcol,
      mleLimbs_take _ _ _ w fun x hx ↦ hv e c x hx (hl _ (List.mem_cons_self ..))]

/-- **The constraint quotient's chunks' value read back**: the verifier's chunk terms (`quotientTermsE` at the
chunk sizes `C2` was made with) sum to the prover's `constraintAt`. -/
theorem constraintChunks_holds (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (w : List E) :
    RelationHolds (hst trace program c2)
      ⟨quotientTermsE .constraintQuotient c2.constraintChunks w 1,
        (chunkSum (c2.layout trace.shape) c2.words w c2.constraintChunks.zipIdx (0, 1)).1⟩ := by
  unfold RelationHolds quotientTermsE
  have h := chunkTerms_sum (hst trace program c2) (c2.layout trace.shape) c2.words w (fun _ _ ↦ rfl)
    (L := c2.constraintChunks.zipIdx) (fun e c x hx hm ↦ by
      obtain ⟨b, hb, -⟩ := mem_limbs hx
      have h1 := c2_constraintQuotient hb
      have h2 := List.mem_zipIdx_iff_getElem?.mp hm
      rw [h1] at h2
      exact (Option.some.inj h2).le)
    c2.constraintChunks.zipIdx (fun _ hp ↦ hp) #[] 0 1 rfl
  exact h.1

end Pi1.Complete.Core.Values

end

/-- info: 'Pi1.Complete.Core.Values.memory_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.memory_holds

/-- info: 'Pi1.Complete.Core.Values.memoryFinal_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.memoryFinal_holds

/-- info: 'Pi1.Complete.Core.Values.heapValue_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.heapValue_holds

/-- info: 'Pi1.Complete.Core.Values.constraintChunks_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.constraintChunks_holds
