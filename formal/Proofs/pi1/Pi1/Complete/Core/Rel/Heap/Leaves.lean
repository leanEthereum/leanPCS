-- New here: each kind of the heap's leaves (`Spec.Pi1.Prover.leavesOf`), made and right, off a degenerate `β`.
module

public import Pi1.Complete.Core.Rel.Heap.Fp

/-!
# The leaves

A block's leaf `i` is a ratio `num / den` (`leafNum`, `leafDen`: the prover's own fingerprints, a table's on its active
rows, `1` on its padding rows). When no denominator vanishes, the prover makes the leaves (`leavesOf_spec`: `some`,
`2^r` of them) and each satisfies its identity `leaf · den = num`. Off a degenerate `β` (`BadBeta`), no denominator
vanishes (`leafDen_ne`): every one is a pulled tuple's fingerprint, or a product of them.
-/

@[expose] public section

namespace Pi1.Complete.Core.HeapProof

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Complete.Core

/-! ## `leafRatios` -/

theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) {i : Nat} (hi : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [Array.getD_eq_getD_getElem?, hi]

theorem getD_ofFn_out {α : Type} {n : Nat} (f : Fin n → α) (d : α) {i : Nat} (hi : ¬ i < n) :
    (Array.ofFn f).getD i d = d := by
  simp [Array.getD_eq_getD_getElem?, hi]

theorem size_leafRatios (rows : Nat) (den num : Array E) (active : Nat → Bool) :
    (leafRatios rows den num active).size = den.size := by
  simp [leafRatios]

/-- No chunk is zeroed when no denominator vanishes. -/
theorem zeroChunk_false (rows : Nat) (den : Array E) (hden : ∀ i < den.size, den.getD i 0 ≠ 0) (c : Nat) :
    (Array.ofFn (n := den.size / rows) fun c ↦
      (List.range rows).any fun j ↦ den.getD (c.val * rows + j) 0 == 0).getD c false = false := by
  by_cases hc : c < den.size / rows
  · rw [getD_ofFn _ _ hc]
    simp only [List.any_eq_false, List.mem_range, beq_iff_eq]
    intro j hj
    have hrows : 0 < rows := by omega
    have h1 : (c + 1) * rows ≤ den.size := (Nat.le_div_iff_mul_le hrows).mp hc
    exact hden _ (by rw [Nat.add_mul, one_mul] at h1; nlinarith)
  · rw [getD_ofFn_out _ _ hc]

/-- **The ratios**, when no denominator vanishes: `num / den` on the active rows, `1` on the others. -/
theorem getD_leafRatios (rows : Nat) (den num : Array E) (active : Nat → Bool)
    (hden : ∀ i < den.size, den.getD i 0 ≠ 0) {i : Nat} (hi : i < den.size) :
    (leafRatios rows den num active).getD i 0 = if active i then num.getD i 0 * (den.getD i 0)⁻¹ else 1 := by
  simp only [leafRatios]
  rw [getD_ofFn _ _ hi]
  simp only [zeroChunk_false rows den hden]
  cases active i <;> rfl

/-! ## The leaves' identities -/

/-- A block kind's leaves: `2^r` of them. -/
def rOf (shape : Shape) : Leaves → Nat
  | .memory => shape.logMemory
  | .bytecode => shape.logBytecode
  | .table t => shape.heights.getD t 0
  | .unused => 0

/-- **Leaf `i`'s denominator** of a block kind (the prover's `den`): a memory cell's or an instruction's final
fingerprint; a table row's pull fingerprints' product on an active row, `1` on a padding row. -/
def leafDen (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E) : Leaves → Nat → E
  | .memory, i => memoryPrint weights beta (ofK (KeccakVm.gk i)) (ofK (trace.memoryCell 3 i))
      ((List.range 3).map fun k ↦ ofK (trace.memoryCell k i))
  | .bytecode, i => bytecodePrint weights beta
      fun s ↦ ofK (if s = 2 then trace.bytecodeFinal.getD i 0 else tupleSlotOf program.tuples s i)
  | .table t, i => if isActive i (trace.shape.tableRows.getD t 0) (trace.shape.heights.getD t 0) then
      rowProduct trace t weights beta (KeccakVm.tables.getD t default).flushes.pull i else 1
  | .unused, _ => 1

/-- **Leaf `i`'s numerator** of a block kind (the prover's `num`): a memory cell's or an instruction's initial
fingerprint (count `1`); a table row's push fingerprints' product on an active row, `1` on a padding row. -/
def leafNum (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E) : Leaves → Nat → E
  | .memory, i => memoryPrint weights beta (ofK (KeccakVm.gk i)) 1
      ((List.range 3).map fun k ↦ ofK (trace.memoryCell k i))
  | .bytecode, i => bytecodePrint weights beta
      fun s ↦ ofK (if s = 2 then 1 else tupleSlotOf program.tuples s i)
  | .table t, i => if isActive i (trace.shape.tableRows.getD t 0) (trace.shape.heights.getD t 0) then
      rowProduct trace t weights beta (KeccakVm.tables.getD t default).flushes.push i else 1
  | .unused, _ => 1

/-- **The leaves are made and right** when no denominator vanishes: `2^r` of them, each `leaf · den = num`. -/
theorem leavesOf_spec (trace : Trace) (program : Spec.KeccakVm.Program) (weights : Array E) (beta : E) (rows : Nat)
    (l : Leaves) (hl : l ≠ .unused) (hden : ∀ i < 2 ^ rOf trace.shape l, leafDen trace program weights beta l i ≠ 0) :
    ∃ V, leavesOf trace program weights beta rows l = some V ∧ V.size = 2 ^ rOf trace.shape l ∧
      ∀ i < 2 ^ rOf trace.shape l, V.getD i 0 * leafDen trace program weights beta l i =
        leafNum trace program weights beta l i := by
  have key : ∀ (den num : Array E) (active : Nat → Bool), den.size = 2 ^ rOf trace.shape l →
      num.size = 2 ^ rOf trace.shape l →
      (∀ i (hi : i < 2 ^ rOf trace.shape l), den.getD i 0 = leafDen trace program weights beta l i) →
      (∀ i (hi : i < 2 ^ rOf trace.shape l), num.getD i 0 = leafNum trace program weights beta l i) →
      (∀ i < 2 ^ rOf trace.shape l, active i = false → leafDen trace program weights beta l i = 1 ∧
        leafNum trace program weights beta l i = 1) →
      ∀ i < 2 ^ rOf trace.shape l, (leafRatios rows den num active).getD i 0 *
        leafDen trace program weights beta l i = leafNum trace program weights beta l i := by
    intro den num active hd hn hden' hnum' hoff i hi
    rw [getD_leafRatios _ _ _ _ (fun j hj ↦ by rw [hden' j (hd ▸ hj)]; exact hden j (hd ▸ hj)) (hd ▸ hi),
      hden' i hi, hnum' i hi]
    cases ha : active i
    · obtain ⟨h1, h2⟩ := hoff i hi ha
      simp [h1, h2]
    · simp only [ite_true]
      rw [mul_assoc, inv_mul_cancel₀ (hden i hi), mul_one]
  cases l with
  | unused => exact absurd rfl hl
  | memory =>
    refine ⟨_, rfl, by simp [memoryLeaves, size_leafRatios, rOf], ?_⟩
    simp only [memoryLeaves]
    exact key _ _ _ (by simp [rOf]) (by simp [rOf]) (fun i hi ↦ getD_ofFn _ _ hi) (fun i hi ↦ getD_ofFn _ _ hi)
      (fun _ _ h ↦ by simp at h)
  | bytecode =>
    refine ⟨_, rfl, by simp [bytecodeLeaves, size_leafRatios, rOf], ?_⟩
    simp only [bytecodeLeaves]
    exact key _ _ _ (by simp [rOf]) (by simp [rOf]) (fun i hi ↦ getD_ofFn _ _ hi) (fun i hi ↦ getD_ofFn _ _ hi)
      (fun _ _ h ↦ by simp at h)
  | table t =>
    let den : Array E := Array.ofFn (n := 2 ^ rOf trace.shape (.table t)) fun i ↦
      leafDen trace program weights beta (.table t) i.val
    let num : Array E := Array.ofFn (n := 2 ^ rOf trace.shape (.table t)) fun i ↦
      leafNum trace program weights beta (.table t) i.val
    let active := fun i ↦ isActive i (trace.shape.tableRows.getD t 0) (trace.shape.heights.getD t 0)
    refine ⟨leafRatios rows den num active, ?_, by rw [size_leafRatios, Array.size_ofFn], ?_⟩
    · show tableLeaves trace t weights beta rows = _
      simp only [tableLeaves]
      rw [ite_eq_right]
      · rfl
      · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, not_exists, not_and]
        intro i hi ha
        rw [getD_ofFn _ _ hi]
        have := hden i hi
        simp only [leafDen] at this
        simp only [ha, ite_true] at this ⊢
        exact this
    · exact key _ _ _ (Array.size_ofFn) (Array.size_ofFn) (fun i hi ↦ getD_ofFn _ _ hi)
        (fun i hi ↦ getD_ofFn _ _ hi) (fun i _ ha ↦ by
          simp only [active] at ha
          simp only [leafDen, leafNum, ha, Bool.false_eq_true, ite_false, and_self])

/-! ## No denominator vanishes off a degenerate `β` -/

theorem mem_tableTuples (trace : Trace) (side : Flushes → List (List Form)) {t i : Nat} (ht : t < nTables)
    (hi : i < 2 ^ trace.shape.heights.getD t 0)
    (ha : isActive i (trace.shape.tableRows.getD t 0) (trace.shape.heights.getD t 0) = true)
    {f : List Form} (hf : f ∈ side (KeccakVm.tables.getD t default).flushes) :
    tupleAt f (rowValues trace t i) ∈ tableTuples trace side := by
  unfold tableTuples activeRows
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_map]
  exact ⟨t, ht, i, ⟨hi, ha⟩, f, hf, rfl⟩

/-- A product of nonzero entries is nonzero. -/
theorem prod_ne_zero_of_mem {l : List E} (h : ∀ x ∈ l, x ≠ 0) : l.prod ≠ 0 :=
  List.prod_ne_zero fun h0 ↦ h 0 h0 rfl

/-- **No denominator vanishes** off a degenerate `β`. -/
theorem leafDen_ne (trace : Trace) (program : Spec.KeccakVm.Program) (alphas : List E) (beta : E)
    (hb : ¬ BadBeta trace program alphas beta) (l : Leaves) (hl : ∀ t, l = .table t → t < nTables) :
    ∀ i < 2 ^ rOf trace.shape l, leafDen trace program (eqTableE alphas) beta l i ≠ 0 := by
  have hfp : ∀ u ∈ stateTuple 1 :: pulledTuples trace program, fingerprint (eqTableE alphas) beta u ≠ 0 :=
    fun u hu h0 ↦ hb ⟨u, hu, h0⟩
  intro i hi
  cases l with
  | unused => exact one_ne_zero
  | memory =>
    simp only [leafDen]
    rw [memoryPrint_eq]
    refine hfp _ (List.mem_cons_of_mem _ ?_)
    unfold pulledTuples
    simp only [List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))
  | bytecode =>
    simp only [leafDen]
    rw [bytecodePrint_eq]
    refine hfp _ (List.mem_cons_of_mem _ ?_)
    unfold pulledTuples
    simp only [List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
  | table t =>
    simp only [leafDen]
    split
    · rw [rowProduct_eq]
      refine prod_ne_zero_of_mem fun x hx ↦ ?_
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      refine hfp _ (List.mem_cons_of_mem _ ?_)
      unfold pulledTuples
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (mem_tableTuples trace (·.pull) (hl t rfl) hi (by assumption) hf)))
    · exact one_ne_zero

end Pi1.Complete.Core.HeapProof

end

/-- info: 'Pi1.Complete.Core.HeapProof.leavesOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.leavesOf_spec

/-- info: 'Pi1.Complete.Core.HeapProof.leafDen_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.HeapProof.leafDen_ne
