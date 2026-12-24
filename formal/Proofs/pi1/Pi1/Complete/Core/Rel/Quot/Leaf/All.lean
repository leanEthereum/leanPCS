-- New here: every leaf quotient `c2Of` makes is exact (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Leaf.Block

/-!
# Every leaf quotient

**`leafQuotOf`** is the leaf quotient `c2Of` makes of a block of the heap (its `leaves`' lambda, verbatim), and
**`leafNumOf`** its numerator (`memNum`, `bcNum`, `tableNum`). **`leafQuotOf_honest`**: on a placed trace whose shape
is valid and a heap with its facts (`HeapFacts`), every block with leaves of height `2 … 25` has its quotient exact
(`leafNumOf = nov q · w_r`, `q` zero from the count on), its check holding and fitting its count. Its hypotheses are
the heights' and, for a table, that its row count is the one its height rounds (`2^(r−1) < rows ≤ 2^r`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover Spec.KeccakVm
open Base.Novel (nov)

/-- **The leaf quotient `c2Of` makes of a block.** -/
def leafQuotOf (trace : Trace) (program : Spec.KeccakVm.Program) (heap : Array E) (weights : Array E) (beta : E)
    (block : Spec.Pi1.Block) : Quot :=
  let shape := trace.shape
  let heights := shape.heights
  let lm := shape.logMemory
  let lb := shape.logBytecode
  let tableNovel : Array (Array (Array K)) := (Array.range nTables).map fun t ↦
    (trace.tables.getD t #[]).map (novelK (heights.getD t 0))
  let memory := (List.range 4).map fun k ↦ novelK lm (trace.memory.getD k #[])
  let address := novelK lm (Array.ofFn (n := 2 ^ lm) fun i ↦ Spec.KeccakVm.gk i.val)
  let tuples := program.tuples
  let slots : Array (Array K) := Array.ofFn (n := 16) fun s ↦
    novelK lb (Array.ofFn (n := 2 ^ lb) fun i ↦ tupleSlotOf tuples s.val i.val)
  let final := novelK lb trace.bytecodeFinal
  let rNovel := coefficientsE block.r 0 (heap.extract block.position (block.position + 2 ^ block.r))
  let n := 2 ^ block.r
  match block.leaves with
  | .memory => memoryLeafQuotient lm memory address rNovel weights beta (n - 1)
  | .bytecode => bytecodeLeafQuotient lb (slots.getD · #[]) final rNovel weights beta (n - 1)
  | .table t => tableLeafQuotient trace t (tableNovel.getD t #[]) rNovel weights beta
      (Spec.Pi1.tableLeafCount (Spec.KeccakVm.tables.getD t default) block.r)
  | .unused => default

/-- **A block's leaf numerator.** -/
noncomputable def leafNumOf (trace : Trace) (program : Spec.KeccakVm.Program) (heap : Array E) (weights : Array E)
    (beta : E) (block : Spec.Pi1.Block) : E[X] :=
  match block.leaves with
  | .memory => memNum trace.shape.logMemory (honestMemory trace) (honestAddress trace.shape.logMemory)
      (blockPoly trace.shape.logMemory heap block.position) weights beta
  | .bytecode => bcNum trace.shape.logBytecode ((honestSlots trace.shape.logBytecode program).getD · #[])
      (novelK trace.shape.logBytecode trace.bytecodeFinal) (blockPoly trace.shape.logBytecode heap block.position)
      weights beta
  | .table t => tableNum trace t (honestColumns trace t) (blockPoly (trace.shape.heights.getD t 0) heap block.position)
      weights beta
  | .unused => 0

/-- The count of a block's leaf quotient. -/
def leafCountOf (block : Spec.Pi1.Block) : ℕ :=
  match block.leaves with
  | .table t => Spec.Pi1.tableLeafCount (Spec.KeccakVm.tables.getD t default) block.r
  | _ => 2 ^ block.r - 1

/-- Entry `t` of the tables' `novelK` columns is `honestColumns trace t`. -/
theorem tableNovel_getD (trace : Trace) {t : ℕ} (ht : t < nTables) :
    ((Array.range nTables).map fun t ↦
      (trace.tables.getD t #[]).map (novelK (trace.shape.heights.getD t 0))).getD t #[] = honestColumns trace t := by
  rw [arr_getD_map _ _ #[] 0 (by rw [Array.size_range]; exact ht)]
  unfold honestColumns
  have hg : (Array.range nTables).getD t 0 = t := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_range]; exact ht),
      Array.getElem_range]
    rfl
  rw [hg]

/-- **Every leaf quotient on the honest trace is exact**, its check holds and it fits. -/
theorem leafQuotOf_honest {trace : Trace} {program : Spec.KeccakVm.Program} {weights : Array E} {beta : E}
    {heap : Array E} (hv : trace.shape.validate = true) (hH : HeapProof.HeapFacts trace program weights beta heap)
    {b : Spec.Pi1.Block} (hb : b ∈ trace.shape.heap.blocks) (hl : b.leaves ≠ .unused) (hr2 : 2 ≤ b.r)
    (hr25 : b.r ≤ 25)
    (hrows : ∀ t, b.leaves = .table t →
      2 ^ (b.r - 1) < trace.shape.tableRows.getD t 0 ∧ trace.shape.tableRows.getD t 0 ≤ 2 ^ b.r) :
    (∃ q : ℕ → E, (∀ a, leafCountOf b ≤ a → q a = 0) ∧
      leafNumOf trace program heap weights beta b = nov 0 basisSize q * digitPoly b.r) ∧
      (leafQuotOf trace program heap weights beta b).holds = true ∧
      (leafQuotOf trace program heap weights beta b).fits = true := by
  obtain ⟨hr, ht⟩ := block_r hv hb hl
  unfold leafQuotOf leafNumOf leafCountOf
  cases hk : b.leaves with
  | memory =>
    have hr' : b.r = trace.shape.logMemory := by rw [hr, hk]; rfl
    obtain ⟨q, hq0, hN, -, hh, hf⟩ := memoryLeafQuotient_honest hH hb hk hr' (by omega) (by omega)
    simp only [hr']
    exact ⟨⟨q, hq0, hN⟩, hh, hf⟩
  | bytecode =>
    have hr' : b.r = trace.shape.logBytecode := by rw [hr, hk]; rfl
    obtain ⟨q, hq0, hN, -, hh, hf⟩ := bytecodeLeafQuotient_honest hH hb hk hr' (by omega) (by omega)
    simp only [hr']
    exact ⟨⟨q, hq0, hN⟩, hh, hf⟩
  | table t =>
    have hr' : b.r = trace.shape.heights.getD t 0 := by rw [hr, hk]; rfl
    have htn := ht t hk
    have hrw := hrows t hk
    rw [hr'] at hrw
    obtain ⟨q, hq0, hN, -, hh, hf⟩ := tableLeafQuotient_honest hH hb hk hr' (by omega) (by omega) hrw
      (tables_pull_ne htn) (tableLeafCount_le htn (by omega))
    simp only [hr', tableNovel_getD trace htn]
    exact ⟨⟨q, hq0, hN⟩, hh, hf⟩
  | unused => exact absurd hk hl

/-- **The tree quotient on the honest heap** (`c2Of`'s `treeQuotient h (coefficientsE h 0 heap)`): exact, its check
holds, it fits. -/
theorem treeQuotient_honest {trace : Trace} {program : Spec.KeccakVm.Program} {weights : Array E} {beta : E}
    {heap : Array E} (hH : HeapProof.HeapFacts trace program weights beta heap) (hh : 2 ≤ trace.shape.heap.h)
    (hh30 : trace.shape.heap.h ≤ 30) :
    let h := trace.shape.heap.h
    ∃ q : ℕ → E, (∀ a, 2 ^ h + 1 ≤ a → q a = 0) ∧
      treeNum (heapPoly h (coefficientsE h 0 heap)) = nov 0 basisSize q * digitPoly h ∧
      (treeQuotient h (coefficientsE h 0 heap)).novel =
        Array.ofFn (n := 2 ^ h + 2 ^ min 13 (h - 1)) (fun a ↦ q a.val) ∧
      (treeQuotient h (coefficientsE h 0 heap)).holds = true ∧
      (treeQuotient h (coefficientsE h 0 heap)).fits = true :=
  treeQuotient_exact hh hh30 heap hH.size hH.node

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.treeQuotient_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.treeQuotient_honest

/-- info: 'Pi1.Complete.Core.Quot.leafQuotOf_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.leafQuotOf_honest
