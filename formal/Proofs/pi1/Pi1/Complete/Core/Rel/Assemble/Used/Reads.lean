-- New here: the setup's and `C1`'s columns the leaf relations read, at `t` (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Used.Exact
public import Pi1.Complete.Core.Rel.Assemble.C1

/-!
# The columns the leaf relations read at `t`

The prover's values at `t` (`sevenOf`) read the setup's address column and slot columns, and `C1`'s memory and
final-count columns, as multilinears of basis-`B` coefficients at the digits of `t`; each is the polynomial of its
values' novel coefficients at `t` (`mleB_bCoefficients`): **`address_eval`**, **`slot_eval`** (the setup's blocks,
`stackK_address`, `stackK_tuple`), **`memAt_eval`**, **`finalAt_eval`**.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.AtT
  Pi1.Complete.Core.Values
open Pi1.Complete.Core.Quot (memPoly)

/-- **Basis-`B` coefficients at the digits of `t`** are the values' novel polynomial at `t`. -/
theorem mleB_bCoefficients (v : ℕ) (vals : Array K) (hvals : vals.size = 2 ^ v) {n : ℕ} (hn : v ≤ n) (t : E) :
    mleB (bCoefficients v vals) (digitsE t n) = (memPoly v (novelK v vals)).eval t := by
  have hnov : bCoefficients v vals = subsetSums v (novelK v vals) := by
    unfold novelK
    rw [Pi1.Stack.ofFn_getD vals hvals]
    rfl
  rw [hnov, mleB_subsetSums v _ (C1.size_novelK v vals) _ (by rw [length_digitsE]; exact hn)]
  show novelE v (fun j ↦ ofK ((novelK v vals).getD j 0)) (digitsE t n) = _
  rw [novelE_eval v _ fun l hl ↦ getD_digitsE t (by omega)]
  rfl

/-- A slot of the program's tuples, as `c2Of` reads it (`tupleSlotOf`) and as the setup does (`tupleSlot`). -/
theorem tupleSlotOf_eq (program : Spec.KeccakVm.Program) (s i : ℕ) :
    tupleSlotOf program.tuples s i = tupleSlot program s i := by
  unfold tupleSlotOf tupleSlot Program.tuples
  split_ifs
  · rfl
  · rfl
  · rfl
  · cases h : program.code[i]? <;> simp [Array.getD_eq_getD_getElem?, h]

section Setup

variable (trace : Trace) (program : Spec.KeccakVm.Program)

theorem setup_fits_address (hlm : trace.shape.logMemory ≤ trace.shape.logBytecode + 4) :
    2 ^ (trace.shape.logBytecode + 4) + 2 ^ trace.shape.logMemory ≤ 2 ^ (setupShape trace.shape).n := by
  unfold setupShape
  rw [setupLayout_gen trace.shape hlm]
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  refine le_trans ?_ (Pi1.Complete.Core.HeapProof.log2Ceil_spec _)
  refine le_trans ?_ (le_max_left _ _)
  omega

/-- **The setup's address block** is the addresses' basis-`B` coefficients. -/
theorem stackK_address (hlm : trace.shape.logMemory ≤ trace.shape.logBytecode + 4) :
    stackK (StackLayout.new (setupColumns trace.shape)) (setupOf trace program) .address =
      bCoefficients trace.shape.logMemory
        (Array.ofFn (n := 2 ^ trace.shape.logMemory) fun i ↦ KeccakVm.gk i.val) := by
  have hfit := setup_fits_address trace hlm
  have hsz : (bCoefficients trace.shape.logMemory
      (Array.ofFn (n := 2 ^ trace.shape.logMemory) fun i ↦ KeccakVm.gk i.val)).size = 2 ^ trace.shape.logMemory := by
    rw [Pi1.Stack.bCoefficients_size, Array.size_ofFn]
  unfold stackK
  rw [setup_addressLimbs trace.shape hlm]
  simp only [List.head?_cons]
  refine Array.ext (by simp [setupOf, hsz]; omega) fun j h1 h2 ↦ ?_
  have hj : j < 2 ^ trace.shape.logMemory := by rw [hsz] at h2; exact h2
  simp only [Array.getElem_extract, setupOf, Vector.getElem_toArray]
  unfold setupWords
  simp only [Vector.getElem_ofFn]
  rw [setup_tupleLimbs trace.shape hlm, setup_addressLimbs trace.shape hlm]
  have hn1 : ¬ (0 ≤ 2 ^ (trace.shape.logBytecode + 4) + j ∧
      2 ^ (trace.shape.logBytecode + 4) + j < 0 + 2 ^ (trace.shape.logBytecode + 4)) := by omega
  simp only [List.headD_cons, hn1, ↓reduceIte, Nat.le_add_right, true_and, Nat.add_lt_add_iff_left, hj,
    Nat.add_sub_cancel_left]
  simp [Array.getD_eq_getD_getElem?, hsz, hj]

/-- **The setup's tuple block.** -/
theorem stackK_tuple (hlm : trace.shape.logMemory ≤ trace.shape.logBytecode + 4) :
    stackK (StackLayout.new (setupColumns trace.shape)) (setupOf trace program) .bytecodeTuple =
      Array.ofFn (n := 2 ^ (trace.shape.logBytecode + 4)) fun j ↦
        (slotB trace.shape program (j.val % 16)).getD (j.val / 16) 0 := by
  unfold stackK
  rw [setup_tupleLimbs trace.shape hlm]
  exact setupTuple_block trace.shape hlm program

/-- **The address at `t`.** -/
theorem address_eval (hlm : trace.shape.logMemory ≤ trace.shape.logBytecode + 4) (t : E) :
    mleB (stackK (StackLayout.new (setupColumns trace.shape)) (setupOf trace program) .address)
      (digitsAt trace.shape t) = (memPoly trace.shape.logMemory (Pi1.Complete.Core.Quot.honestAddress
        trace.shape.logMemory)).eval t := by
  rw [stackK_address trace program hlm, C1.digitsAt_eq_digitsE]
  exact mleB_bCoefficients _ _ Array.size_ofFn (C1.logMemory_le_digits trace.shape) t

/-- **Slot `s` of the tuples at `t`.** -/
theorem slot_eval (hlm : trace.shape.logMemory ≤ trace.shape.logBytecode + 4) {s : ℕ} (hs : s < 16)
    (hlb : trace.shape.logBytecode ≤ tDigits trace.shape) (t : E) :
    mleB (Array.ofFn (n := 2 ^ trace.shape.logBytecode) fun k ↦
        (stackK (StackLayout.new (setupColumns trace.shape)) (setupOf trace program) .bytecodeTuple).getD
          (s + 16 * k.val) 0) (digitsAt trace.shape t) =
      (memPoly trace.shape.logBytecode
        ((Pi1.Complete.Core.Quot.honestSlots trace.shape.logBytecode program).getD s #[])).eval t := by
  have hB : (slotB trace.shape program s).size = 2 ^ trace.shape.logBytecode := by
    unfold slotB; rw [Pi1.Stack.bCoefficients_size, Array.size_ofFn]
  have harr : (Array.ofFn (n := 2 ^ trace.shape.logBytecode) fun k ↦
      (stackK (StackLayout.new (setupColumns trace.shape)) (setupOf trace program) .bytecodeTuple).getD
        (s + 16 * k.val) 0) = slotB trace.shape program s := by
    rw [stackK_tuple trace program hlm]
    refine Array.ext (by rw [Array.size_ofFn, hB]) fun k h1 h2 ↦ ?_
    have hk : k < 2 ^ trace.shape.logBytecode := by simpa using h1
    have hlt : s + 16 * k < 2 ^ (trace.shape.logBytecode + 4) := by rw [pow_add]; omega
    have hm : (s + 16 * k) % 16 = s := by omega
    have hd : (s + 16 * k) / 16 = k := by omega
    simp only [Array.getElem_ofFn]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp only [hlt, ↓reduceDIte, Option.getD_some, hm, hd]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
  rw [harr, C1.digitsAt_eq_digitsE, Pi1.Complete.Core.Quot.honestSlots_getD _ program hs]
  unfold slotB
  rw [mleB_bCoefficients _ _ Array.size_ofFn hlb t]
  congr 3
  exact congrArg Array.ofFn (funext fun i ↦ (tupleSlotOf_eq program s i.val).symm)

end Setup

section C1

variable {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Bytes}

/-- **The memory's limb `k` at `t`.** -/
theorem memAt_eval (hF : TraceFacts trace program publicInput) (c2 : C2Data) (t : E) {k : ℕ} (hk : k < 4) :
    memoryAt trace.shape (c1Of trace) (digitsAt trace.shape t) k =
      (memPoly trace.shape.logMemory (novelK trace.shape.logMemory (trace.memory.getD k #[]))).eval t := by
  rw [← memory_value trace program c2 k, C1.hst_c1]
  exact C1.hmem_honest hF t hk

theorem c1_bytecodeFinal_mem (s : Shape) : (Column.bytecodeFinal, s.logBytecode, false) ∈ c1Columns s := by
  unfold c1Columns
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- **The bytecode's final counts at `t`.** -/
theorem finalAt_eval (hF : TraceFacts trace program publicInput) (c2 : C2Data) (t : E)
    (hlb : trace.shape.logBytecode ≤ tDigits trace.shape) :
    bytecodeFinalAt trace.shape (c1Of trace) (digitsAt trace.shape t) =
      (memPoly trace.shape.logBytecode (novelK trace.shape.logBytecode trace.bytecodeFinal)).eval t := by
  rw [← bytecodeFinal_value trace program c2, C1.hst_c1, C1.digitsAt_eq_digitsE]
  exact C1.c1_read trace (fun _ _ hm ↦ c1_bytecodeFinal hm) (c1_bytecodeFinal_mem _) trace.bytecodeFinal rfl
    hF.bytecodeFinal_size hlb t

end C1

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.address_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.address_eval

/-- info: 'Pi1.Complete.Core.Assemble.slot_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.slot_eval

/-- info: 'Pi1.Complete.Core.Assemble.finalAt_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.finalAt_eval
