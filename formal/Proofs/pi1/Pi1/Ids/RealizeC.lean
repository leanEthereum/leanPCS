-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- formal/legacy/UniKeccakSound/UniKeccakSound/IdsReal/Realize.lean (`kvRealizesK`): the remaining boundary rows and
-- the assembly.
module

public import Pi1.Ids.RealizeB

@[expose] public section

/-!
# `hdOf_realizes`

The memory's pull rows and the bytecode's rows are the instance's (`memPull_row`, `bcPush_row`, `bcPull_row`), and
**`hdOf_realizes`**: the heap read off `C1` realizes the Keccak VM's bus where the copies hold.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Stack
open Lv42.Protocol (Side M3Instance)

section Rows

variable (D : Dep) (hp : D.program.Valid) (s : St4) (c : Stk)

set_option linter.unusedSimpArgs false in
theorem memPull_row (hs : D.shape ∈ Security.Pi1.shapes) :
    Heap.boundaryRows (instK D hp s) (stackK D hp s c) (bndAt D hp s 4) =
      (List.range (2 ^ D.shape.logMemory)).map
        (fun x ↦ memTupleK D.shape c (c1Val D.shape c (.memory 3) D.shape.logMemory x) x) := by
  have hκ : (bndAt D hp s 4).κ = D.shape.logMemory := logMem_eq D s hs
  rw [rows_of D hp s c _ _ fun x hx ↦ ?_, hκ]
  have hx0 : x < 2 ^ (bndAt D hp s 4).κ := hx
  unfold Heap.boundaryRow
  simp only [hx0, ↓reduceDIte]
  apply Vector.ext
  intro k hk
  interval_cases k <;> simp [bndAt, KeccakVm.KeccakIsa.coords, M3Instance.coordCell, Vector.getElem_map, memTupleK, sepMemK, column_memCol D hp s c, logMem_eq D s hs, Fin.val_cast,
    Lv42.Protocol.idxColumn, LeanVM.Protocol.powersTable, channelSep_mem_pull, channelSep_mem]

theorem tupleSlot_tail {x : ℕ} (hx : x < 2 ^ D.program.logSize) {k : ℕ} (hk11 : 11 ≤ k) (hk : k < 16) :
    tupleSlot D.program k x = 0 := by
  have hxs : x < D.program.code.size := by rw [hp.1]; exact hx
  have e1 : (D.program.tuples.getD x #[]).getD k 0 = (Spec.KeccakVm.encodeSlots D.program.code[x]).getD k 0 := by
    simp [Program.tuples, Array.getD_eq_getD_getElem?, hxs]
  have e2 : ∀ ins : Spec.KeccakVm.Instr, (Spec.KeccakVm.encodeSlots ins).getD k 0 = 0 := by
    intro ins
    have hl : (Spec.KeccakVm.entry ins).length = 8 := by cases ins <;> rfl
    rw [encodeSlots_getD, List.getD_append_right _ _ _ _ (by simp; rw [hl]; omega)]
    simp only [List.length_append, hl, List.length_cons, List.length_nil]
    interval_cases k <;> rfl
  unfold tupleSlot
  simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, ↓reduceIte]
  rw [e1, e2]

theorem bcCoords (i : Fin 6) (hi : i = 2 ∨ i = 5) {k : ℕ} (h3 : 3 ≤ k) (h11 : k < 11) :
    (bndAt D hp s i).coords[k]'(by omega) =
      .known (KeccakVm.KeccakIsa.entryColumn (KeccakVmProofs.progOf D.program hp) ⟨k - 3, by omega⟩) := by
  rcases hi with rfl | rfl <;>
  · simp only [bndAt, KeccakVm.KeccakIsa.coords, Vector.getElem_ofFn,
      List.getElem_cons_succ, List.getElem_cons_zero]
    rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map, List.getElem_finRange]
    simp

theorem bcCoordsTail (i : Fin 6) (hi : i = 2 ∨ i = 5) {k : ℕ} (h11 : 11 ≤ k) (h16 : k < 16) :
    (bndAt D hp s i).coords[k]'h16 = .const 0 := by
  rcases hi with rfl | rfl <;>
  · simp only [bndAt, KeccakVm.KeccakIsa.coords, Vector.getElem_ofFn,
      List.getElem_cons_succ, List.getElem_cons_zero]
    rw [List.getD_eq_default _ _ (by simp; omega)]

/-- A bytecode boundary row's slots `3 …` are the program's tuple slots. -/
theorem bc_slot (i : Fin 6) (hi : i = 2 ∨ i = 5) {x : ℕ} (hx : x < 2 ^ (bndAt D hp s i).κ)
    (hxl : x < 2 ^ D.program.logSize) (cnt : K) {k : ℕ} (h3 : 3 ≤ k) (h16 : k < 16) :
    (Heap.boundaryRow (instK D hp s) (stackK D hp s c) (bndAt D hp s i) x)[k] = (bcTupleK D cnt x)[k] := by
  unfold Heap.boundaryRow
  simp only [hx, ↓reduceDIte, Vector.getElem_map, bcTupleK, Vector.getElem_ofFn, show k ≠ 2 by omega,
    ↓reduceIte, add_zero]
  by_cases h11 : k < 11
  · rw [bcCoords D hp s i hi h3 h11, tupleSlot_entry D hp hxl h3 h11]
    simp [M3Instance.coordCell, KeccakVm.KeccakIsa.entryColumn]
  · rw [bcCoordsTail D hp s i hi (by omega) h16, tupleSlot_tail D hp hxl (by omega) h16]
    rfl

set_option linter.unusedSimpArgs false in
theorem bcPush_row (hlb : D.program.logSize = D.shape.logBytecode) :
    Heap.boundaryRows (instK D hp s) (stackK D hp s c) (bndAt D hp s 2) =
      (List.range (2 ^ D.shape.logBytecode)).map (bcTupleK D 1) := by
  have hκ : (bndAt D hp s 2).κ = D.shape.logBytecode := hlb
  rw [rows_of D hp s c _ _ fun x hx ↦ ?_, hκ]
  have hxl : x < 2 ^ D.program.logSize := hx
  apply Vector.ext
  intro k hk
  by_cases h3 : 3 ≤ k
  · exact bc_slot D hp s c 2 (Or.inl rfl) hx hxl 1 h3 hk
  · unfold Heap.boundaryRow
    simp only [hx, ↓reduceDIte, Vector.getElem_map, bcTupleK, Vector.getElem_ofFn]
    interval_cases k <;> simp [bndAt, KeccakVm.KeccakIsa.coords, M3Instance.coordCell, Vector.getElem_map, tupleSlot, channelSep_bc_push, Spec.KeccakVm.gk,
      Lv42.Protocol.idxColumn, LeanVM.Protocol.powersTable, KeccakVmProofs.progOf]

set_option linter.unusedSimpArgs false in
theorem bcPull_row (hlb : D.program.logSize = D.shape.logBytecode) :
    Heap.boundaryRows (instK D hp s) (stackK D hp s c) (bndAt D hp s 5) =
      (List.range (2 ^ D.shape.logBytecode)).map
        (fun x ↦ bcTupleK D (c1Val D.shape c .bytecodeFinal D.shape.logBytecode x) x) := by
  have hκ : (bndAt D hp s 5).κ = D.shape.logBytecode := hlb
  rw [rows_of D hp s c _ _ fun x hx ↦ ?_, hκ]
  have hxl : x < 2 ^ D.program.logSize := hx
  apply Vector.ext
  intro k hk
  by_cases h3 : 3 ≤ k
  · exact bc_slot D hp s c 5 (Or.inr rfl) hx hxl _ h3 hk
  · unfold Heap.boundaryRow
    simp only [hx, ↓reduceDIte, Vector.getElem_map, bcTupleK, Vector.getElem_ofFn]
    interval_cases k <;> simp [bndAt, KeccakVm.KeccakIsa.coords, M3Instance.coordCell, Vector.getElem_map, tupleSlot, channelSep_bc_pull, Spec.KeccakVm.gk,
      Lv42.Protocol.idxColumn, LeanVM.Protocol.powersTable, KeccakVmProofs.progOf, column_bfcnt D hp s c, hlb, Fin.val_cast]

end Rows

/-! ## The assembly -/

section Assembly

variable (D : Dep) (hp : D.program.Valid) (s : St4) (c : Stk)

/-- The instance's flushes are its six opcode tables'. -/
theorem flushTuples_tables (σ : Side) :
    (instK D hp s).flushTuples (stackK D hp s c) σ =
      (List.finRange 6).flatMap fun t ↦
        Heap.tableTuples (instK D hp s) (stackK D hp s c) (Lv42.Protocol.LeanIsa.opIdx t) σ := by
  rw [Heap.flushTuples_eq, ← Heap.LeanIsa.flatMap_filter_of_nil (fun j : Fin 9 ↦ decide (3 ≤ j.val)) _ _
    (fun j _ hj ↦ ?_), Heap.LeanIsa.finRange_filter, List.flatMap_map]
  · rfl
  · simp only [decide_eq_false_iff_not, not_le] at hj
    rcases j with ⟨_ | _ | _ | j, hj'⟩
    · rfl
    · rfl
    · rfl
    · simp at hj; omega

/-- **The heap's blocks, side by side**: the memory's, the bytecode's, then the tables' as the instance's. -/
theorem heapBlocks_perm (hs : D.shape ∈ Security.Pi1.shapes) (hfit : CountsFit D.shape s.2) (σ : Side) :
    (D.shape.heap.blocks.flatMap fun b ↦ sideTuples σ (blockOfK D (countsNat s) c b)).Perm
      (sideTuples σ (kindBlock D (countsNat s) c (.memory, D.shape.logMemory)) ++
        (sideTuples σ (kindBlock D (countsNat s) c (.bytecode, D.shape.logBytecode)) ++
          (instK D hp s).flushTuples (stackK D hp s c) σ)) := by
  refine (heapSide_perm D hs (countsNat s) c σ).trans ?_
  rw [flushTuples_tables]
  unfold shapeKinds
  simp only [List.cons_append, List.flatMap_cons, List.nil_append]
  refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.flatMap_map]
  exact List.Perm.flatMap_left _ fun t _ ↦ tableSide_perm D hp hs s c hfit t σ

theorem perm_assemble {α : Type} [DecidableEq α] {M B T T' : List α} (a : α) (hT : T.Perm T') :
    ((M ++ (B ++ T)) ++ [a]).Perm (T' ++ ([a] ++ (M ++ (B ++ [])))) := by
  rw [List.perm_iff_count]
  intro v
  simp only [List.count_append, hT.count_eq v, List.append_nil]
  omega

/-- **`realizes`**: where the copies hold, the heap read off `C1` realizes the Keccak VM's bus of `C1`'s stack. -/
theorem hdOf_realizes (hlb : D.program.logSize = D.shape.logBytecode) (hs : D.shape ∈ Security.Pi1.shapes)
    (hcp : CopiesK D s c) : Heap.Realizes (I := instK D hp s) (stackK D hp s c) (hdOf D s c) := by
  have hfit := hcp.1
  constructor
  · have hb := heapBlocks_perm D hp s c hs hfit .push
    have e1 : (hdOf D s c).pushes = (D.shape.heap.blocks.flatMap fun b ↦
        sideTuples .push (blockOfK D (countsNat s) c b)) ++ [initK] := by
      simp only [Heap.HeapData.pushes, Heap.heapPush, Heap.allPush, hdOf, List.flatMap_map]; rfl
    have e2 : (instK D hp s).tuples (stackK D hp s c) .push = (instK D hp s).flushTuples (stackK D hp s c) .push ++
        ([initK] ++ ((List.range (2 ^ D.shape.logMemory)).map (memTupleK D.shape c 1) ++
          ((List.range (2 ^ D.shape.logBytecode)).map (bcTupleK D 1) ++ []))) := by
      show _ ++ (instK D hp s).boundaryTuples (stackK D hp s c) .push = _
      rw [Heap.boundaryTuples_eq, show (instK D hp s).boundary = bnd D hp s from rfl, bnd_push]
      simp only [List.flatMap_cons, List.flatMap_nil, init_row, memPush_row D hp s c hs, bcPush_row D hp s c hlb]
    rw [e1, e2]
    have hm : sideTuples .push (kindBlock D (countsNat s) c (.memory, D.shape.logMemory)) =
        (List.range (2 ^ D.shape.logMemory)).map (memTupleK D.shape c 1) := Heap.LeafBlock.pushes_pair _ _ _
    have hbc : sideTuples .push (kindBlock D (countsNat s) c (.bytecode, D.shape.logBytecode)) =
        (List.range (2 ^ D.shape.logBytecode)).map (bcTupleK D 1) := Heap.LeafBlock.pushes_pair _ _ _
    rw [hm, hbc] at hb
    refine (List.Perm.append_right _ hb).trans ?_
    exact perm_assemble initK (List.Perm.refl _)
  · have hb := heapBlocks_perm D hp s c hs hfit .pull
    have e1 : (hdOf D s c).pulls = (D.shape.heap.blocks.flatMap fun b ↦
        sideTuples .pull (blockOfK D (countsNat s) c b)) ++ [finK D.shape] := by
      simp only [Heap.HeapData.pulls, Heap.heapPull, Heap.allPull, hdOf, List.flatMap_map]; rfl
    have e2 : (instK D hp s).tuples (stackK D hp s c) .pull = (instK D hp s).flushTuples (stackK D hp s c) .pull ++
        ([finK D.shape] ++ ((List.range (2 ^ D.shape.logMemory)).map
          (fun x ↦ memTupleK D.shape c (c1Val D.shape c (.memory 3) D.shape.logMemory x) x) ++
          ((List.range (2 ^ D.shape.logBytecode)).map
            (fun x ↦ bcTupleK D (c1Val D.shape c .bytecodeFinal D.shape.logBytecode x) x) ++ []))) := by
      show _ ++ (instK D hp s).boundaryTuples (stackK D hp s c) .pull = _
      rw [Heap.boundaryTuples_eq, show (instK D hp s).boundary = bnd D hp s from rfl, bnd_pull]
      simp only [List.flatMap_cons, List.flatMap_nil, fin_row D hp s c hlb, memPull_row D hp s c hs,
        bcPull_row D hp s c hlb]
    rw [e1, e2]
    have hm : sideTuples .pull (kindBlock D (countsNat s) c (.memory, D.shape.logMemory)) =
        (List.range (2 ^ D.shape.logMemory)).map
          (fun x ↦ memTupleK D.shape c (c1Val D.shape c (.memory 3) D.shape.logMemory x) x) :=
      Heap.LeafBlock.pulls_pair _ _ _
    have hbc : sideTuples .pull (kindBlock D (countsNat s) c (.bytecode, D.shape.logBytecode)) =
        (List.range (2 ^ D.shape.logBytecode)).map
          (fun x ↦ bcTupleK D (c1Val D.shape c .bytecodeFinal D.shape.logBytecode x) x) :=
      Heap.LeafBlock.pulls_pair _ _ _
    rw [hm, hbc] at hb
    refine (List.Perm.append_right _ hb).trans ?_
    exact perm_assemble (finK D.shape) (List.Perm.refl _)

end Assembly

end Pi1.Ids

end

/-- info: 'Pi1.Ids.hdOf_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.hdOf_realizes
