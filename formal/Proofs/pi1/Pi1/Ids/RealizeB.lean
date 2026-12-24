-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsReal/Realize.lean (`kvRealizesK`): the boundary blocks and the
-- assembly, on `hdOf` and `KeccakVm.KeccakIsa.boundary`.
module

public import Pi1.Ids.Realize

@[expose] public section

/-!
# The heap read off `C1` realizes the Keccak VM's bus: the boundary and the assembly

The memory's, the bytecode's and the state boundary's tuples of `hdOf` are the instance's boundary rows
(`memPush_eq`, `memPull_eq`, `bcPush_eq`, `bcPull_eq`, `init_eq`, `fin_eq`; the program's entries by
`entry_instrOf`), and **`hdOf_realizes`** assembles them with the tables' (`tableSide_perm`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Stack
open Lv42.Protocol (Side M3Instance)

/-! ## The separators and the entries -/

theorem channelSep_mem_pull : Lv42.Arithmetization.channelSep Lv42.Arithmetization.MemPull.toRaw = g := by
  unfold Lv42.Arithmetization.channelSep
  split_ifs with h1 h2
  · exact absurd h1 (by decide)
  · exact pow_one g
  · exact absurd (Or.inl rfl) h2
  · exact absurd (Or.inl rfl) h2

theorem channelSep_state_pull : Lv42.Arithmetization.channelSep Lv42.Arithmetization.StatePull.toRaw = 1 := by
  unfold Lv42.Arithmetization.channelSep
  split_ifs with h
  · exact pow_zero _
  all_goals exact absurd (Or.inl rfl) h

set_option maxRecDepth 100000 in
theorem addressOfIndex_two : addressOfIndex 2 = Spec.Pi1.sepBytecode := by decide +kernel

theorem channelSep_bc_push :
    Lv42.Arithmetization.channelSep Lv42.Arithmetization.BytecodePush.toRaw = Spec.Pi1.sepBytecode := by
  unfold Lv42.Arithmetization.channelSep
  split_ifs with h1 h2 h3
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact addressOfIndex_two
  · exact absurd (Or.inr rfl) h3

theorem channelSep_bc_pull :
    Lv42.Arithmetization.channelSep Lv42.Arithmetization.BytecodePull.toRaw = Spec.Pi1.sepBytecode := by
  unfold Lv42.Arithmetization.channelSep
  split_ifs with h1 h2 h3
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact addressOfIndex_two
  · exact absurd (Or.inl rfl) h3

set_option linter.unusedSimpArgs false in
/-- **The Spec's entry is the instance's**, slot by slot. -/
theorem entry_instrOf (ins : Spec.KeccakVm.Instr) (k : ℕ) (hk : k < 8) :
    (Spec.KeccakVm.entry ins).getD k 0 = (KeccakVm.entry (KeccakVmProofs.instrOf ins))[k] := by
  cases ins with
  | deref o1 o2 o3 mode =>
    cases mode <;> interval_cases k <;>
      simp [Spec.KeccakVm.entry, KeccakVm.entry, Lv42.Arithmetization.entry, KeccakVmProofs.instrOf,
        KeccakVmProofs.derefModeOf, Spec.KeccakVm.derefFlags, Lv42.Arithmetization.derefFlags,
        Spec.KeccakVm.Opcode.code, Spec.KeccakVm.Opcode.index, Spec.KeccakVm.gk, Lv42.Parameters.Opcode.code,
        addressOfIndex]
  | _ =>
    interval_cases k <;>
      simp [Spec.KeccakVm.entry, KeccakVm.entry, Lv42.Arithmetization.entry, KeccakVmProofs.instrOf,
        Spec.KeccakVm.Opcode.code, Spec.KeccakVm.Opcode.index, Spec.KeccakVm.gk, Lv42.Parameters.Opcode.code,
        KeccakVm.Opcode.code, addressOfIndex, E.limb]

/-! ## The instance's columns of the boundary -/

section Boundary

variable (D : Dep) (hp : D.program.Valid) (s : St4) (c : Stk)

theorem column_memCol (i : Fin 4) (y : Fin (2 ^ (instK D hp s).κ (KeccakVm.KeccakIsa.memCol i))) :
    ((instK D hp s).column (stackK D hp s c) (KeccakVm.KeccakIsa.memCol i)).values.get y =
      c1Val D.shape c (.memory i.val) (sizesK D s).logMem y.val := by
  refine (column_kvStack (KeccakVmProofs.progOf D.program hp) (sizesK D s) D.shape c _ _).trans ?_
  simp [kvColumn, KeccakVm.KeccakIsa.memCol, c1Val]

theorem column_bfcnt (y : Fin (2 ^ (instK D hp s).κ KeccakVm.KeccakIsa.bfcntCol)) :
    ((instK D hp s).column (stackK D hp s c) KeccakVm.KeccakIsa.bfcntCol).values.get y =
      c1Val D.shape c .bytecodeFinal D.program.logSize y.val := by
  refine (column_kvStack (KeccakVmProofs.progOf D.program hp) (sizesK D s) D.shape c _ _).trans ?_
  simp [kvColumn, KeccakVm.KeccakIsa.bfcntCol, c1Val, KeccakVmProofs.progOf]

theorem logMem_eq (hs : D.shape ∈ Security.Pi1.shapes) : (sizesK D s).logMem = D.shape.logMemory := by
  have := (smallShape_of hs).2.2.2.2.2
  simp [sizesK, sizesOf]; omega

theorem encodeSlots_getD (ins : Spec.KeccakVm.Instr) (k : ℕ) :
    (Spec.KeccakVm.encodeSlots ins).getD k 0 = ([0, 0, 0] ++ Spec.KeccakVm.entry ins ++ [0, 0, 0, 0, 0]).getD k 0 := by
  unfold Spec.KeccakVm.encodeSlots
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, ← Array.getElem?_toList]
  simp

/-- The program's tuple slot `k` at instruction `x`: slot `3 + j` is the entry's `j`. -/
theorem tupleSlot_entry {x : ℕ} (hx : x < 2 ^ D.program.logSize) {k : ℕ} (hk3 : 3 ≤ k) (hk : k < 11) :
    tupleSlot D.program k x =
      (KeccakVm.entry ((KeccakVmProofs.progOf D.program hp).code ⟨x, hx⟩))[k - 3]'(by omega) := by
  have hxs : x < D.program.code.size := by rw [hp.1]; exact hx
  have e1 : (D.program.tuples.getD x #[]).getD k 0 = (Spec.KeccakVm.encodeSlots D.program.code[x]).getD k 0 := by
    simp [Program.tuples, Array.getD_eq_getD_getElem?, hxs]
  have e2 : ∀ ins : Spec.KeccakVm.Instr,
      (Spec.KeccakVm.encodeSlots ins).getD k 0 = (Spec.KeccakVm.entry ins).getD (k - 3) 0 := by
    intro ins
    have hl : (Spec.KeccakVm.entry ins).length = 8 := by cases ins <;> rfl
    rw [encodeSlots_getD, List.append_assoc, List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append _ _ _ _ (by simp only [List.length_cons, List.length_nil]; rw [hl]; omega)]
    simp
  unfold tupleSlot
  simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, ↓reduceIte]
  rw [e1, e2, entry_instrOf _ _ (by omega)]
  rfl

end Boundary

/-! ## The boundary rows -/

section Rows

variable (D : Dep) (hp : D.program.Valid) (s : St4) (c : Stk)

/-- The instance's boundary blocks. -/
abbrev bnd : List (Lv42.Protocol.BoundaryBlock (instK D hp s).toShape) :=
  KeccakVm.KeccakIsa.boundary (KeccakVmProofs.progOf D.program hp) (sizesK D s)

/-- The program's entries as boundary coordinates. -/
abbrev bndEntries : List (Lv42.Protocol.Coord (instK D hp s).toShape (KeccakVmProofs.progOf D.program hp).logSize) :=
  (List.finRange 8).map fun k ↦ .known (KeccakVm.KeccakIsa.entryColumn (KeccakVmProofs.progOf D.program hp) k)

/-- **The instance's boundary block `i`**, written out (`KeccakVm.KeccakIsa.boundary`). -/
def bndAt : Fin 6 → Lv42.Protocol.BoundaryBlock (instK D hp s).toShape
  | ⟨0, _⟩ => ⟨0, .push, KeccakVm.KeccakIsa.coords [.const (Lv42.Arithmetization.channelSep
      Lv42.Arithmetization.StatePush.toRaw), .const 1, .const 1]⟩
  | ⟨1, _⟩ => ⟨(sizesK D s).logMem, .push, KeccakVm.KeccakIsa.coords [.const (Lv42.Arithmetization.channelSep
      Lv42.Arithmetization.MemPush.toRaw), .known (Lv42.Protocol.idxColumn (sizesK D s).logMem), .const 1,
      .committed (KeccakVm.KeccakIsa.memCol 0) rfl, .committed (KeccakVm.KeccakIsa.memCol 1) rfl,
      .committed (KeccakVm.KeccakIsa.memCol 2) rfl]⟩
  | ⟨2, _⟩ => ⟨(KeccakVmProofs.progOf D.program hp).logSize, .push, KeccakVm.KeccakIsa.coords
      ([.const (Lv42.Arithmetization.channelSep Lv42.Arithmetization.BytecodePush.toRaw),
        .known (Lv42.Protocol.idxColumn (KeccakVmProofs.progOf D.program hp).logSize), .const 1] ++
        bndEntries D hp s)⟩
  | ⟨3, _⟩ => ⟨0, .pull, KeccakVm.KeccakIsa.coords [.const (Lv42.Arithmetization.channelSep
      Lv42.Arithmetization.StatePull.toRaw), .const (KeccakVmProofs.progOf D.program hp).finalPc, .const 1]⟩
  | ⟨4, _⟩ => ⟨(sizesK D s).logMem, .pull, KeccakVm.KeccakIsa.coords [.const (Lv42.Arithmetization.channelSep
      Lv42.Arithmetization.MemPull.toRaw), .known (Lv42.Protocol.idxColumn (sizesK D s).logMem),
      .committed (KeccakVm.KeccakIsa.memCol 3) rfl, .committed (KeccakVm.KeccakIsa.memCol 0) rfl,
      .committed (KeccakVm.KeccakIsa.memCol 1) rfl, .committed (KeccakVm.KeccakIsa.memCol 2) rfl]⟩
  | ⟨5, _⟩ => ⟨(KeccakVmProofs.progOf D.program hp).logSize, .pull, KeccakVm.KeccakIsa.coords
      ([.const (Lv42.Arithmetization.channelSep Lv42.Arithmetization.BytecodePull.toRaw),
        .known (Lv42.Protocol.idxColumn (KeccakVmProofs.progOf D.program hp).logSize),
        .committed KeccakVm.KeccakIsa.bfcntCol rfl] ++ bndEntries D hp s)⟩

theorem bnd_push : (bnd D hp s).filter (fun b ↦ decide (b.side = .push)) =
    [bndAt D hp s 0, bndAt D hp s 1, bndAt D hp s 2] := rfl

theorem bnd_pull : (bnd D hp s).filter (fun b ↦ decide (b.side = .pull)) =
    [bndAt D hp s 3, bndAt D hp s 4, bndAt D hp s 5] := rfl

theorem rows_of (b : Lv42.Protocol.BoundaryBlock (instK D hp s).toShape) (f : ℕ → Vector K 16)
    (h : ∀ x < 2 ^ b.κ, Heap.boundaryRow (instK D hp s) (stackK D hp s c) b x = f x) :
    Heap.boundaryRows (instK D hp s) (stackK D hp s c) b = (List.range (2 ^ b.κ)).map f := by
  rw [← Heap.map_boundaryRow]
  exact List.map_congr_left fun x hx ↦ h x (List.mem_range.mp hx)

set_option linter.unusedSimpArgs false in
theorem init_row : Heap.boundaryRows (instK D hp s) (stackK D hp s c) (bndAt D hp s 0) = [initK] := by
  rw [rows_of D hp s c _ (fun _ ↦ initK) fun x hx ↦ ?_]
  · show (List.range (2 ^ 0)).map _ = _
    rfl
  · have hx0 : x < 2 ^ (bndAt D hp s 0).κ := hx
    unfold Heap.boundaryRow
    simp only [hx0, ↓reduceDIte]
    apply Vector.ext
    intro k hk
    interval_cases k <;> simp [bndAt, KeccakVm.KeccakIsa.coords, M3Instance.coordCell, Vector.getElem_map, initK, sepStateK]

set_option linter.unusedSimpArgs false in
theorem fin_row (hlb : D.program.logSize = D.shape.logBytecode) :
    Heap.boundaryRows (instK D hp s) (stackK D hp s c) (bndAt D hp s 3) = [finK D.shape] := by
  rw [rows_of D hp s c _ (fun _ ↦ finK D.shape) fun x hx ↦ ?_]
  · show (List.range (2 ^ 0)).map _ = _
    rfl
  · have hx0 : x < 2 ^ (bndAt D hp s 3).κ := hx
    unfold Heap.boundaryRow
    simp only [hx0, ↓reduceDIte]
    apply Vector.ext
    intro k hk
    interval_cases k <;> simp [bndAt, KeccakVm.KeccakIsa.coords, M3Instance.coordCell, Vector.getElem_map, finK, channelSep_state_pull, sepStateK_eq, KeccakVm.Program.finalPc,
      KeccakVmProofs.progOf, hlb]

set_option linter.unusedSimpArgs false in
theorem memPush_row (hs : D.shape ∈ Security.Pi1.shapes) :
    Heap.boundaryRows (instK D hp s) (stackK D hp s c) (bndAt D hp s 1) =
      (List.range (2 ^ D.shape.logMemory)).map (memTupleK D.shape c 1) := by
  have hκ : (bndAt D hp s 1).κ = D.shape.logMemory := logMem_eq D s hs
  rw [rows_of D hp s c _ (memTupleK D.shape c 1) fun x hx ↦ ?_, hκ]
  have hx0 : x < 2 ^ (bndAt D hp s 1).κ := hx
  unfold Heap.boundaryRow
  simp only [hx0, ↓reduceDIte]
  apply Vector.ext
  intro k hk
  interval_cases k <;> simp [bndAt, KeccakVm.KeccakIsa.coords, M3Instance.coordCell, Vector.getElem_map, memTupleK, sepMemK, column_memCol D hp s c, logMem_eq D s hs,
    Lv42.Protocol.idxColumn, LeanVM.Protocol.powersTable] <;> rfl

end Rows

end Pi1.Ids

end

/-- info: 'Pi1.Ids.entry_instrOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.entry_instrOf
