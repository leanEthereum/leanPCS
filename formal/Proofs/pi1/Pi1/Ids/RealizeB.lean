-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- formal/legacy/UniKeccakSound/UniKeccakSound/IdsReal/Realize.lean (`kvRealizesK`): the boundary blocks and the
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

theorem channelSep_bc_push :
    Lv42.Arithmetization.channelSep Lv42.Arithmetization.BytecodePush.toRaw = sepBytecode := by
  unfold Lv42.Arithmetization.channelSep
  split_ifs with h1 h2 h3
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · decide
  · exact absurd (Or.inr rfl) h3

theorem channelSep_bc_pull :
    Lv42.Arithmetization.channelSep Lv42.Arithmetization.BytecodePull.toRaw = sepBytecode := by
  unfold Lv42.Arithmetization.channelSep
  split_ifs with h1 h2 h3
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · decide
  · exact absurd (Or.inl rfl) h3

/-- **The Spec's entry is the instance's**, slot by slot. -/
theorem entry_instrOf (ins : Spec.KeccakVm.Instr) (k : ℕ) (hk : k < 8) :
    (Spec.KeccakVm.entry ins).getD k 0 = (KeccakVm.entry (KeccakVmProofs.instrOf ins))[k] := by
  cases ins with
  | deref o1 o2 o3 mode => cases mode <;> interval_cases k <;> rfl
  | _ => interval_cases k <;> rfl

/-! ## The instance's columns of the boundary -/

section Boundary

variable (D : Dep) (hp : D.program.Valid) (s : St4) (c : Stk)

theorem column_memCol (i : Fin 4) (y : Fin (2 ^ (instK D hp s).κ (KeccakVm.KeccakIsa.memCol i))) :
    ((instK D hp s).column (stackK D hp s c) (KeccakVm.KeccakIsa.memCol i)).values.get y =
      c1Val D.shape c (.memory i.val) (sizesK D s).logMem y.val := by
  rw [column_kvStack]
  simp [kvColumn, KeccakVm.KeccakIsa.memCol, c1Val]

theorem column_bfcnt (y : Fin (2 ^ (instK D hp s).κ KeccakVm.KeccakIsa.bfcntCol)) :
    ((instK D hp s).column (stackK D hp s c) KeccakVm.KeccakIsa.bfcntCol).values.get y =
      c1Val D.shape c .bytecodeFinal D.program.logSize y.val := by
  rw [column_kvStack]
  simp [kvColumn, KeccakVm.KeccakIsa.bfcntCol, c1Val, KeccakVmProofs.progOf]

theorem logMem_eq (hs : D.shape ∈ Security.Pi1.shapes) : (sizesK D s).logMem = D.shape.logMemory := by
  have := (smallShape_of hs).2.2.2.2.2
  simp [sizesK, sizesOf]; omega

/-- The program's tuple slot `k` at instruction `x`: slot `3 + j` is the entry's `j`. -/
theorem tupleSlot_entry {x : ℕ} (hx : x < 2 ^ D.program.logSize) {k : ℕ} (hk3 : 3 ≤ k) (hk : k < 11) :
    tupleSlot D.program k x =
      (KeccakVm.entry ((KeccakVmProofs.progOf D.program hp).code ⟨x, hx⟩))[k - 3]'(by omega) := by
  have hxs : x < D.program.code.size := by rw [hp.1]; exact hx
  have e1 : (D.program.tuples.getD x #[]).getD k 0 = (Spec.KeccakVm.encodeSlots D.program.code[x]).getD k 0 := by
    simp [Program.tuples, Array.getD_eq_getD_getElem?, hxs]
  have e2 : ∀ ins : Spec.KeccakVm.Instr,
      (Spec.KeccakVm.encodeSlots ins).getD k 0 = (Spec.KeccakVm.entry ins).getD (k - 3) 0 := by
    intro ins; interval_cases k <;> cases ins <;> rfl
  unfold tupleSlot
  simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, ↓reduceIte]
  rw [e1, e2, entry_instrOf _ _ (by omega)]
  rfl

end Boundary

end Pi1.Ids

end

/-- info: 'Pi1.Ids.entry_instrOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.entry_instrOf
