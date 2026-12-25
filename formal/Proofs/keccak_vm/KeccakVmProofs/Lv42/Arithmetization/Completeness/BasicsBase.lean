/-
  Lv42.Arithmetization.Completeness.BasicsBase

  Adapted from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch mumbai, commit
  f0393df4, file lean_vm/LeanVM/Arithmetization/Completeness/Basics.lean. MIT OR Apache-2.0; see
  AGENTS.md. `LeanVM` renamed `Lv42`.

  What the completeness witness and the hand-built `SatisfiedBy` witness share: a typed row as a
  raw row, a table's interactions read through its row circuit, and the constraints of the
  components that have none.

  This module is its instruction-set-independent part (shared by the Keccak VM), with
  every name kept; the rest of the upstream module is not ported.
-/

module

public import KeccakVmProofs.Lv42.Arithmetization.Boundary
public import KeccakVmProofs.Lv42.Arithmetization.Tables.Xor
public import KeccakVmProofs.Lv42.Arithmetization.Tables.MulNative
public import KeccakVmProofs.Lv42.Arithmetization.Tables.SetConstant
public import KeccakVmProofs.Lv42.Arithmetization.Tables.Deref
public import KeccakVmProofs.Lv42.Arithmetization.Tables.Jump
public import Clean.Air.FlatEnsemble
public import KeccakVmProofs.Lv42.Arithmetization.Flat

@[expose] public section

/-!
# Shared vocabulary of the completeness witness

The row-generic facts of the tables' rows.

* `rawRow` writes a typed row as the raw row Clean's tables hold (`toElements`), of the row
  type's width (`rawRow_size`).
* `jump_constraints_iff`: the constraints of a `JUMP` row are exactly the two residuals of its
  local witnesses `w` and `b`; only the `JUMP` table asserts anything (`tables.rs:729-736`).

## Wrong readings excluded

* A raw row is the typed row's elements and nothing more: the `JUMP` table's two local
  witnesses are not part of it; they are the slots after the row's columns.
-/

namespace Lv42.Arithmetization

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode
open Lv42.Parameters Lv42.Semantics
open Air.Flat (Component)
open Lv42.Flat (EnsembleWitness component)

/-! ## Raw rows -/

/-- A typed row as a raw row: its elements, in column order. -/
def rawRow {Row : TypeMap} [ProvableType Row] (r : Row K) : Array K := (toElements r).toArray

/-- A raw row has the row type's width. -/
theorem rawRow_size {Row : TypeMap} [ProvableType Row] (r : Row K) :
    (rawRow r).size = size Row :=
  Vector.size_toArray _

/-! ## The `JUMP` table's constraints -/

/-- The `JUMP` row circuit's constraints, generically: they are exactly the two residuals of the
local witnesses `w` and `b`, at slots `n` and `n + 1`. -/
theorem jump_constraints_iff (x : Var JumpRow K) (env : Environment K) (n : ℕ) (r : JumpRow K)
    (hx : eval env x = r) (w b : K) (hw : env.get n = w) (hb : env.get (n + 1) = b) :
    ((jumpTable.main x).operations n).ConstraintsHold env ↔
      b + r.vcond * w = 0 ∧ r.vcond * (b + 1) = 0 := by
  subst hx
  obtain ⟨pc, fp, oc, od, of, vcond, vpc, vfp, rc, rd, rf, rbc⟩ := x
  dsimp only [jumpTable]
  simp only [circuit_norm, memRead, bytecodeRead, -BitVec.reduceNeg]
  constructor
  · intro h
    have h1 := h _ (Or.inl rfl)
    have h2 := h _ (Or.inr rfl)
    simp only [Expression.eval, hw, hb] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ e (rfl | rfl)
    · simp only [Expression.eval, hw, hb, h1]
    · simp only [Expression.eval, hb, h2]

end Lv42.Arithmetization
