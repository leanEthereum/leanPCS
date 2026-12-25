/-
  Lv42.Protocol.FixedColumns

  Adapted from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch mumbai, commit
  f0393df4, file lean_vm/LeanVM/Protocol/FixedColumns.lean. MIT OR Apache-2.0; see AGENTS.md.
  `LeanVM` renamed `Lv42`.

  The public index column.
-/

module

public import LeanVM.Protocol.Field
public import LeanVM.Protocol.ToCompPoly.BitProductTable
public import LeanVM.Protocol.ToCompPoly.Multilinear
public import KeccakVmProofs.Lv42.Arithmetization.Bytecode

/-!
# The fixed index column

The index column both parties know, at leanVM revision
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`: `idxColumn κ` holds the address `g ^ i` at cell `i`.
It is the geometric table of `LeanVM.Protocol.ToCompPoly.BitProductTable` at the generator, so
its extension is a product of one factor per coordinate, `∏_k (1 + ζ_k (1 + g^(2^k)))` in
characteristic two (specification §6.5, `doc/leanvm/body/06-bus-interactions.tex:98-103`).
-/

namespace Lv42.Protocol
open LeanVM.Protocol

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode
open Lv42.Parameters Lv42.Semantics Lv42.Arithmetization
open CompPoly CMlPolynomialEval

@[expose] public section

/-! ## The index column -/

/-- The fixed address column with entry `g ^ i` at Boolean index `i`. -/
def idxColumn (κ : ℕ) : Column κ := ⟨powersTable g κ⟩

end
end Lv42.Protocol
