-- Ported (WP-K) from `formal/Lv42/Lv42/Protocol/FixedColumns.lean` (the leanerVM-`mumbai`-based tree) onto leanVM
-- `3f48028f`'s pins and Clean `b41c196b`.
/-
  Lv42.Protocol.FixedColumns

  Adapted from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch mumbai, commit
  f0393df4, file lean_vm/LeanVM/Protocol/FixedColumns.lean. MIT OR Apache-2.0; see AGENTS.md.
  `LeanVM` renamed `Lv42`.

  Public index and bytecode columns and their native multilinear evaluations.
-/

module

public import LeanVM.Protocol.Field
public import LeanVM.Protocol.ToCompPoly.BitProductTable
public import LeanVM.Protocol.ToCompPoly.Multilinear
public import KeccakVmProofs.Lv42.Arithmetization.Bytecode

/-!
# Fixed public columns

The two columns both parties know, at leanVM revision
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`.

* **The index column** holds the address `g ^ i` at cell `i`. It is the geometric table of
  `ToCompPoly/BitProductTable.lean` at the generator, so its extension is a product of one
  factor per coordinate, `∏_k (1 + ζ_k (1 + g^(2^k)))` in characteristic two
  (specification §6.5, `doc/leanvm/body/06-bus-interactions.tex:98-103`).
* **The bytecode column** is the program as one table on `logSize + 4` variables: the
  instruction index in the low `logSize` coordinates, the slot in the high four, low bit first.
  The layout follows specification §8.1
  (`doc/leanvm/body/08-end-to-end-protocol.tex:4-25`) and
  `crates/leanvm_core/src/leaf.rs:543-577`; the Rust verifier evaluates the same table at
  `(zeta, alpha)` (`crates/verifier/src/bus.rs:140-146`, with `bytecode.rs:100-134`; the
  prover-side `bytecode_claim`, `leaf.rs:627-637` at `a386121f`, is removed at `127510d1`), and so
  does the second verifier (`python-verifier/verifier.py:549-558`). The content of a slot is
  `encodeSlots`, the one definition of the encoding, zero slots included.

Every index of the program is encoded, the last one too: the column knows no sentinel. These
are equalities about the columns' extensions; no theorem here proves that the Rust computes
them.

This module names the program, so it imports the bytecode encoding. It belongs with the leanISA
instance and the compiled verifier; no phase of the oracle protocol imports it.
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

/-! ## The bytecode column -/

end
end Lv42.Protocol
