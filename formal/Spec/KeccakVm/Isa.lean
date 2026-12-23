module

public import Spec.Bytes

/-!
# The Keccak VM: instructions

leanVM `42422001`'s ISA with a `SHA3` table (leanVM `9d50c92a3`), as `legacy/Lv42` states it.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.KeccakVm

/-- **An instruction**. STUB(WP-S3) -/
structure Instr where
  opcode : Nat
  operands : List Nat
  deriving Inhabited, DecidableEq

/-- **A program**: its bytecode. STUB(WP-S3) -/
abbrev Program := Array Instr

end Spec.KeccakVm

end
