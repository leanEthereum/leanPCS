module

public import Spec.KeccakVm.Tables

/-!
# The Keccak VM: the statement

`KvHolds`: the program (by its IV) run on the public input halts with a valid execution; what π1 proves.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.KeccakVm

/-- **A witness**: the program's execution, as tables. STUB(WP-S3) -/
structure Witness where
  tables : Tables
  deriving Inhabited

/-- The tables are a valid execution of the program on the public input. STUB(WP-S3) -/
opaque ValidExecution (program : Program) (publicInput : Bytes) (witness : Witness) : Prop

/-- **The Keccak VM's statement**: the program whose IV is `programIv` has a valid execution on `publicInput`.
STUB(WP-S3) -/
opaque KvHolds (programIv publicInput : Bytes) (witness : Witness) : Prop

end Spec.KeccakVm

end
