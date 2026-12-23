module

public import Spec.KeccakVm.Isa

/-!
# The Keccak VM: the machine

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.KeccakVm

open LeanVM.Parameters

/-- **A machine state**. STUB(WP-S3) -/
structure State where
  pc : Nat
  fp : Nat
  memory : Array K
  deriving Inhabited

/-- One step, `none` on a fault. STUB(WP-S3) -/
opaque step (program : Program) (state : State) : Option State

end Spec.KeccakVm

end
