module

public import Spec.KeccakVm.Machine

/-!
# The Keccak VM: the tables

The execution's tables (leanVM's tables plus `SHA3`), as π1 commits them.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.KeccakVm

open LeanVM.Parameters

/-- **The tables** of an execution: each table's rows. STUB(WP-S3) -/
structure Tables where
  rows : Array (Array (Array K))
  deriving Inhabited

end Spec.KeccakVm

end
