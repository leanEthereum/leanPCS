module

public import Spec.Pi2.Circuit

/-!
# π2: the compiler

`crates/leanvm/rec/src/circuit/{compile,layout,plan,units,keccak8,keccak32}.rs`: π1's recorded graph compiled into
π2's circuit, rows of 8 or 32, `bit_fused` units, π1's claims hashed by `h40("leanPCS-claim", ·)` into five-limb
ports, constant-free, the setup committing `σ` alone.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi2

/-- The circuit compiled from π1's graph (`compile`). STUB(WP-S4) -/
opaque compile (rows : Rows) (graph : Evm.Graph) : Circuit

end Spec.Pi2

end
