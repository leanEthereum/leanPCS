module

public import Security.Frame
public import Spec.Pi1.Record

/-!
# π1-rec4's security statements

Knowledge soundness against `KvHolds` when the block proves π1's three claims; completeness.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Security.Pi1

open Spec

/-- **An extractor**: the Keccak VM's witness from the shape, the public input and the record of the calls.
STUB(WP-Sec) -/
abbrev Extractor : Type := Spec.Pi1.Shape → Bytes → Rpm.Log → Spec.KeccakVm.Witness

/-- The knowledge-soundness bound at `Q` calls. STUB(WP-Sec) -/
opaque ksBound (Q : Nat) : Rat

/-- The completeness bound. STUB(WP-Sec) -/
opaque completenessBound : Rat

/-- **Knowledge soundness**. STUB(WP-Sec) -/
opaque KnowledgeSoundness (extractor : Extractor) : Prop

/-- **Completeness**. STUB(WP-Sec) -/
opaque Completeness : Prop

end Security.Pi1

end
