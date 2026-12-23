module

public import Security.Pi1
public import Spec.Recursion

/-!
# The recursion's security statements

For each fold: knowledge soundness as an explicit reduction (a break gives π2's bound, or a break of π1-rec4 at
Keccak-f[1600], the merge hazard or an `h40` collision, for explicit adversaries) and completeness.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Security.Recursion

open Spec

/-- **An extractor**: the Keccak VM's witness from the deployment, the public input and the record of the calls.
STUB(WP-Sec) -/
abbrev Extractor : Type := Spec.Recursion.Deployment → Bytes → Rpm.Log → Spec.KeccakVm.Witness

/-- π2's bound of a fold at `Q` calls. STUB(WP-Sec) -/
opaque pi2Bound (fold : Spec.Pi2.Fold) (Q : Nat) : Rat

/-- **Knowledge soundness as a reduction**, of a fold. STUB(WP-Sec) -/
opaque KnowledgeSoundnessReduction (fold : Spec.Pi2.Fold) (extractor : Extractor) : Prop

/-- **Completeness**, of a fold. STUB(WP-Sec) -/
opaque Completeness (fold : Spec.Pi2.Fold) : Prop

end Security.Recursion

end
