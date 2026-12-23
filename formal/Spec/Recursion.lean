module

public import Spec.Pi2.Contract
public import Spec.Pi2.Prover
public import Spec.Pi2.Data.D8tCircuit
public import Spec.Pi2.Data.S32Circuit
public import Spec.Pi2.Data.Setup
public import Spec.Pi1.Data.Shapes
public import Spec.Pi1.Data.Graph

/-!
# The recursion's deployment

π1-rec4 under π2v10: the reference shapes (8 and 128 signatures), the setup commitments, the IV (`leanvm-rec-iv-v4`).

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Recursion

/-- The IV's tag (`leanvm-rec-iv-v4`). -/
def ivTag : Bytes := ascii "leanvm-rec-iv-v4"

/-- **A deployment**: π1's shape and setup commitment, π2's fold. STUB(WP-S4) -/
structure Deployment where
  pi1Shape : Pi1.Shape
  pi1Setup : LeanPcs.Commitment
  fold : Pi2.Fold
  deriving Inhabited

/-- The deployment's IV (binds the circuit, its width and the setup). STUB(WP-S4) -/
opaque Deployment.iv (deployment : Deployment) : Bytes

/-- The reference deployment of a fold (128 signatures). STUB(WP-S4) -/
def reference (fold : Pi2.Fold) : Deployment := ⟨Pi1.Data.reference, default, fold⟩

/-- The benchmark's deployment of a fold (8 signatures). STUB(WP-S4) -/
def bench8 (fold : Pi2.Fold) : Deployment := ⟨Pi1.Data.bench8, default, fold⟩

end Spec.Recursion

end
