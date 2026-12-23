module

public import Security.LeanPcs
public import Spec.Frame.Frame

/-!
# The proof frame's security statements

What a frame proves: the PIOP contract returns `S` on `claim ‖ transcript`, `S` is the frame's statement, and the block
proves `S` (each claim opened by leanPCS). Stated in the random-permutation model (`Probability.lean`).

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Security.Frame

open Spec

instance Rpm.Comp.instInhabited {α : Type} [Inhabited α] : Inhabited (Rpm.Comp α) := ⟨.pure default⟩

/-- **A frame's outcome**: the data, the claims the block opened with their openings, and the verdict. -/
structure FrameOutcome where
  data : Bytes
  openings : List (Bytes × Bytes)
  accepted : Bool
  deriving Inhabited

/-- **A frame accepted**: the PIOP contract (`piop`) returns `S` on `claim ‖ transcript`, `S` is the frame's
statement, and the block proves `S` with the openings, each verified by leanPCS's verifier over `π`. STUB(WP-Sec) -/
opaque frameAccepts (piop : Bytes → Option Bytes) (data : Bytes) (openings : List (Bytes × Bytes)) : Rpm.Comp Bool

end Security.Frame

end
