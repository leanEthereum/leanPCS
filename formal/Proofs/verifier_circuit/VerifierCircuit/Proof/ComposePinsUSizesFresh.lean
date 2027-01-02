module

public import VerifierCircuit.Proof.ComposePinsUSizesInput

/-! # Fresh powers of the single-block runs of the stacking

The check of the place of a single block can have the constant 1 on its left side, so the power of that block must
still be fresh at its check. `StackingFresh` states for each run of `Stacking.new` that the power of each checked
single-block run is a constant or alone, and that no run checked before it shares a word with it. It holds where the
entries of each one-hot of the sizes are separate (`OneHot.Separate`) and the stack is shorter than the order of `x`.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins.Front

open Spec.VerifierCircuit Spec.VerifierCircuit.Universal

/-- Each run of `Stacking.new` from a separate builder gives the checked single-block runs constant or alone powers,
apart from the powers of the runs checked before them. The reason is the check with the constant 1 on its left side in
`Placements.group`. The one-hots must be separate. With constant entries a span can be the constant 1, and with an
entry that shares the cells of another a comparison can be any constant. In both cases two starts can share a span. The
stack log below 64 keeps the exponent sums of the constant spans below the order `2^64 - 1` of `x`, and each least value
of a one-hot below its value carries this bound from the values to the least values. -/
structure StackingFresh : Prop where
  fresh : ∀ {memory : OneHot} {heights : List OneHot} {l : LeanVM.Protocol.Verifier.Layout} {s t : Builder} {st :
                                                                                                              Stacking},
    (Stacking.new memory heights l).run s = some (st,t) → PinState s →
    memory.low ≤ memory.value ∧ OneHot.Separate s memory → (∀ o ∈ heights, o.low ≤ o.value ∧ OneHot.Separate s o) →
    l.stackLog < 64 →
    (∀ b, [b] ∈ checkedRuns st → b.power.cells = none ∨ AloneVal t b.power) ∧
      (checkedRuns st).Pairwise fun r r' => r'.length = 1 → ∀ b ∈ r, ∀ b' ∈ r', Apart b.power b'.power

end VerifierCircuit.Proof.Pins.Front
