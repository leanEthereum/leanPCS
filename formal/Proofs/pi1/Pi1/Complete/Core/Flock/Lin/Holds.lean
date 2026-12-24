-- New here: `QflockSize`, and `LinInitHolds` from the rows on `q_flock`'s blocks.
module

public import Pi1.Complete.Core.Flock.End
public import Pi1.Complete.Core.Flock.Lin.Size
public import Pi1.Complete.Core.Flock.Lin.Left

/-!
# `QflockSize`, and `LinInitHolds` from the rows

**`qflockSize`**: `QflockSize` holds (`qflockOf_size`). **`linInitHolds_of_rows`**: `LinInitHolds` from `RowsAt` on
every trace's `q_flock` (`linInit_of_rows`): on each block, row `s`'s `A₀` and `B₀` columns' bits sum to bit `s` of
`abWords`' block, and the constant column is one.
-/

@[expose] public section

namespace Pi1.Complete.FlockCore

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover

/-- **`QflockSize`** holds. -/
theorem qflockSize : QflockSize := fun trace _ ↦ qflockOf_size trace

/-- **`LinInitHolds` from the rows** on every trace's `q_flock`. -/
theorem linInitHolds_of_rows
    (h : ∀ trace : Trace, trace.shape.validate = true →
      RowsAt ((qflockOf trace).map (·.lane)) (FlockBlock.abWords ((qflockOf trace).map (·.lane))).1
        (FlockBlock.abWords ((qflockOf trace).map (·.lane))).2 (sha3H trace)) :
    LinInitHolds := fun trace hv ↦ linInit_of_rows _ _ (h trace hv)

end Pi1.Complete.FlockCore

end

/-- info: 'Pi1.Complete.FlockCore.qflockSize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.qflockSize

/-- info: 'Pi1.Complete.FlockCore.linInitHolds_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockCore.linInitHolds_of_rows
