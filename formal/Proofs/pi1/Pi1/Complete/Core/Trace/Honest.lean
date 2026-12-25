-- New here: the honest trace's facts, every field proved.
module

public import Pi1.Complete.Core.Trace.Bus.Final
public import Pi1.Complete.Core.Trace.Copies.Main

/-!
# The honest trace's facts

For a choice in scope (a valid execution fitting a valid shape), `traceOf`'s trace satisfies `TraceFacts`: SHA3's copies
(`Copies.copies_of`) and the bus (`Bus.busBalanced_of`) discharge the two hypotheses of `Copies.traceFacts_of'`.
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core

/-- **The honest trace's facts**, with no hypothesis beyond the choice's scope. -/
theorem traceFacts_honest (shape : Spec.Pi1.Shape) (program : Program) (publicInput : Spec.Bytes)
    (witness : Witness) (trace : Trace) (hv : KvHolds program publicInput witness)
    (hfit : Fits shape program witness = true) (hval : shape.validate = true)
    (htr : traceOf shape program publicInput witness = some trace) : TraceFacts trace program publicInput :=
  Copies.traceFacts_of' hv hfit hval htr (Bus.busBalanced_of hv hfit htr)

end Pi1.Complete.Core.Trace

end

/-- info: 'Pi1.Complete.Core.Trace.traceFacts_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Trace.traceFacts_honest
