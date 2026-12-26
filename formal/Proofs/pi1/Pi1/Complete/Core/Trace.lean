-- New here: the honest trace's facts.
module

public import Pi1.Complete.Core.Trace.Some
public import Pi1.Complete.Core.Trace.Place
public import Pi1.Complete.Core.Trace.Rows
public import Pi1.Complete.Core.Trace.Inv
public import Pi1.Complete.Core.Trace.Facts
public import Pi1.Complete.Core.Trace.Bus
public import Pi1.Complete.Core.Trace.Copies
public import Pi1.Complete.Core.Trace.Honest
public import Pi1.Complete.Core.Trace.Sizes

/-!
# The honest trace

`Spec.Pi1.Prover.traceOf` (the placed trace, byte-equal to the Rust's) for a choice in scope:

* its indices are the machine's address search (`Trace.Index`: `powerIndex_gPowers`);
* its run is the machine's run, one row an executed instruction in its opcode's table (`Trace.Run`:
  `traceRun_of_run`);
* it exists, its shape the deployment's sizes with the execution's row counts (`Trace.Some`: `traceOf_some`), the
  facts of its shape the verifier's prefix reads (`Trace.Sizes`: `traceSizes_of`);
* its bus balances (`Trace.Bus`: `Bus.busBalanced_of`), and `SHA3`'s copies hold (`Trace.Copies`: `copies_of`), so
  it has `TraceFacts` (`Trace.Honest`: `traceFacts_honest`).
-/
