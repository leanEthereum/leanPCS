-- New here: the honest trace's bus balances.
module

public import Pi1.Complete.Core.Trace.Bus.Reads
public import Pi1.Complete.Core.Trace.Bus.Prints

/-!
# The honest trace's bus

**`Bus.busBalanced_of`**: for a valid execution fitting the shape, `traceOf`'s trace has a balanced bus
(`BusBalanced`, the tuples padded to sixteen entries), so `Bus.BusBalanced.prod_eq`: the pushed and the pulled tuples'
fingerprints have equal products for every `β` and weights. The proof, directly on the run's rows:

* each table's flush forms are polynomials in its columns, read off once by the kernel (`Bus.Forms`, `Bus.Eval`:
  `rowTuples_eq`), whose values on a row are the bus's state, instruction and memory tuples (`Bus.Shapes`);
* a row the run makes where the machine executes its instruction pulls the state, the instruction with its count
  and each word it reads with its count `g^k`, and pushes the next state and the same with the counts times `g`
  (`Bus.Arith`, `Bus.Control`, `Bus.Sha3`, `Bus.Row`: `instrRow_bus`), the written words the machine's by its checks;
* so each step keeps `sideOf push ++ boundary₀ ~ sideOf pull ++ boundary` (`Bus.Reads`: `readWords_bus`; `Bus.Run`:
  `step_inv`, `run_inv`), and at the end the boundary is the memory's, the instructions' and the state's final
  tuples;
* the placed tables' active rows are the run's rows (`Bus.Place`, `Bus.Final`: `placed_perm`).
-/
