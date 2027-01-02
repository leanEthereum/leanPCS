module

public import Chain.Compose
public import Chain.Trace
public import Chain.Target
public import Chain.Reduce
public import Chain.Outer
public import Chain.Main
public import Chain.Complete
public import Chain.Complete.Main
public import Chain.End

/-!
# Chain

The three-layer chain's end theorems. `Chain.Compose` splits the chain's events on one probability tree. `Chain.Trace`
traces the frame check and states π2's soundness on π1 (`OuterSound`). `Chain.Target` states π2 on a recorded graph and
π1's deployment as one. `Chain.Reduce` and `Chain.Outer` give the outer reduction from π2's soundness on π1
(`outerReduction_of`), which `Chain.Main` and `Chain.Sound` prove from the evaluated check. `Chain.Complete` gives
completeness from π2's honest frame, which `Chain.Complete.Main` proves. `Chain.End` states what the end theorems take
at one fold (`Hypotheses`) and gives them.
-/
