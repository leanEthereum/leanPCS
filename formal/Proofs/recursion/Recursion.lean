module

public import Pi2
public import Security.Recursion
public import Recursion.Natural
public import Recursion.Couple
public import Recursion.Reduce
public import Recursion.End
public import Recursion.Main
public import Recursion.Complete
public import Recursion.Recorded

/-!
# Recursion

The recursion's end theorems. `Recursion.Main`: knowledge soundness (`Recursion.knowledgeSoundness`).
`Recursion.Natural`: π2's verifier through a monad morphism. `Recursion.Complete`: completeness at both folds
(`Recursion.Complete.completeness`, `completeness_block`). `Recursion.Recorded`: π1 accepted by its recorded graph,
knowledge sound (`Security.Pi1.RecordedKnowledgeSoundness`).
-/
