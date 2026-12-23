module

public import Spec.Pi2.Verifier
public import Spec.Pi2.Data.D8tGraph
public import Spec.Pi2.Data.S32Graph
public import Spec.Evm.Run

/-!
# π2v10: the contracts

The deployed PIOP contracts (D8t, S32): their recorded graphs run on `claim ‖ transcript`.
-/

@[expose] public section

namespace Spec.Pi2

/-- The contract's graph of a fold. -/
def Fold.graph : Fold → Evm.Graph
  | .values => Data.d8tGraph
  | .sumcheck => Data.s32Graph

/-- The contract's function of a fold (`Evm.run` of its graph). -/
def contract (fold : Fold) (input : Bytes) : Option Bytes := Evm.run fold.graph input

end Spec.Pi2

end
