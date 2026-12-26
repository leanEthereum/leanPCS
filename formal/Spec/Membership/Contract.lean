module

public import Spec.Membership.Verifier
public import Spec.Membership.Data.Graph
public import Spec.Evm.Run

/-!
# Membership: the contract

The deployed PIOP contract: its recorded graph run on `claim ‖ transcript`.
-/

@[expose] public section

namespace Spec.Membership

/-- The contract's function (`Evm.run` of the graph). -/
def contract (input : Bytes) : Option Bytes := Evm.run Data.graph input

end Spec.Membership

end
