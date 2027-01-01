module

public import LeanPCS.Spec.Membership.Verifier
public import LeanPCS.Spec.Membership.Data.Graph
public import LeanPCS.Spec.Evm.Run

/-!
# Membership: the contract

The deployed PIOP contract: its recorded graph run on `claim ‖ transcript`.
-/

@[expose] public section

namespace LeanPCS.Spec.Membership

/-- The contract's function (`Evm.run` of the graph). -/
def contract (input : Bytes) : Option Bytes := Evm.run Data.graph input

end LeanPCS.Spec.Membership

end
