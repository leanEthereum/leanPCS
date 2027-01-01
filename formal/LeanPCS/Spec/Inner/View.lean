module

public import LeanPCS.Spec.Inner.View.Xmss

/-!
# π2's verifier views on π1 of the deployment

π2's verifier view on π1 in each fold of the deployment of the program `xmss`. `lake exe pi2-release-check print xmss`
(`formal/tools`) writes its module. Its names are also the names of this namespace.
-/

@[expose] public section

namespace LeanPCS.Spec.Inner.View

open Spec.Pi2

def xmss : Fold → VerifierSpec := Xmss.view

export Xmss (d8t s32 view)

end LeanPCS.Spec.Inner.View

end
