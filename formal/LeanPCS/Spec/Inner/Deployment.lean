module

public import LeanPCS.Spec.Inner
public import LeanPCS.Spec.Inner.Data

/-!
# π1's deployment

The layout of each deployment (`Data.lean`) at each fixed root: π1's recorded verifier and π1's IV, which π2's circuit
compiles, and the deployment's fixed root. The names in `Spec.Inner` are those of the deployment of the program
`xmss`.
-/

@[expose] public section

namespace LeanPCS.Spec.Inner.Data.Class

variable (k : Class)

/-- The class's root of the fixed table `F`. -/
def fixedRoot : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes k.layout.fixed⟩

/-- π1's IV at a fixed root. -/
def ivAt (f : Spec.LeanPcs.Commitment) : Bytes :=
  Spec.Inner.iv (Spec.LeanPcs.digestBytes f.root) k.shape k.circuitDigest

/-- π1's recorded verifier at a fixed root: the class's layout with that root. -/
def graph (f : Spec.LeanPcs.Commitment) : Spec.Record.Graph :=
  Spec.Inner.record { k.layout with fixed := Spec.LeanPcs.digestBytes f.root }

end LeanPCS.Spec.Inner.Data.Class

namespace LeanPCS.Spec.Inner

/-- The deployed root of the fixed table `F`. -/
def fixedRoot : Spec.LeanPcs.Commitment := Data.xmss.fixedRoot

/-- π1's IV at a fixed root. -/
def ivAt (f : Spec.LeanPcs.Commitment) : Bytes := Data.xmss.ivAt f

/-- π1's recorded verifier at a fixed root: the deployed layout with that root. -/
def graph (f : Spec.LeanPcs.Commitment) : Spec.Record.Graph := Data.xmss.graph f

end LeanPCS.Spec.Inner

end
