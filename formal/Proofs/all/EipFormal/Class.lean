module

public import Pi2.Contract.Main
public import LeanPCS.Spec.Inner.Deployment
public import LeanPCS.Spec.Inner.Release
public import LeanPCS.Security.Middle.Protocol

/-!
# Parameters and published deployments

`Parameters` describes an arbitrary release. A published `Class` also carries its entry in the list of deployments
and a proof of contract correctness.
-/

open LeanPCS

@[expose] public section

namespace EipFormal

/-- M's data and capacity and π2's release and views for a guest. -/
structure Parameters where
  /-- M's layout, the range's bytes, the circuit digest and the IV. -/
  data : Spec.Inner.Data.Class
  /-- π2's release on M: the program's IV, the roots of σ and the contracts. -/
  release : Spec.Inner.Release.Class
  /-- π2's verifier view on M in each fold. -/
  view : Spec.Pi2.Fold → Spec.Pi2.VerifierSpec
  /-- M's capacity, the largest stack log of the stock proofs that M's circuit replays. -/
  capacity : Security.Middle.Capacity

/-- A published deployment with its contract certificate. -/
structure Class extends Parameters where
  /-- The data is one of the deployments. -/
  mem : data ∈ Spec.Inner.Data.classes
  /-- Each released contract is π2's verifier at the views (the kernel replays the contracts). -/
  contracts : Pi2.Contract.IsVerifier release view

instance : Coe Class Parameters := ⟨Class.toParameters⟩

end EipFormal

end
