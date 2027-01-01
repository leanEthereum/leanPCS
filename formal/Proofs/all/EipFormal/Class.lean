module

public import Pi2.Contract.Main
public import LeanPCS.Spec.Inner.Deployment
public import LeanPCS.Spec.Inner.Release
public import LeanPCS.Security.Pi1.Protocol

/-!
# Parameters and published deployments

`Parameters` describes an arbitrary release. A published `Class` also carries its entry in the list of deployments
and a proof of contract correctness.
-/

open LeanPCS

@[expose] public section

namespace EipFormal

/-- π1's data and capacity and π2's release and views for a guest. -/
structure Parameters where
  /-- π1's layout, the range's bytes, the circuit digest and the IV. -/
  data : Spec.Inner.Data.Class
  /-- π2's release on π1: the program's IV, the roots of σ and the contracts. -/
  release : Spec.Inner.Release.Class
  /-- π2's verifier view on π1 in each fold. -/
  view : Spec.Pi2.Fold → Spec.Pi2.VerifierSpec
  /-- π1's capacity, the largest stack log of the stock proofs that π1's circuit replays. -/
  capacity : Security.Pi1.Capacity

/-- A published deployment with its contract certificate. -/
structure Class extends Parameters where
  /-- The data is one of the deployments. -/
  mem : data ∈ Spec.Inner.Data.classes
  /-- Each released contract is π2's verifier at the views (the kernel replays the contracts). -/
  contracts : Pi2.Contract.IsVerifier release view

instance : Coe Class Parameters := ⟨Class.toParameters⟩

end EipFormal

end
