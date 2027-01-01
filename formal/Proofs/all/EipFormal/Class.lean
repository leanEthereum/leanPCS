module

public import Pi2.Contract.Main
public import LeanPCS.Spec.Inner.Deployment
public import LeanPCS.Spec.Inner.Release
public import LeanPCS.Security.Middle.Protocol

/-!
# The deployments

A deployment is M's data, π2's release and verifier views on M, and M's capacity, with two facts that the kernel
decides: the data is one of `Spec.Inner.Data.classes`, and each released contract is π2's verifier
(`Pi2.Contract.IsVerifier`). The deployment of the benchmark program is in `EipFormal.Xmss`.
-/

open LeanPCS

@[expose] public section

namespace EipFormal

/-- A deployment. -/
structure Class where
  /-- M's layout, the range's bytes, the circuit digest and the IV. -/
  data : Spec.Inner.Data.Class
  /-- π2's release on M: the program's IV, the roots of σ and the contracts. -/
  release : Spec.Inner.Release.Class
  /-- π2's verifier view on M in each fold. -/
  view : Spec.Pi2.Fold → Spec.Pi2.VerifierSpec
  /-- M's capacity, the largest stack log of the stock proofs that M's circuit replays. -/
  capacity : Security.Middle.Capacity
  /-- The data is one of the deployments. -/
  mem : data ∈ Spec.Inner.Data.classes
  /-- Each released contract is π2's verifier at the views (the kernel replays the contracts). -/
  contracts : Pi2.Contract.IsVerifier release view

end EipFormal

end
