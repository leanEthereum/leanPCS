module

public import VerifierCircuit.Proof.FinishUAddresses
public import VerifierCircuit.Proof.FinishUPortsGrowth

/-! # The front words over the walk of a range

Each run of the walk of a range keeps the front words backed (`walkU_frontBacked`) and keeps them allocated
(`walkU_frontAllocated`). Each fact is `walkU_effect` at the transcript rules of `FinishUAddresses`.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit
open LeanPCS.Spec.Verifier (Layout)

attribute [local instance] growthInvariant

variable {l : Layout} {r : Universal.Range} {input : Digest} {s b : Builder} {t u : Transcript}
  {res : Universal.WalkResult}

/-- Each run of the walk of a range keeps the front words backed, so each front word is in the circuit or waits in
the queue. -/
theorem walkU_frontBacked (h : FrontBacked s t) (run : ((Universal.walk l r input).run t).run s = some ((res,u),b)) :
    FrontBacked b u :=
  (show WalkPost FrontBacked FrontBacked _ from walkU_effect (act := preserving FrontBacked) l r input).run h run

/-- Each run of the walk of a range keeps the front words allocated. -/
theorem walkU_frontAllocated (h : AllocatedFront s t)
    (run : ((Universal.walk l r input).run t).run s = some ((res,u),b)) : AllocatedFront b u :=
  (show WalkPost AllocatedFront AllocatedFront _ from walkU_effect (act := preserving AllocatedFront) l r input).run
    h run

end VerifierCircuit.Proof
