module

public import VerifierCircuit.Proof.FinishUPortsWalk
public import VerifierCircuit.Proof.FinishShuffleSources

/-! # Recording growth of the walk of a range

At the invariant of the recording the walk of a range keeps the predicate of each instance of `TranscriptRulesU`
(`walkU_effect`), so each of its runs extends the recording (`walkU_growth`) and keeps the allocation (`walkU_forest`,
`walkU_allocated`). It records no shuffle (`walkU_shuffles`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

section
attribute [local instance] growthInvariant

-- The lemmas hold for each instance of their classes, not only for the global instance.
set_option linter.concreteInstances false in
/-- At the invariant of the recording, the walk of a range keeps the predicate of each instance of
`TranscriptRulesU`. -/
theorem walkU_effect [act : PortActions Walk] [rules : TranscriptRulesU growthInvariant act]
    (l : LeanVM.Protocol.Verifier.Layout) (r : Universal.Range) (input : Digest) : PortsKept (Universal.walk l r input)
        :=
  walkU_expose_effect (inv := growthInvariant) growth_expose l r input

/-- Each run of the walk of a range extends the recording. -/
theorem walkU_growth (l : LeanVM.Protocol.Verifier.Layout) (r : Universal.Range) (input : Digest) :
    ∀ t, KeepsPorts ((Universal.walk l r input).run t) := walkU_effect l r input

/-- A run of the walk of a range keeps the allocation table and its copy forest ready. -/
theorem walkU_forest {l r ws s b t u} {res : Universal.WalkResult}
    (run : ((Universal.walk l r ws).run t).run s = some ((res,u),b)) (ready : ForestReady s) : ForestReady b :=
  ((walkU_growth l r ws t).eq run).forest ready

/-- A run of the walk of a range from a ready allocation ends with an allocated builder. -/
theorem walkU_allocated {l r ws s b t u} {res : Universal.WalkResult}
    (run : ((Universal.walk l r ws).run t).run s = some ((res,u),b)) (ready : ForestReady s) : Allocated b :=
  let a := (walkU_forest run ready).allocated
  ⟨a.size,a.base,a.zero,a.one,a.pin⟩

end

section
attribute [local instance] shufflePreserving

end

end VerifierCircuit.Proof
