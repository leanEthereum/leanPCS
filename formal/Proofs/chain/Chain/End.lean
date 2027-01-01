module

public import Chain.Main
public import Chain.Complete
public import Chain.Complete.Main

/-!
# The chain's end theorems

`Hypotheses` names what π2 on π1 takes at one fold. π1's deployment compiles its recorded graph, π1's recorded reading at
Keccak-f[1600] is a value, the witness check holds at the deployed F root (evaluated) and takes that value at every F
root (assumed). From them follows the outer reduction at leanPCS's extractor. The chain's completeness also takes the
facts of π1's honest prover (`Complete.Pi1Honest`), with π2's honest prover.
-/

open LeanPCS

@[expose] public section

namespace Chain

open Security Security.Pi1

/-- What π2 on π1 takes at one fold. -/
structure Hypotheses (d : Deployment) (r : Release) (graph : Root → Spec.Record.Graph) (fold : Spec.Pi2.Fold) :
    Prop where
  /-- π1's deployment compiles its recorded graph and its recorded reading is the graph's run. -/
  graphed : Graphed d fold graph
  /-- π1's recorded reading at Keccak-f[1600] is a value. -/
  recorded : RecordedPure d.toProtocol
  /-- The witness check holds at the deployed F root (evaluated). -/
  witness : Complete.witnessCheck (targetOf d fold graph) r.fixedRoot = true
  /-- The witness check takes at every F root its value at the deployed one. This is assumed. -/
  witnessUniform : Complete.WitnessUniform (targetOf d fold graph) r.fixedRoot

namespace Hypotheses

variable {d : Deployment} {r : Release} {graph : Root → Spec.Record.Graph} {fold : Spec.Pi2.Fold}
  (h : Hypotheses d r graph fold)

include h

/-- π2's soundness on π1 at leanPCS's extractor. -/
theorem outerSound : OuterSound d fold LeanPcs.pcsExtractor :=
  outerSound_of_checks h.graphed (Complete.setupCheck_all h.witnessUniform h.witness)

/-- **π2 on π1**, the outer reduction at leanPCS's extractor. -/
theorem outerReduction : OuterReduction d fold LeanPcs.pcsExtractor :=
  outerReduction_of d fold _ h.recorded h.outerSound

/-- The chain's completeness with π2's honest prover, from the facts of π1's honest prover. -/
theorem completeness (hm : Complete.Pi1Honest d) (base : StockProver) : ChainCompleteness d fold base plainOuter :=
  completeness_of (outerComplete_of h.graphed hm h.witnessUniform h.witness)

end Hypotheses

end Chain

end
