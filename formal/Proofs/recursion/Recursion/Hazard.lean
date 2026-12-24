module

public import Security.Recursion
public import Pi1.Graph.Main
public import Common.Probability

/-!
# The merge hazard is the recorder's merge

The recursion's knowledge soundness charges `Pr[HitsHazard]`: π1's recorded graph (what π2's circuit is compiled
from) returns claims that π1's verifier, at Keccak-f[1600], does not. The two are one code (`Spec.Pi1.reduce` over
`Spec.Pi1.Channel`) and differ only where it compares two scalars (`Channel.same`, by node on the recorder, by value on
`E`): `combine`'s merge of equal points. `Pi1.Graph.NoMergeHazard` asks that the paired run (`same` by value) record
the graph the recorder records; under it the graph's run is the verifier's (`Pi1.Graph.graph_run_eq_verify`).

* `not_noMergeHazard`: a merge hazard on a stream is a failure of `NoMergeHazard` on it.
* `hitsHazard_merges`, `Pr_hitsHazard_le`: so the hazard term is at most the probability of `Merges`, π1's paired run
  not recording π1's graph on the adversary's public input and stream.
-/

@[expose] public section

namespace Recursion.Hazard

open Spec Security.Recursion

/-- π1's shape at a deployment is valid. -/
theorem validate_of_mem {fold : Spec.Pi2.Fold} {deployment : Spec.Recursion.Deployment}
    (hd : deployment ∈ deployments fold) : deployment.pi1Shape.validate = true := by
  simp only [deployments, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact (by decide : Spec.Pi1.Data.reference.validate = true)
  · exact (by decide : Spec.Pi1.Data.bench8.validate = true)

/-- **The merge event** on π1's experiment: π1's paired run at Keccak-f[1600], on the adversary's public input and
stream, does not record the graph the recorder records at the setup (`Pi1.Graph.NoMergeHazard` fails). -/
def Merges (deployment : Spec.Recursion.Deployment) (outcome : Pi1Outcome) : Prop :=
  ∃ setup, outcome.setup = some setup ∧
    ¬ Pi1.Graph.NoMergeHazard ⟨keccakPerm, Spec.Pi1.contractIv deployment.pi1Shape programIv setup.pi1,
      outcome.attempt.publicInput, outcome.attempt.stream⟩ deployment.pi1Shape setup.pi1

/-- **A merge hazard is a merge**: where π1's recorded graph and its verifier at Keccak-f[1600] differ, the paired
run does not record the graph (`Pi1.Graph.NoMergeHazard` fails). -/
theorem not_noMergeHazard {deployment : Spec.Recursion.Deployment} (hvalid : deployment.pi1Shape.validate = true)
    {pi1Setup : LeanPcs.Commitment} {publicInput stream : Bytes}
    (h : mergeHazard deployment pi1Setup publicInput stream = true) :
    ¬ Pi1.Graph.NoMergeHazard ⟨keccakPerm, Spec.Pi1.contractIv deployment.pi1Shape programIv pi1Setup, publicInput,
      stream⟩ deployment.pi1Shape pi1Setup := by
  intro hn
  have he := Pi1.Graph.graph_run_eq_verify deployment.pi1Shape pi1Setup programIv publicInput stream hvalid hn
  have h' : ((Spec.Pi1.record deployment.pi1Shape pi1Setup).run
      (Spec.Pi1.contractIv deployment.pi1Shape programIv pi1Setup) publicInput stream).isSome &&
      ((Spec.Pi1.record deployment.pi1Shape pi1Setup).run
        (Spec.Pi1.contractIv deployment.pi1Shape programIv pi1Setup) publicInput stream !=
        Spec.Pi1.verify deployment.pi1Shape pi1Setup programIv publicInput stream) = true := h
  rw [he] at h'
  simp at h'

/-- **The hazard event is a merge** at the recursion's deployments. -/
theorem hitsHazard_merges {fold : Spec.Pi2.Fold} {deployment : Spec.Recursion.Deployment}
    (hd : deployment ∈ deployments fold) {outcome : Pi1Outcome} (h : HitsHazard deployment outcome) :
    Merges deployment outcome := by
  obtain ⟨setup, hs, hh⟩ := h
  exact ⟨setup, hs, not_noMergeHazard (validate_of_mem hd) hh⟩

/-- **The hazard term is at most the merge event's probability**, on any computation of π1's outcomes (the
recursion's knowledge soundness charges it on `pi1KeccakExperiment`). -/
theorem Pr_hitsHazard_le {fold : Spec.Pi2.Fold} {deployment : Spec.Recursion.Deployment}
    (hd : deployment ∈ deployments fold) (c : Rpm.Coins Pi1Outcome) :
    Rpm.Pr c (HitsHazard deployment) ≤ Rpm.Pr c (Merges deployment) :=
  Rpm.Pr_mono c fun _ ↦ hitsHazard_merges hd

end Recursion.Hazard

end

/-- info: 'Recursion.Hazard.not_noMergeHazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Hazard.not_noMergeHazard

/-- info: 'Recursion.Hazard.hitsHazard_merges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Hazard.hitsHazard_merges

/-- info: 'Recursion.Hazard.Pr_hitsHazard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Hazard.Pr_hitsHazard_le
