module

public import VerifierCircuit.Proof.FinishWhirUPorts
import Batteries.Control.Lemmas

/-! # Ports, transcript rules and growth of the WHIR verification of a range

For each instance of `TranscriptRulesU`, the checks after the levels (`lastU_effect`) and `verifyWhir`
(`verifyWhirU_effect`) keep the predicate of the instance, given the three steps of a level that the rules do not
cover and the closing of the pool. The walk instance of `FinishPortActions` covers them: `switched_ports` takes any
step, `grindCheckIf_ports` the guarded grind, and the Merkle openings enter as `OpeningsPorts`
(`verifyWhirU_ports`). At `inv := growthInvariant` this is the growth of the recording.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Spec.VerifierCircuit.Universal.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable [inv : BuilderInvariant] [act : PortActions Walk] [rules : TranscriptRulesU inv act]

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
include act rules in
/-- The checks after the levels keep the predicate of each instance of `TranscriptRulesU`, given a weight program that
keeps the ports. -/
theorem lastU_effect (state : FoldState) (opening : Universal.Opening) (basis : ∀ p, PortsKept (opening.basis p)) :
    PortsKept (state.last opening) := by
  have select (candidate : Config → List Val) : PortsKept (opening.ladder.select candidate) :=
    keepPorts_list _ fun _ => Whir.Ladder.pick_ports _ _
  unfold FoldState.last
  dsimp only
  refine PortActions.bind (keepPorts_for _ _ fun _ _ => PortActions.bind (transcript_lift (novelEval_ports _ _))
    fun _ => PortActions.bind (transcript_lift (keepPorts_assert _ _)) fun _ => PortActions.pure _) fun _ => ?_
  refine PortActions.bind (switchedSumcheckU_ports _ _ _) fun _ => ?_
  refine PortActions.bind (transcript_lift (select _)) fun _ => PortActions.bind (transcript_lift (select _)) fun _ =>
    PortActions.bind (transcript_lift (basis _)) fun _ => PortActions.bind (transcript_lift (gluedSum_ports _ _))
      fun _ => ?_
  exact PortActions.bind (transcript_lift (keepPorts_add _ _)) fun _ =>
    PortActions.bind (transcript_lift (mle_ports _ _)) fun _ => PortActions.bind (transcript_lift (keepPorts_mul _ _))
      fun _ => transcript_lift (keepPorts_assert _ _)

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
include act rules in
/-- `verifyWhir` keeps the predicate of each instance of `TranscriptRulesU`, given the three steps of a level that the
rules do not cover (`levelU_effect`), a closing of the pool and a weight program that keep the ports. -/
theorem verifyWhirU_effect {merkle : Openings}
    (block : ∀ sel, PortsKept (Transcript.switched sel (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)))
    (grind : ∀ sel, PortsKept (Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits))
    (rows : ∀ pool tree positions rowWords (fold : List Word → Build Val), (∀ ws, PortsKept (fold ws)) →
      PortsKept (Whir.rows merkle pool tree positions rowWords fold))
    (close : ∀ pool sizes, PortsKept (merkle.close pool sizes)) (opening : Universal.Opening)
    (basis : ∀ p, PortsKept (opening.basis p)) : PortsKept (verifyWhir merkle opening) := by
  unfold verifyWhir
  refine PortActions.bind (rules.guardWalk _) fun _ => PortActions.bind (keepPorts_fold _ _ fun ⟨state, pool⟩ level =>
    levelU_effect block grind rows state pool _ level) fun ⟨state, pool⟩ => ?_
  exact PortActions.bind (lastU_effect state opening basis) fun _ =>
    PortActions.bind (transcript_lift (keepPorts_option _)) fun sizes =>
      PortActions.bind (transcript_lift (close pool sizes)) fun _ => PortActions.pure _

/-- The Merkle openings keep the ports of the builder invariant `inv` in the walk: an opening for each fold that keeps
them, and the closing of the pool. -/
structure OpeningsPorts (inv : BuilderInvariant) (merkle : Openings) : Prop where
  «open» (pool : merkle.Pool) (tree : Merkle.Tree) (positions : List Val) (rowWords : OneHot)
    (fold : List Word → Build Val) : (∀ ws, @KeepsPorts inv _ (fold ws)) →
    @PortsKept Walk _ (instPortActionsWalk (inv := inv)) _ (merkle.open pool tree positions rowWords fold)
  close (pool : merkle.Pool) (sizes : Merkle.Sizes) : @KeepsPorts inv _ (merkle.close pool sizes)

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
omit act rules in
/-- `verifyWhir` keeps the ports of each builder invariant that permutations and shuffles keep, given Merkle openings
and a weight program that keep them. At `inv := growthInvariant` this is the growth of the recording. -/
theorem verifyWhirU_ports [PermutationInvariant inv] [ShuffleInvariant inv] {merkle : Openings}
    (openings : OpeningsPorts inv merkle) (opening : Universal.Opening) (basis : ∀ p, PortsKept (opening.basis p)) :
    @PortsKept Walk _ (instPortActionsWalk (inv := inv)) _ (verifyWhir merkle opening) := by
  refine verifyWhirU_effect (fun sel => ?_) (fun sel => grindCheckIf_ports sel _) (fun pool tree _ _ _ hf => ?_)
    openings.close opening basis
  · exact switched_ports sel _ (keepPorts_list _ fun _ => scalar_ports) fun a =>
      Mux.list_ports (fun x y => Mux.val_ports x sel y) a _
  · exact switched_ports tree.active _ (openings.open _ _ _ _ _ hf) fun a =>
      Mux.prod_ports (Mux.list_ports fun x y => Mux.val_ports x _ y) (fun x _ => PortActions.pure x) a _

end VerifierCircuit.Proof
