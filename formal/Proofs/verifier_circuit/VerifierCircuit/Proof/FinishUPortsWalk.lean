module

public import VerifierCircuit.Proof.FinishUPortsBus
public import VerifierCircuit.Proof.FinishUPortsTable
public import VerifierCircuit.Proof.FinishUPortsKeccak
public import VerifierCircuit.Proof.RingSwitchUFinish
import Batteries.Control.Lemmas

/-! # Ports of the walk of a range

For each instance of `TranscriptRulesU` and each builder invariant that keeps `Word.expose`, the walk of a range keeps
the predicate of the instance (`walkU_expose_effect`). Each call of the basis that a run returns keeps the ports
(`walkU_basis_ports`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable [inv : BuilderInvariant] [act : PortActions Walk] [rules : TranscriptRulesU inv act]

omit act rules

set_option linter.concreteInstances false in -- Callers select the walk actions locally.
omit inv in
include act in
theorem walkLift {α : Type} {f : Walk α} (h : PortsKept f) : PortsKept (liftM f : Walk α) := h

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
theorem exposeWalk (expose : ∀ w, @KeepsPorts inv _ (Word.expose w)) (v : Val) :
    PortsKept (m := Walk) (do
      let limbs ← v.limbs
      for w in limbs do Word.expose w
      return limbs) := by
  apply PortActions.bind (transcript_lift (keepPorts_limbs v)); intro e
  let step (w : Word) (_ : PUnit) : Walk (ForInStep PUnit) := do Word.expose w; return .yield ()
  change PortsKept (m := Walk) (do let _ ← forIn e.toArray PUnit.unit step; pure e)
  rw [← Array.forIn_toList]
  apply PortActions.bind (keepPorts_for _ _ ?_); exact fun _ => PortActions.pure _
  intro w _; exact PortActions.bind (transcript_lift (expose w)) fun _ => PortActions.pure _

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
theorem sampleU : PortsKept Transcript.sample := rules.sample

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
theorem digestU : PortsKept Transcript.nextDigest := rules.digest

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
/-- The walk of a range keeps the predicate of each instance of `TranscriptRulesU` whose invariant keeps
`Word.expose`. -/
theorem walkU_expose_effect (expose : ∀ w, @KeepsPorts inv _ (Word.expose w)) (l : LeanVM.Protocol.Verifier.Layout) (r
                                                                                                                      :
                                                                                                                          Range)
    (input : Digest) : PortsKept (Universal.walk l r input) := by
  unfold Universal.walk
  repeat first | with_reducible apply exposeWalk expose | monad_port | with_reducible apply readAnnouncedU_ports
               | with_reducible apply Placements.new_ports
               | with_reducible apply digestU | with_reducible apply readOodU_ports
               | with_reducible apply busBalanceU_ports | with_reducible apply sampleU
               | with_reducible apply tableSumcheckU_ports | with_reducible apply keccakClaims_ports
               | with_reducible apply keccakReductionU_ports | with_reducible apply ringSwitchU_ports
               | with_reducible apply walkLift
               | with_reducible apply powers_ports | with_reducible apply dot_ports
               | with_reducible apply mle_ports | bind_transcript

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
/-- The weight of the out-of-domain claim keeps the ports at each point. -/
theorem readOodU_returns (stack : OneHot) :
    WalkReturns (Universal.readOod stack) (fun c => ∀ x, PortsKept (c.1 x)) := by
  unfold Universal.readOod
  exact WalkReturns.skip _ fun _ => WalkReturns.skip _ fun z => WalkReturns.skip _ fun _ =>
    WalkReturns.pure fun x => eqEval_ports z x

omit inv in
private theorem returns_failure {α : Type} {P : α → Prop} : WalkReturns (failure : Walk α) P :=
  ⟨fun run => by simp [Option.failure_eq_none] at run⟩

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
/-- The basis that the walk of a range returns keeps the ports at each point. -/
theorem walkU_returns (l : LeanVM.Protocol.Verifier.Layout) (r : Range) (input : Digest) :
    WalkReturns (Universal.walk l r input) (fun res => ∀ x, PortsKept (res.opening.basis x)) := by
  unfold Universal.walk
  repeat first
    | with_reducible refine WalkReturns.bind (readOodU_returns _) fun ood hood => ?_
    | with_reducible refine WalkReturns.bind (ringSwitchU_good _ _ _) fun rs hrs => ?_
    | with_reducible refine WalkReturns.skip _ fun _ => ?_
    | split
  case h_2 => exact returns_failure
  refine WalkReturns.pure fun x => ?_
  repeat first | monad_port | with_reducible apply Placements.atStack_ports
               | with_reducible apply Placements.above_ports | with_reducible apply Placements.onStack_ports
               | with_reducible apply dot_ports | exact (hrs _).2 | exact hood _ | port_step

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
/-- Each call of the basis that a run of the walk of a range returns keeps the ports. -/
theorem walkU_basis_ports {l r ws x y a b} {res : Universal.WalkResult}
    (run : ((Universal.walk l r ws).run x).run a = some ((res,y),b)) (point : List Val) :
    PortsKept (res.opening.basis point) :=
  (walkU_returns l r ws).run run point

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
/-- Each call of the basis that a run of the walk of a range returns keeps the relation of the builder invariant. -/
theorem walkU_basis_keeps {l r ws x y a b} {res : Universal.WalkResult}
    (run : ((Universal.walk l r ws).run x).run a = some ((res,y),b)) (point : List Val) :
    KeepsPorts (res.opening.basis point) :=
  walkU_basis_ports run point

end VerifierCircuit.Proof
