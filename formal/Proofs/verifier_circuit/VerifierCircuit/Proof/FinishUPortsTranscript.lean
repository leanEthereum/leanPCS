module

public import VerifierCircuit.Proof.FinishUFlushes
public import VerifierCircuit.Proof.FinishUPortsCounts
public import Spec.VerifierCircuit.Universal.Walk
import Batteries.Control.Lemmas

/-! # Ports of the transcript steps of the walk of a range

For each instance of `TranscriptRulesU`, the switched sumcheck, the out-of-domain point and the announced sizes keep
the predicate of the instance, and a masked point keeps the ports. A switched step takes the rule `switched` with the
flush lemmas of `FinishUFlushes`. `bind_transcript` is `transcript_step` after `monad_port`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

macro "bind_transcript" : tactic => `(tactic| first
  | monad_port | with_reducible apply transcript_lift | transcript_step)

variable [inv : BuilderInvariant] [act : PortActions Walk] [rules : TranscriptRulesU inv act]

omit act rules

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
/-- The first coordinates of a point under a mask keep the ports. -/
theorem Bus.masked_ports (point mask : List Val) : PortsKept (Bus.masked point mask) := by
  unfold Bus.masked; repeat bind_port

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
/-- The polynomial of a sumcheck round keeps the predicate. -/
theorem sumcheckRoundPoly_ports (count : Nat) (claim : Val) (eq : Option Val) :
    PortsKept (Transcript.sumcheckRoundPoly count claim eq) := by
  unfold Transcript.sumcheckRoundPoly
  split
  · exact PortActions.bind rules.scalar fun _ => PortActions.bind (rules.nextScalars _) fun _ =>
      PortActions.bind (transcript_lift (keepPorts_fold _ _ fun _ _ => keepPorts_add _ _)) fun _ =>
      PortActions.bind (transcript_lift (keepPorts_add _ _)) fun _ => PortActions.pure _
  · exact PortActions.bind (rules.nextScalars _) fun _ =>
      PortActions.bind (transcript_lift (keepPorts_fold _ _ fun _ _ => keepPorts_add _ _)) fun _ =>
      PortActions.bind (transcript_lift (keepPorts_mul _ _)) fun _ =>
      PortActions.bind (transcript_lift (keepPorts_add _ _)) fun _ => PortActions.pure _

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
/-- The switched sumcheck keeps the predicate. -/
theorem switchedSumcheckU_ports (claim : Val) (count : Nat) (rounds : List (Val × Option Val)) :
    PortsKept (switchedSumcheck claim count rounds) := by
  unfold switchedSumcheck
  refine PortActions.bind (keepPorts_for rounds _ fun ⟨sel, eq⟩ acc => ?_) fun _ => PortActions.pure _
  refine PortActions.bind (rules.switched sel _ (flushes_round count acc.1 eq) ?_
    fun a => Mux.prod_ports (fun a b => Mux.val_ports a sel b) (fun a b => Mux.val_ports a sel b) a _) fun ⟨_, _⟩ =>
      PortActions.pure _
  exact PortActions.bind (sumcheckRoundPoly_ports _ _ _) fun _ => PortActions.bind rules.sample fun _ =>
    PortActions.bind (transcript_lift (polyEval_ports _ _)) fun _ => PortActions.pure _

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
/-- The out-of-domain point with a sample count that is data keeps the predicate. -/
theorem readOodU_ports (stack : OneHot) : PortsKept (Universal.readOod stack) := by
  unfold Universal.readOod
  exact PortActions.bind (transcript_lift (OneHot.mask_ports _)) fun _ =>
    PortActions.bind (keepPorts_list _ fun sel => rules.switched sel _ flushes_sample rules.sample
      fun a => Mux.val_ports a sel _) fun _ => PortActions.bind rules.scalar fun _ => PortActions.pure _

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
/-- The announced sizes keep the predicate. -/
theorem readAnnouncedU_ports (l : LeanVM.Protocol.Verifier.Layout) (r : Range) : PortsKept (Universal.readAnnounced l
                                                                                             r) := by
  dsimp only [Universal.readAnnounced]
  repeat first | monad_port | with_reducible apply rules.nextScalars | with_reducible exact rules.reject
               | with_reducible apply Range.find_ports | with_reducible apply OneHot.new_ports
               | with_reducible apply OneHot.select_ports | with_reducible apply rowCountU_ports
               | with_reducible apply Counts.new_ports | bind_transcript

end VerifierCircuit.Proof
