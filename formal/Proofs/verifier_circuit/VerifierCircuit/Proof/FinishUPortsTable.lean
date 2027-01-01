module

public import VerifierCircuit.Proof.FinishUPortsTranscript
import Batteries.Control.Lemmas

/-! # Ports of the table sumcheck of a range

For each instance of `TranscriptRulesU`, the table sumcheck at the heights of the class keeps the predicate of the
instance. Its rounds are the switched sumcheck of `switchedSumcheckU_ports`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable [inv : BuilderInvariant] [act : PortActions Walk] [rules : TranscriptRulesU inv act]

omit act rules

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
theorem evaluate_ports (f : SymForm) (xs : List Val) : PortsKept (f.evaluate xs) := by
  unfold SymForm.evaluate; repeat bind_port

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
include act rules in
private theorem scalarsU (n : Nat) : PortsKept (Transcript.nextScalars n) := keepPorts_list _ fun _ => rules.scalar

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
include act rules in
/-- The table sumcheck at the heights of the class keeps the predicate. -/
theorem tableSumcheckU_ports (tables : List LeanVM.Protocol.Verifier.Table) (counts : Counts) (busForms : Array (Array
                                                                                                                  SymForm))
    (formPowers equalityPoint : List Val) (target : Val) :
    PortsKept (Universal.tableSumcheck tables counts busForms formPowers equalityPoint target) := by
  dsimp only [Universal.tableSumcheck]
  repeat first | monad_port | with_reducible apply switchedSumcheckU_ports | with_reducible apply OneHot.mask_ports
               | with_reducible apply product_ports | with_reducible apply mux_ports
               | with_reducible apply Bus.masked_ports | with_reducible apply scalarsU
               | with_reducible apply evaluate_ports
               | with_reducible apply dot_ports | bind_transcript

end VerifierCircuit.Proof
