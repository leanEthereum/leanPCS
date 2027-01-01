module

public import VerifierCircuit.Proof.FinishMerklePorts
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.VerifierCircuit.Whir

variable [inv : BuilderInvariant]

attribute [local irreducible] instPortActionsBuild instPortActionsWalk

variable [act : PortActions Walk] [rules : TranscriptRules inv act]
omit act rules

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
theorem coordinates_ports (mu : Nat) (qs : List Val) : PortsKept (coordinates mu qs) := by
  unfold coordinates; repeat port_step

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
theorem gluedWeight_ports (g : Glued) (pt : List Val) : PortsKept (g.atPoint pt) := by
  unfold Glued.atPoint
  repeat first | with_reducible apply eqEval_ports | transcript_step

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
theorem gluedSum_ports (gs : List Glued) (pt : List Val) : PortsKept (m := Build)
    (gs.foldlM (fun (a : Val) g => do a.add (← g.atPoint pt)) (Val.constant 0)) :=
  keepPorts_fold _ _ fun a g => PortActions.bind (gluedWeight_ports g pt) fun v => keepPorts_add a v


end VerifierCircuit.Proof
