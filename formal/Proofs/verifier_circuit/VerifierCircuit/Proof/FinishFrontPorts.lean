module

public import VerifierCircuit.Proof.FinishPortArithmetic
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

variable [inv : BuilderInvariant] [act : PortActions Walk] [rules : TranscriptRules inv act]

omit act rules

attribute [local irreducible] instPortActionsBuild instPortActionsWalk

macro "front_port" : tactic => `(tactic| first
  | with_reducible apply TranscriptRules.samples (inv := inferInstance) (act := inferInstance) inferInstance
  | with_reducible exact TranscriptRules.sample (inv := inferInstance) (act := inferInstance)
  | with_reducible exact TranscriptRules.scalar (inv := inferInstance) (act := inferInstance)
  | with_reducible apply nonzeroP | with_reducible apply prodP | with_reducible apply indexP
  | with_reducible apply aboveP | with_reducible apply padP
  | with_reducible apply sum_ports | with_reducible apply dot_ports | with_reducible apply eqKernel_ports
  | with_reducible apply eqEval_ports | with_reducible apply powers_ports
  | with_reducible apply polyEval_ports | with_reducible apply mle_ports | with_reducible apply sumcheck_ports
  | transcript_step)

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem windowsP (w : Nat → List LeanVM.Protocol.Verifier.Window) (xs : List Val) (n : Nat) : PortsKept
    (weightsOf w xs n) := by
  simp only [weightsOf,Std.Legacy.Range.forIn_eq_forIn_range']; repeat front_port

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
theorem keccakClaims_ports (out ins : List Val) : PortsKept (keccakClaims out ins) := by
  unfold keccakClaims outputWeights; repeat first | with_reducible apply windowsP | front_port

variable {inv} in
private theorem frobP (v : Val) (p : Nat) : PortsKept (frobenius8 v p) := by unfold frobenius8; repeat transcript_step
variable {inv} in
private theorem psiP (v : Val) (g : List Val) : PortsKept (ringPsi v g) := by unfold ringPsi; repeat transcript_step
set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem targetP (s f g : List Val) : PortsKept (ringTarget s f g) := by
  unfold ringTarget; repeat first | with_reducible apply frobP | with_reducible apply psiP | front_port
set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem coeffP (f g : List Val) : PortsKept (ringCoefficients f g) := by
  unfold ringCoefficients; repeat first | with_reducible apply frobP | front_port

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
theorem ringSwitch_ports (x s : List Val) : PortsKept (ringSwitch x s) := by
  unfold ringSwitch; repeat first | with_reducible apply coeffP | with_reducible apply targetP | front_port

end VerifierCircuit.Proof
