module

public import VerifierCircuit.Proof.FinishUPortsTranscript
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishFrontPorts

/-! # Ports of the Keccak reduction at a height that is data

For each instance of `TranscriptRulesU`, a layer of the reduction and the whole reduction keep the predicate of the
instance. The rounds over the step coordinates are the switched sumcheck of `switchedSumcheckU_ports` with the
selectors of `KeccakGkr.activeRounds`.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr

-- The lemmas hold for each instance of their classes, not only for the global instance.
set_option linter.concreteInstances false
variable [inv : BuilderInvariant] [act : PortActions Walk] [rules : TranscriptRulesU inv act]

omit act rules

/-- The selectors of the rounds over the step coordinates keep the ports. -/
theorem activeRounds_ports (height : OneHot) (start tail : Nat) :
    PortsKept (Universal.KeccakGkr.activeRounds height start tail) := by
  unfold Universal.KeccakGkr.activeRounds; repeat first | monad_port | with_reducible apply OneHot.mask_ports

private theorem shifts_ports (ls ss : List Val) : PortsKept (shifts ls ss) := by
  simp only [shifts,Std.Legacy.Range.forIn_eq_forIn_range']
  repeat first | monad_port | with_reducible apply sum_ports | port_step

private theorem correlation_ports (fs : List (Array Val)) (n : Nat) : PortsKept (correlation fs n) := by
  simp only [correlation,Std.Legacy.Range.forIn_eq_forIn_range']; repeat bind_port

theorem row_ports (w : Weights) (ss : List Val) : PortsKept (w.row ss) := by
  cases w <;> unfold Weights.row <;> repeat first | monad_port | with_reducible apply shifts_ports | port_step

theorem atPoint_ports (w : Weights) (a b c : List Val) : PortsKept (w.atPoint a b c) := by
  cases w <;> dsimp only [Weights.atPoint]
    <;> repeat first | monad_port | with_reducible apply row_ports | with_reducible apply shifts_ports
                     | with_reducible apply correlation_ports | with_reducible apply dot_ports | port_step

theorem layerPoint_ports (v : Val) : PortsKept (layerPoint v) := by unfold layerPoint; repeat bind_port

theorem instanceWeights_ports (v : Val) : PortsKept (instanceWeights v) := by
  unfold instanceWeights
  repeat first | monad_port | with_reducible apply powers_ports | with_reducible apply sum_ports | port_step

theorem slotRow_ports (h : Nat) (c : Claim) (first count : Nat) (ss : List Val) :
    PortsKept (slotRow h c first count ss) := by
  unfold slotRow
  repeat first | monad_port | with_reducible apply row_ports | with_reducible apply eqKernel_ports | port_step

omit inv in
include act in
private theorem walkLift {α : Type} {f : Walk α} (h : PortsKept f) : PortsKept (liftM f : Walk α) := h

include act rules in
private theorem scalarsU (n : Nat) : PortsKept (Transcript.nextScalars n) := keepPorts_list _ fun _ => rules.scalar

include act rules in
private theorem samplesU (n : Nat) : PortsKept (Transcript.samples n) := keepPorts_list _ fun _ => rules.sample

include act rules in
private theorem sampleU : PortsKept Transcript.sample := rules.sample

include act rules in
private theorem scalarU : PortsKept Transcript.nextScalar := rules.scalar

include act rules in
/-- A layer of the Keccak reduction at a height that is data keeps the predicate. -/
theorem verifyLayerU_ports (height : OneHot) (h step : Nat) (c : Claim) :
    PortsKept (Universal.KeccakGkr.verifyLayer height h step c) := by
  dsimp only [Universal.KeccakGkr.verifyLayer]
  repeat first | monad_port | with_reducible apply scalarsU | with_reducible apply sampleU
               | with_reducible apply switchedSumcheckU_ports | with_reducible apply activeRounds_ports
               | with_reducible apply sumcheck_ports | with_reducible apply sum_ports
               | with_reducible apply eqKernel_ports | with_reducible apply polyEval_ports
               | with_reducible apply row_ports | with_reducible apply atPoint_ports
               | with_reducible apply layerPoint_ports | with_reducible apply instanceWeights_ports
               | with_reducible apply walkLift | bind_transcript

include act rules in
/-- The Keccak reduction at a height that is data keeps the predicate. -/
theorem keccakReductionU_ports (height : OneHot) (h : Nat) (inst out : List Val) (ov : Val) (ins : List Val)
    (iv : Val) : PortsKept (Universal.KeccakGkr.verifyKeccak height h inst out ov ins iv) := by
  dsimp only [Universal.KeccakGkr.verifyKeccak]
  repeat first | monad_port | with_reducible apply verifyLayerU_ports | with_reducible apply samplesU
               | with_reducible apply scalarsU | with_reducible apply sampleU | with_reducible apply scalarU
               | with_reducible apply switchedSumcheckU_ports | with_reducible apply activeRounds_ports
               | with_reducible apply eqKernel_ports | with_reducible apply mle_ports
               | with_reducible apply eqEval_ports | with_reducible apply slotRow_ports
               | with_reducible apply windowsP | with_reducible apply row_ports
               | with_reducible apply dot_ports | bind_transcript

end VerifierCircuit.Proof
