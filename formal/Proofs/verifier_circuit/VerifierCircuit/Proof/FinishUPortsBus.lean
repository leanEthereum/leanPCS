module

public import VerifierCircuit.Proof.FinishUPortsTranscript
public import VerifierCircuit.Proof.FinishUPortsPlacements
import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.FinishUPortsTable

/-! # Ports of the bus of a range

For each instance of `TranscriptRulesU`, the children of a bus GKR step, a layer, the batched GKR over the slots of a
depth that is data and the bus balance keep the predicate of the instance. The switched steps take the rule `switched`
with `flushes_children` and `flushes_layer`, and the bus selectors their ports from each state of the placements.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

variable [inv : BuilderInvariant] [act : PortActions Walk] [rules : TranscriptRulesU inv act]

omit act rules

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
/-- The slots of the bus GKR keep the ports. -/
theorem GkrSlots.new_ports (depth : OneHot) : PortsKept (GkrSlots.new depth) := by
  unfold GkrSlots.new
  repeat first | monad_port | with_reducible apply OneHot.mask_ports | with_reducible apply OneHot.select_ports

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem nonzero_ports (v : Val) : PortsKept (Val.assertNonzero v) := by
  unfold Val.assertNonzero; repeat bind_port

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem index_ports (xs : List Val) : PortsKept (indexMle xs) := by
  unfold indexMle; repeat bind_port

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem padding_ports (a b : List Val) : PortsKept (paddingWeight a b) := by
  unfold paddingWeight; repeat bind_port

set_option linter.concreteInstances false in -- Callers select the builder invariant locally.
theorem addTerms_ports (f : SymForm) (t : List (List Nat × Val)) (w : Val) : PortsKept (f.addTerms t w) := by
  unfold SymForm.addTerms; repeat bind_port

variable {inv act} in
include act rules in
private theorem switchedLists (sel : Val) (keep : List Val × List Val) {step : Walk (List Val × List Val)}
    (flush : Flushes step) (h : PortsKept step) : PortsKept (Transcript.switched sel keep step) :=
  rules.switched sel keep flush h fun a => Mux.prod_ports (Mux.list_ports fun x y => Mux.val_ports x sel y)
    (Mux.list_ports fun x y => Mux.val_ports x sel y) a keep

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
/-- The children of a bus GKR step keep the predicate. -/
theorem childrenU_ports (values : List Val) (claim combiner : Val) (step : Nat) :
    PortsKept (Universal.children values claim combiner step) := by
  unfold Universal.children
  repeat first | monad_port | with_reducible apply rules.nextScalarOr | with_reducible apply rules.samples
               | with_reducible apply product_ports | with_reducible apply polyEval_ports
               | with_reducible apply mle_ports | bind_transcript

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
/-- A bus GKR layer after the root keeps the predicate. -/
theorem layerU_ports (even : Val) (values point : List Val) : PortsKept (Universal.layer even values point) := by
  dsimp only [Universal.layer]
  repeat first | monad_port | with_reducible apply switchedSumcheckU_ports | with_reducible apply childrenU_ports
               | with_reducible apply rules.sample
               | with_reducible apply polyEval_ports | bind_transcript

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
/-- The batched GKR over the slots of a depth that is data keeps the predicate. -/
theorem verifyGkrGrandProductsU_ports (slots : GkrSlots) : PortsKept (Universal.verifyGkrGrandProducts slots) := by
  unfold Universal.verifyGkrGrandProducts
  repeat first | monad_port
               | with_reducible apply switchedLists (inv := inv) _ _ (flushes_children _ _ _ Nat.zero_lt_one)
               | with_reducible apply switchedLists (inv := inv) _ _ (flushes_children _ _ _ Nat.zero_lt_two)
               | with_reducible apply switchedLists (inv := inv) _ _ (flushes_layer _ _ _)
               | with_reducible apply childrenU_ports | with_reducible apply layerU_ports
               | with_reducible apply polyEval_ports
               | with_reducible exact rules.sample | with_reducible exact rules.scalar
               | bind_transcript

set_option linter.concreteInstances false in -- Callers select the invariant and walk actions locally.
include act rules in
/-- The bus balance at the depth and the heights of the class keeps the predicate. -/
theorem busBalanceU_ports (l : LeanVM.Protocol.Verifier.Layout) (counts : Counts) (placements : Placements)
    (rows : List (List Val)) (input : Digest) :
    PortsKept (Universal.verifyBusBalance l counts placements rows input) := by
  dsimp only [Universal.verifyBusBalance]
  repeat first | monad_port | with_reducible apply verifyGkrGrandProductsU_ports
               | with_reducible apply GkrSlots.new_ports | with_reducible apply Placements.busSelectors_ports
               | with_reducible apply rules.samples | with_reducible apply rules.nextScalars
               | with_reducible exact rules.sample | with_reducible exact rules.scalar
               | with_reducible apply nonzero_ports | with_reducible apply Bus.masked_ports
               | with_reducible apply OneHot.mask_ports | with_reducible apply index_ports
               | with_reducible apply padding_ports | with_reducible apply addTerms_ports
               | with_reducible apply evaluate_ports | with_reducible apply eqKernel_ports
               | with_reducible apply dot_ports | with_reducible apply sum_ports | bind_transcript

end VerifierCircuit.Proof
