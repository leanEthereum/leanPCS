module

public import VerifierCircuit.Proof.FinishUPortsSizes
public import Spec.VerifierCircuit.Universal.Multilinear

/-! # Ports of the stacking of a range

The index hints, the powers of the generator, the exponent bits, the log size and the lanes of a total, the order of
the kappas and the stacking keep the relation of each builder invariant. The steps of the order are actions on a state
over the recorder (`statePortActions`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

-- An implicit invariant keeps each lemma for each instance without an instance assumption.
variable {inv : BuilderInvariant}

attribute [local instance] statePortActions lexOrd
attribute [local irreducible] statePortActions

/-- The steps of an action on a state over the recorder. -/
macro "state_port" : tactic => `(tactic| first
  | with_reducible apply statePorts_get | with_reducible apply statePorts_option
  | with_reducible apply statePorts_lift | with_reducible apply statePorts_modify
  | with_reducible apply statePorts_set | with_reducible apply statePorts_run
  | with_reducible apply statePorts_guard | with_reducible apply statePorts_failure
  | with_reducible apply keepPorts_list | with_reducible apply keepPorts_for
  | with_reducible apply keepPorts_fold)

/-- A selection of an optional value keeps the ports when the selection of the value does. -/
theorem keepPorts_optionMap {α β : Type} (o : Option α) {f : α → Build β} (h : ∀ a, PortsKept (f a)) :
    PortsKept (o.mapM f) := by
  cases o
  · exact PortActions.pure _
  · exact keepPorts_map _ (h _)

theorem product_ports (xs : List Val) : PortsKept (product xs) :=
  keepPorts_fold _ _ fun _ _ => keepPorts_mul _ _

/-- The bit hints of an index keep the ports. -/
theorem hints_ports (value start stop : Nat) : PortsKept (Universal.hints value start stop) := by
  unfold Universal.hints; repeat bind_port

/-- The power of the generator at bits keeps the ports. -/
theorem powerOf_ports (bits : List Val) : PortsKept (Universal.powerOf bits) := by
  unfold Universal.powerOf; repeat bind_port

/-- The power of the generator at a count of blocks of a kappa keeps the ports. -/
theorem power_ports (kappa : OneHot) (count : Nat) : PortsKept (Universal.power kappa count) := OneHot.select_ports _ _

/-- The exponent bits of a power keep the ports. -/
theorem exponentBits_ports (power : Val) (exponent start stop : Nat) :
    PortsKept (Universal.exponentBits power exponent start stop) := by
  unfold Universal.exponentBits
  repeat first | monad_port | with_reducible apply hints_ports | with_reducible apply powerOf_ports | port_step

/-- The log size of a total keeps the ports. -/
theorem logSize_ports (total : Total) (floor : Nat) : PortsKept (Universal.logSize total floor) := by
  unfold Universal.logSize; repeat first | monad_port | with_reducible apply exponentBits_ports | port_step

/-- The lanes of a total keep the ports. -/
theorem lanes_ports (stack : OneHot) (bits : List Val) (total : Total) :
    PortsKept (Universal.lanes stack bits total) := by
  unfold Universal.lanes
  repeat first | monad_port | with_reducible apply OneHot.new_ports | with_reducible apply OneHot.select_ports
               | with_reducible apply eqKernel_ports | port_step

/-- The kappas of the order keep the ports. -/
theorem Order.new_ports (memory : OneHot) (heights : List OneHot) (sources : Std.TreeSet Source) :
    PortsKept (Order.new memory heights sources) := by
  dsimp only [Order.new]
  repeat first | monad_port | with_reducible apply OneHot.new_ports | with_reducible apply OneHot.mask_ports
               | with_reducible apply power_ports | port_step

private theorem greater_kept (a b : Source) : PortsKept (Order.greater a b) := by
  unfold Order.greater; repeat first | monad_port | with_reducible apply OneHot.select_ports | state_port | port_step

private theorem layOut_kept (kappas : List Source) : PortsKept (Order.layOut kappas) := by
  simp only [Order.layOut,Std.Legacy.Range.forIn_eq_forIn_range']
  repeat first | monad_port | with_reducible apply greater_kept | with_reducible apply power_ports
               | with_reducible apply mux_ports | with_reducible apply product_ports | state_port | port_step

/-- Laying out blocks end to end keeps the ports from each state of the order. -/
theorem Order.layOut_ports (kappas : List Source) (p : Order) : PortsKept ((Order.layOut kappas).run p) :=
  statePorts_run (layOut_kept kappas) p

/-- The stacking keeps the ports. -/
theorem Stacking.new_ports (memory : OneHot) (heights : List OneHot) (layout : LeanVM.Protocol.Verifier.Layout) :
    PortsKept (Stacking.new memory heights layout) := by
  unfold Stacking.new
  repeat first | monad_port | with_reducible apply Order.new_ports | with_reducible apply layOut_kept
               | with_reducible apply logSize_ports | with_reducible apply lanes_ports
               | with_reducible apply OneHot.select_ports | with_reducible apply keepPorts_optionMap | state_port
               | port_step

end VerifierCircuit.Proof
