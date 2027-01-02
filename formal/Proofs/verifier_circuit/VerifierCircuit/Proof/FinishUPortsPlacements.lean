module

public import VerifierCircuit.Proof.FinishUPortsStacking

/-! # Ports of the placements of a range

The placements of the committed columns and of the bus blocks, their shared values at a point, the weight of a block,
the weights of the claims on the stack and the bus selectors keep the relation of each builder invariant. The steps
that build the placements and the bus selectors are actions on a state over the recorder (`statePortActions`).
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

/-- The coordinates above a window keep the ports. -/
theorem masked_ports (above point : List Val) : PortsKept (masked above point) := by
  unfold masked; repeat bind_port

/-- The stacked weight of a block keeps the ports. -/
theorem stackedWeight_ports (indexBits point x : List Val) : PortsKept (stackedWeight indexBits point x) := by
  unfold stackedWeight; repeat bind_port

private theorem group_kept (cube : Nat) (run : List Block) (top : Nat) :
    PortsKept (Placements.group cube run top) := by
  dsimp only [Placements.group]
  repeat first | monad_port | with_reducible apply hints_ports | with_reducible apply powerOf_ports
               | with_reducible apply assertEqIf_ports | with_reducible apply mux_ports | state_port | port_step

private theorem place_kept (cube : Nat) (blocks : List Block) (top : Nat) :
    PortsKept (Placements.place cube blocks top) := by
  dsimp only [Placements.place]
  repeat first | monad_port | with_reducible apply group_kept | with_reducible apply exponentBits_ports
               | with_reducible apply keepPorts_allM | state_port | port_step

private theorem placeSlots_kept (slots : List (Nat × Block)) (qkeccak : Block) (width top : Nat) :
    PortsKept (Placements.placeSlots slots qkeccak width top) := by
  dsimp only [Placements.placeSlots]
  repeat first | monad_port | with_reducible apply group_kept | with_reducible apply exponentBits_ports
               | with_reducible apply keepPorts_allM | with_reducible apply keepPorts_discard | state_port | port_step

/-- The placements keep the ports. -/
theorem Placements.new_ports (stacking : Stacking) (layout : LeanVM.Protocol.Verifier.Layout) :
    PortsKept (Placements.new stacking layout) := by
  dsimp only [Placements.new]
  repeat first | monad_port | with_reducible apply place_kept | with_reducible apply placeSlots_kept | state_port
               | port_step

/-- The values that the places of a cube share at a point keep the ports. -/
theorem Placements.atCube_ports (p : Placements) (cube : Nat) (point : List Val) : PortsKept (p.atCube cube point) := by
  dsimp only [Placements.atCube]
  repeat first | monad_port | with_reducible apply stackedWeight_ports | with_reducible apply OneHot.select_ports
               | port_step

/-- The values that the places of the stack share at a point keep the ports. -/
theorem Placements.atStack_ports (p : Placements) (x : List Val) : PortsKept (p.atStack x) :=
  Placements.atCube_ports p 0 x

/-- The weight of a block at a point keeps the ports. -/
theorem Placements.weight_ports (p : Placements) (place : Place) (shared : At) : PortsKept (p.weight place shared) := by
  unfold Placements.weight
  repeat first | monad_port | with_reducible apply stackedWeight_ports | with_reducible apply masked_ports
               | with_reducible apply mux_ports | port_step

/-- The weights of the claims on the stack keep the ports. -/
theorem Placements.onStack_ports (p : Placements) (claims : List ColumnClaim) (shared : At) :
    PortsKept (p.onStack claims shared) := by
  dsimp only [Placements.onStack]
  repeat first | monad_port | with_reducible apply stackedWeight_ports
               | with_reducible apply Placements.weight_ports | port_step

/-- The weight above the window of a column keeps the ports. -/
theorem Placements.above_ports (p : Placements) (column : Nat) (shared : At) : PortsKept (p.above column shared) := by
  unfold Placements.above; repeat first | monad_port | with_reducible apply Placements.weight_ports | port_step

/-- The bus selectors of a side keep the ports from each state of the placements. -/
theorem Placements.busSelectors_ports (side : Nat) (point : List Val) (p : Placements) :
    PortsKept ((Placements.busSelectors side point).run p) := by
  apply statePorts_run
  dsimp only [Placements.busSelectors]
  repeat first | monad_port | with_reducible apply Placements.atCube_ports
               | with_reducible apply Placements.weight_ports
               | with_reducible apply statePorts_vector | state_port | port_step

end VerifierCircuit.Proof
