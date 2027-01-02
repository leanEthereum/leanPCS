module

public import VerifierCircuit.Proof.FinishUPortsStacking
public import Spec.VerifierCircuit.Universal.Counts

/-! # Ports of the sizes of the class of a run

The selections of the WHIR ladder by the stack log and the rate, the ladder and the sizes of the class keep the
relation of each builder invariant.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

-- An implicit invariant keeps each lemma for each instance without an instance assumption.
variable {inv : BuilderInvariant}

/-- The value of the class among the ladders keeps the ports. -/
theorem Whir.Ladder.pick_ports (ladder : Whir.Ladder) (value : Whir.Config → Val) : PortsKept (ladder.pick value) := by
  dsimp only [Whir.Ladder.pick]; repeat first | monad_port | with_reducible apply OneHot.select_ports | port_step

/-- The masks of a count of the class keep the ports. -/
theorem Whir.Ladder.masks_ports (ladder : Whir.Ladder) (count : Whir.Config → Option Nat) :
    PortsKept (ladder.masks count) := by
  unfold Whir.Ladder.masks; repeat first | monad_port | with_reducible apply Whir.Ladder.pick_ports | port_step

/-- A level of the ladder keeps the ports. -/
theorem Whir.Ladder.level_ports (ladder : Whir.Ladder) (level : Nat) (heights : List Val) :
    PortsKept (ladder.level level heights) := by
  dsimp only [Whir.Ladder.level]
  repeat first | monad_port | with_reducible apply Whir.Ladder.pick_ports | with_reducible apply Whir.Ladder.masks_ports
               | port_step

/-- The ladder of the class keeps the ports. -/
theorem Whir.Ladder.new_ports (stack rate lanes : OneHot) (configs : List (List Whir.Config)) :
    PortsKept (Whir.Ladder.new stack rate lanes configs) := by
  dsimp only [Whir.Ladder.new]
  repeat first | monad_port | with_reducible apply Whir.Ladder.level_ports
               | with_reducible apply Whir.Ladder.masks_ports
               | port_step

/-- The sizes of the class keep the ports. -/
theorem Counts.new_ports (memory : OneHot) (heights : List OneHot) (rate : OneHot) (l :
                                                                                     LeanVM.Protocol.Verifier.Layout) :
    PortsKept (Counts.new memory heights rate l) := by
  unfold Counts.new
  repeat first | monad_port | with_reducible apply Stacking.new_ports | with_reducible apply Whir.Ladder.new_ports
               | port_step

end VerifierCircuit.Proof
