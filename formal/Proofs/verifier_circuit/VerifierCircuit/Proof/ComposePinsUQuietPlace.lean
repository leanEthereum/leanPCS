module

public import VerifierCircuit.Proof.ComposePinsUQuiet
import Batteries.Control.Lemmas

/-! # Universal steps of the sizes and placements that perform no join

The WHIR ladder of the sizes, the weights of the placements and the bus selectors perform no join.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- `Placements.atCube` performs no join. -/
theorem Placements.atCube_quiet (p : Placements) (cube : Nat) (point : List Val) : Quietly (p.atCube cube point) := by
  unfold Placements.atCube; repeat (first | apply Quietly.vector | quiet_step)

/-- `Placements.weight` performs no join. -/
theorem Placements.weight_quiet (p : Placements) (place : Place) (shared : At) : Quietly (p.weight place shared) := by
  unfold Placements.weight; repeat quiet_step

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply Placements.atCube_quiet | apply Placements.weight_quiet)

/-- `Placements.onStack` performs no join. -/
theorem Placements.onStack_quiet (p : Placements) (claims : List ColumnClaim) (shared : At) :
    Quietly (p.onStack claims shared) := by
  unfold Placements.onStack; repeat quiet_step

/-- `Placements.above` performs no join. -/
theorem Placements.above_quiet (p : Placements) (column : Nat) (shared : At) : Quietly (p.above column shared) := by
  unfold Placements.above; repeat quiet_step

/-- `Whir.Ladder.pick` performs no join. -/
theorem Whir.Ladder.pick_quiet (ladder : Whir.Ladder) (value : Whir.Config → Val) : Quietly (ladder.pick value) := by
  unfold Whir.Ladder.pick; repeat quiet_step

/-- `Whir.Ladder.masks` performs no join. -/
theorem Whir.Ladder.masks_quiet (ladder : Whir.Ladder) (count : Whir.Config → Option Nat) :
    Quietly (ladder.masks count) := by
  unfold Whir.Ladder.masks; repeat (first | apply Whir.Ladder.pick_quiet | quiet_step)

/-- `Whir.Ladder.level` performs no join. -/
theorem Whir.Ladder.level_quiet (ladder : Whir.Ladder) (level : Nat) (heights : List Val) :
    Quietly (ladder.level level heights) := by
  unfold Whir.Ladder.level; repeat (first | apply Whir.Ladder.pick_quiet | apply Whir.Ladder.masks_quiet | quiet_step)

/-- `Whir.Ladder.new` performs no join. -/
theorem Whir.Ladder.new_quiet (stack rate lanes : OneHot) (configs : List (List Whir.Config)) :
    Quietly (Whir.Ladder.new stack rate lanes configs) := by
  unfold Whir.Ladder.new
  repeat (first | apply Whir.Ladder.level_quiet | apply Whir.Ladder.masks_quiet | quiet_step)

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply Whir.Ladder.pick_quiet | apply Whir.Ladder.masks_quiet | apply Whir.Ladder.new_quiet)

/-- The bus selectors perform no join from each state. -/
theorem Placements.busSelectors_quiet (side : Nat) (point : List Val) :
    StateQuietly (Placements.busSelectors side point) := by
  unfold Placements.busSelectors
  simp only [liftM,monadLift,MonadLift.monadLift]
  repeat (first
    | apply StateQuietly.get | apply StateQuietly.option | apply StateQuietly.set | apply StateQuietly.vector
    | apply StateQuietly.list | apply StateQuietly.pure | apply StateQuietly.bind | apply StateQuietly.lift
    | quiet_step)

end VerifierCircuit.Proof.Pins
