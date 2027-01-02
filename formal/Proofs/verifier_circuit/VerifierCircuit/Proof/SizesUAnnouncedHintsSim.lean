module

public import VerifierCircuit.Proof.SizesUAnnouncedPlaceSim
public import VerifierCircuit.Proof.SizesUAnnounced

/-! # The ladder of the counts reads only the values of the builder

A run of `ladderOf` reads only the values and the constants of the builder (`ladderOf_sim`), as the runs of
`OneHot.new` and `Stacking.new` do.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder)

attribute [local instance 2000] simActions stateSimActions
attribute [local irreducible] simActions stateSimActions

private theorem sim_pick (ladder : Ladder) (value : Config → Val) : PortsKept (ladder.pick value) := by
  dsimp only [Ladder.pick]; repeat first | with_reducible apply sim_select | sim_arith

private theorem sim_masks (ladder : Ladder) (count : Config → Option Nat) : PortsKept (ladder.masks count) := by
  unfold Ladder.masks; repeat first | with_reducible apply sim_pick | sim_arith

private theorem sim_level (ladder : Ladder) (level : Nat) (heights : List Val) :
    PortsKept (ladder.level level heights) := by
  dsimp only [Ladder.level]
  repeat first | with_reducible apply sim_pick | with_reducible apply sim_masks | sim_arith

theorem ladderOf_sim (stack rate lanes : OneHot) : Sim (ladderOf stack rate lanes) := by
  apply sim_of_kept
  unfold ladderOf
  dsimp only [Ladder.new]
  repeat first | with_reducible apply sim_level | with_reducible apply sim_masks | sim_arith

end VerifierCircuit.Proof
