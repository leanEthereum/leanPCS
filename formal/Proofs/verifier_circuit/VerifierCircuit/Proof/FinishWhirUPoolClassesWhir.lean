module

public import VerifierCircuit.Proof.FinishWhirUClassesLevelFrontWhir
public import VerifierCircuit.Proof.FinishWhirUPoolClassesLevel

/-! # Copy classes of WHIR on the pool openings

WHIR on the pool openings keeps the classes of the input words and the front classes, and its closed pool has the
evidence `PoolReachedU` with the activity words and the height entries after entry 0 of the ladder as the walk words
(`verifyWhirU_poolClasses`).
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit
open LeanPCS.Spec.VerifierCircuit.Universal.Whir (Ladder)
attribute [local instance] growthInvariant

/-- The cell words of the activity and of the height entries after entry 0 of each level of a ladder. These are the
ladder words that the serializer reads. -/
def LadderWord (ladder : Ladder) (i : Word) : Prop :=
  ∃ v ∈ ladder.levels.flatMap (fun slot => slot.active :: slot.height.entries.drop 1), ∃ c ∈ v.cells, i ∈ c.toList

/-- WHIR on the pool openings keeps the classes of the input words and the front classes, and the closed pool has the
evidence `PoolReachedU` with the activity words and the height entries after entry 0 of the ladder as the walk
words. The hypotheses are those of `verifyWhirU_frontClasses` that the pool openings do not discharge. -/
theorem verifyWhirU_poolClasses (opening : Universal.Opening) {s : Builder} {tr : Transcript} (hs : ForestReady s)
    (empty : tr.sponge.pending = []) (clear : tr.sponge.ground = none) (front : FrontClasses s tr)
    (basis : ∀ p, KeepsPorts (opening.basis p)) (quiet : ∀ p, Pins.Quietly (opening.basis p))
    (depth : ∀ slot ∈ opening.ladder.levels, slot.counts.length ≤ 1 ∨ 2 ≤ slot.height.low)
    (target : DataValue s opening.target ∧ opening.target.offset = 0 ∨ FoldsAt opening.ladder 0) :
    InputWalk s tr (Universal.Whir.verifyWhir Universal.Merkle.openings opening)
      (fun r u b => PoolReachedU (fun _ => LadderWord opening.ladder) r.2 b ∧ FrontClasses b u) :=
  verifyWhirU_frontClasses (poolOpeningsClasses (W := fun _ => LadderWord opening.ladder) fun w _ _ _ => w)
    (fun _ _ _ _ _ _ => poolOpenings_empty _ _ _ _ _ _) opening hs empty clear front basis quiet
    (fun v hv c hc _ hi => ⟨v, hv, c, hc, hi⟩) depth target

end VerifierCircuit.Proof
