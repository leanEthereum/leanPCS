module

public import VerifierCircuit.Proof.ComposePinsUQuietPlace
public import VerifierCircuit.Proof.RingSwitchUFinish
import Batteries.Control.Lemmas

/-! # The basis of the walk of a range performs no join

Each call of the basis that a run of the walk of a range returns performs no join (`walkU_basis_quiet`, the twin of
`recorded_basis_quiet`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- The weight of the out-of-domain claim performs no join at any point. -/
theorem readOodU_quietWeight (stack : OneHot) :
    WalkReturns (Universal.readOod stack) (fun c => ∀ x, Pins.Quietly (c.1 x)) := by
  unfold Universal.readOod
  exact WalkReturns.skip _ fun _ => WalkReturns.skip _ fun z => WalkReturns.skip _ fun _ =>
    WalkReturns.pure fun x => Pins.eqEval_quiet z x

/-- The basis that the walk of a range returns performs no join at any point. -/
theorem walkU_quietBasis (l : LeanVM.Protocol.Verifier.Layout) (r : Range) (input : Digest) :
    WalkReturns (Universal.walk l r input) (fun res => ∀ x, Pins.Quietly (res.opening.basis x)) := by
  unfold Universal.walk
  repeat first
    | with_reducible refine WalkReturns.bind (readOodU_quietWeight _) fun ood hood => ?_
    | with_reducible refine WalkReturns.bind (ringSwitchU_quietWeight _ _ _) fun rs hrs => ?_
    | with_reducible refine WalkReturns.skip _ fun _ => ?_
    | split
  case h_2 => exact ⟨fun run => by simp [Option.failure_eq_none] at run⟩
  refine WalkReturns.pure fun x => ?_
  repeat first | apply Pins.Placements.atCube_quiet | apply Pins.Placements.above_quiet
               | apply Pins.Placements.onStack_quiet | apply Pins.Val.mul_quiet | apply Pins.dot_quiet
               | exact hrs _ | exact hood _ | quiet_step

/-- Each call of the basis that a run of the walk of a range returns performs no join. -/
theorem walkU_basis_quiet {l r ws x y a b} {res : Universal.WalkResult}
    (run : ((Universal.walk l r ws).run x).run a = some ((res,y),b)) (point : List Val) :
    Pins.Quietly (res.opening.basis point) :=
  (walkU_quietBasis l r ws).run run point

end VerifierCircuit.Proof
