module

public import VerifierCircuit.Proof.WalkOffsetRounds
public import Spec.VerifierCircuit.Universal.Bus

/-! # The count of the claims of the bus

Each run of the bus of a range returns the three memory claims and the two counter claims (`verifyBusBalanceU_count`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem nextScalars_length (n : Nat) : WalkReturns (Transcript.nextScalars n) (·.length = n) := by
  have each (xs : List Nat) : WalkReturns (xs.mapM fun _ => Transcript.nextScalar) (·.length = xs.length) := by
    induction xs with
    | nil => exact WalkReturns.pure rfl
    | cons x xs ih =>
      rw [List.mapM_cons]
      exact WalkReturns.skip _ fun _ => ih.bind fun _ h => WalkReturns.pure (by simp [h])
  unfold Transcript.nextScalars
  simpa using each (List.range n)

theorem verifyBusBalanceU_count (l : LeanVM.Protocol.Verifier.Layout) (counts : Universal.Counts)
    (placements : Universal.Placements) (rows : List (List Val)) (input : Digest) :
    WalkReturns (Universal.verifyBusBalance l counts placements rows input) (fun bus => bus.claims.length = 5) := by
  unfold Universal.verifyBusBalance
  iterate 7 refine WalkReturns.skip _ fun _ => ?_
  refine (nextScalars_length 3).bind fun memory three => ?_
  repeat first
    | exact WalkReturns.pure (by simp [three])
    | refine WalkReturns.skip _ fun _ => ?_

end VerifierCircuit.Proof
