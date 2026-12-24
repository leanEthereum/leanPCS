module

public import Base.Keccak.Bytes
public import LeanVM.Pcs.OpenPruned
import PcsUse.Claim

/-!
# A claim's bytes decode to the claim

`LeanPcs.decodeClaim` reads a claim's bytes (`LeanPcs.claimBytes`) back: at a valid shape, the bytes of a claim on a
commitment decode to that shape, commitment and claim (`PcsUse.decodeClaim_claimBytes`). So the frame's claims, the bytes
the PIOP contract returns, are the claims it computed, as leanPCS's verifier reads them.
-/

@[expose] public section

namespace Membership.Soundness

open Spec LeanVM.Parameters

/-- The `k`-th element of elements' bytes. -/
theorem element_flatMap (xs : List E) (k : Nat) (hk : k < xs.length) :
    LeanPcs.elementOfBytes (((xs.flatMap LeanPcs.elementBytes).drop (24 * k)).take 24) = xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    rw [List.flatMap_cons]
    rcases k with _ | k
    · rw [Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (by rw [LeanPcs.length_elementBytes]),
        List.take_of_length_le (by rw [LeanPcs.length_elementBytes])]
      exact Base.Keccak.elementOfBytes_elementBytes x
    · rw [show 24 * (k + 1) = (LeanPcs.elementBytes x).length + 24 * k by rw [LeanPcs.length_elementBytes]; ring,
        ← List.drop_drop, List.drop_left]
      exact ih k (by simpa using hk)

end Membership.Soundness

end
