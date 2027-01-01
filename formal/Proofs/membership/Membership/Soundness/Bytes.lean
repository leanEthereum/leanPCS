module

public import Base.Keccak.Bytes
public import LeanPcs.OpenPruned
import PcsUse.Claim

/-!
# Elements' bytes decode to the elements

**`element_flatMap`**: the `k`-th 24-byte word of the concatenated bytes of elements of `E` decodes to the `k`-th
element. (A claim's bytes decode to the claim by `PcsUse.decodeClaim_claimBytes`.)
-/

open LeanPCS

@[expose] public section

namespace Membership.Soundness

open Spec Spec.Field

/-- The `k`-th element of elements' bytes. -/
theorem element_flatMap (xs : List E) (k : Nat) (hk : k < xs.length) :
    Spec.LeanPcs.elementOfBytes (((xs.flatMap Spec.LeanPcs.elementBytes).drop (24 * k)).take 24) = xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    rw [List.flatMap_cons]
    rcases k with _ | k
    · rw [Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (by rw [LeanPcs.length_elementBytes]),
        List.take_of_length_le (by rw [LeanPcs.length_elementBytes])]
      exact Base.Keccak.elementOfBytes_elementBytes x
    · rw [show 24 * (k + 1) = (Spec.LeanPcs.elementBytes x).length + 24 * k by rw [LeanPcs.length_elementBytes]; ring,
        ← List.drop_drop, List.drop_left]
      exact ih k (by simpa using hk)

end Membership.Soundness

end
