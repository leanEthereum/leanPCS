module

public import LeanPcs.Zk.Step.RefuseBound

/-!
# The refusals' step

`refuse_close : RefuseClose`: the Merkle-lazy world on the simulator's table, false when no
commitment is made, and the same world going on with the commitment that stands for none output
`true` with probabilities within `refuseError Q`.

They differ only if every masks is refused: on a valid shape the levels exist, and each
out-of-domain point is the hash of a fresh root, each coordinate in `K` with probability `2^-128`.
Both attempts are refused with probability at most the product of the two attempts' (`headRefused_le`).
-/

@[expose] public section

namespace LeanPcs.Zk

/-- The refusals' error as a real number is the bound of `headRefused_le`. -/
theorem refuseError_eq (Q : Nat) :
    ((refuseError Q : Rat) : ℝ) = ((Q : ℝ) + 2 ^ 41) / 2 ^ 200 := by
  unfold refuseError
  push_cast
  rfl

end LeanPcs.Zk

end
