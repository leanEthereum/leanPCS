module

public import LeanPcs.Zk.Step.RefuseBound

/-!
# The refusals' error

`refuseError_eq`: the refusals' error `refuseError Q` as a real number is the bound of `headRefused_le`. The
refusals' step (`refuse_close`) is `LeanPcs.Zk.Masked.Step.RefuseClose`'s.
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
