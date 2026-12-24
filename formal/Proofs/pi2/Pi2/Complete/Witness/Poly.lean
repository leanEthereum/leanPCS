module

public import Pi2.Complete.Witness.Zero
public import Pi2.Complete.Iface

/-!
# π2's honest witness: its polynomial

`wPoly` (what `W` commits, read at `t`'s digits) takes the witness's words on `V_m` (`wPoly_eval_omega`: the `B`
coefficients of the novel ones, `Pi2.Sound.valueAt_subsetSums`).
-/

@[expose] public section

namespace Pi2.Complete

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Circuit Pi2.Sound
open Pi2.Piop (omega)

/-! ## The witness's polynomial -/

/-- **The witness's polynomial takes its words on `V_m`.** -/
theorem wPoly_eval_omega {m : ℕ} (h36 : m ≤ extBasis) (w : Array K) {i : ℕ} (hi : i < 2 ^ m) :
    (wPoly m w).eval (omega i) = kE (w.getD i 0) := by
  unfold wPoly
  rw [eval_mlePoly_omega _ _ (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) h36)),
    valueAt_subsetSums h36 _ (by rw [Spec.Membership.padTo, Array.size_ofFn]) hi]
  unfold Spec.Membership.padTo
  rw [getD_ofFn _ hi]

end Pi2.Complete

end

/-- info: 'Pi2.Complete.wPoly_eval_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.wPoly_eval_omega
