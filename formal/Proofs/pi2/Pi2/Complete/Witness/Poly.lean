module

public import Pi2.Complete.Witness.Zero
public import Pi2.Complete.Iface

/-!
# π2's honest witness: its polynomial and its reads

`wPoly` (what `W` commits, read at `t`'s digits) takes the witness's words on `V_m` (`wPoly_eval_omega`: the `B`
coefficients of the novel ones, as `Pi2.Sound.valueAt_setupWords` for the setup); the plan's reads, when every port is
named or zero (`readsShaped`), are the claim hashes' ports' limbs, big-endian (`reads_eq`), whose scalars, as the
verifier reads them, are the statement's words and each hash's five (`scalarsOf_hashes`).
-/

@[expose] public section

namespace Pi2.Complete

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Circuit Pi2.Sound
open Pi2.Piop (omega)

/-! ## The witness's polynomial -/

/-- **A table's `B` coefficients of its novel ones take its values on `V_m`.** -/
theorem valueAt_subsetSums (m : ℕ) (h36 : m ≤ extBasis) (vals : Array K) (hvs : vals.size = 2 ^ m) {i : ℕ}
    (hi : i < 2 ^ m) :
    valueAt m (subsetSums m (Spec.Membership.coefficients m 0 vals)).toList i = vals.getD i 0 := by
  set co := Spec.Membership.coefficients m 0 vals with hco
  have hcs : co.size = 2 ^ m := by rw [hco, Membership.Claims.Ntt.coefficients_size, hvs]
  have hB : Membership.Claims.Ntt.CantorUpTo m := Membership.Claims.Ntt.cantorUpTo h36
  have hw : ∀ k < 2 ^ m, (subsetSums m co).toList.getD k 0 = ssF m (fun q ↦ co.getD q 0) k := by
    intro k hk
    rw [← Pi2.Circuit.arr_getD_toList]
    exact subsetSums_getD co m k (by rw [hcs]; exact hk)
  set d : ℕ → K := fun l ↦ point (i >>> l) with hd
  have hval : valueAt m (subsetSums m co).toList i = ∑ j ∈ range (2 ^ m), co.getD j 0 * nBasis m j d := by
    rw [← bSum_subsetSumsF d m]
    unfold valueAt bBasis
    exact sum_congr rfl fun k hk ↦ by rw [hw k (mem_range.mp hk)]
  have hv := Membership.Claims.Ntt.values_getD_K hB h36 0 co hcs hi
  rw [hco, Membership.Claims.Ntt.values_coefficients_K m 0 vals hvs, ← hco] at hv
  rw [hval, hv]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]
  congr 1
  unfold Membership.Claims.Ntt.X nBasis
  refine prod_congr rfl fun l hl ↦ ?_
  rw [zero_add, Membership.Claims.Ntt.iterate_point hB h36 hi (mem_range.mp hl).le, membership_point_eq]
  simp only [d, Nat.shiftRight_eq_div_pow]

/-- **The witness's polynomial takes its words on `V_m`.** -/
theorem wPoly_eval_omega {m : ℕ} (h36 : m ≤ extBasis) (w : Array K) {i : ℕ} (hi : i < 2 ^ m) :
    (wPoly m w).eval (omega i) = kE (w.getD i 0) := by
  unfold wPoly
  rw [eval_mlePoly_omega _ _ (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) h36)),
    valueAt_subsetSums m h36 _ (by rw [Spec.Membership.padTo, Array.size_ofFn]) hi]
  unfold Spec.Membership.padTo
  rw [getD_ofFn _ hi]

end Pi2.Complete

end

/-- info: 'Pi2.Complete.wPoly_eval_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.wPoly_eval_omega
