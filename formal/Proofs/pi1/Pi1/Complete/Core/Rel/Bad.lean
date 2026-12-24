-- New here: how many challenges are degenerate for the relations at `t`.
module

public import Pi1.Complete.Core.Rel.Statement

/-!
# The degenerate challenges, counted

* **`badBeta_subset`**: for given weights, every degenerate `β` (`BadBeta`) is the fingerprint without `β` of one of
  the `|pulled| + 1` tuples (`β + v = 0` iff `β = v` in characteristic two): at most `|pulled| + 1` of them.
* **`badT_subset`**, **`badT_card`**: every degenerate `t` is one of the `2^R` points `ω_j`, `j < 2^R`,
  `R = tDigits shape`.
-/

@[expose] public section

namespace Pi1.Complete.Core

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm

theorem foldl_fingerprint_shift (weights : Array E) (l : List (E × Nat)) (a : E) :
    l.foldl (fun acc (x, s) ↦ acc + weights.getD s 0 * x) a =
      a + l.foldl (fun acc (x, s) ↦ acc + weights.getD s 0 * x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (0 + _)]
    ring

/-- A fingerprint is `β` plus its value at `β = 0`. -/
theorem fingerprint_eq (weights : Array E) (beta : E) (u : List E) :
    fingerprint weights beta u = beta + fingerprint weights 0 u := by
  unfold fingerprint
  exact foldl_fingerprint_shift weights _ beta

theorem eq_of_add_eq_zero {a b : E} (h : a + b = 0) : a = b := by
  have h' : a + b = b + b := by rw [h, CharTwo.add_self_eq_zero]
  exact add_right_cancel h'

/-- **The degenerate `β`s** are among the tuples' fingerprints at `β = 0`. -/
theorem badBeta_subset (trace : Trace) (program : Spec.KeccakVm.Program) (alphas : List E) (beta : E)
    (h : BadBeta trace program alphas beta) :
    beta ∈ ((stateTuple 1 :: pulledTuples trace program).map (fingerprint (eqTableE alphas) 0)).toFinset := by
  obtain ⟨u, hu, hz⟩ := h
  rw [fingerprint_eq] at hz
  rw [List.mem_toFinset, List.mem_map]
  exact ⟨u, hu, (eq_of_add_eq_zero hz).symm⟩

/-- At most `|pulled| + 1` degenerate `β`s. -/
theorem badBeta_card (trace : Trace) (program : Spec.KeccakVm.Program) (alphas : List E) :
    ((stateTuple 1 :: pulledTuples trace program).map (fingerprint (eqTableE alphas) 0)).toFinset.card ≤
      (pulledTuples trace program).length + 1 := by
  refine (List.toFinset_card_le _).trans ?_
  simp

/-- **The degenerate `t`s** are the points of `V_R`. -/
theorem badT_subset (shape : Shape) (t : E) (h : BadT shape t) :
    t ∈ (Finset.range (2 ^ tDigits shape)).image fun j ↦ ofK (Membership.point j) := by
  obtain ⟨j, hj, rfl⟩ := h
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩

/-- At most `2^R` degenerate `t`s. -/
theorem badT_card (shape : Shape) :
    ((Finset.range (2 ^ tDigits shape)).image fun j ↦ ofK (Membership.point j)).card ≤ 2 ^ tDigits shape :=
  Finset.card_image_le.trans (Finset.card_range _).le

end Pi1.Complete.Core

end

/-- info: 'Pi1.Complete.Core.badBeta_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.badBeta_subset

/-- info: 'Pi1.Complete.Core.badBeta_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.badBeta_card

/-- info: 'Pi1.Complete.Core.badT_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.badT_card
