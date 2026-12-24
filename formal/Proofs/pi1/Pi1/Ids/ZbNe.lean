-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The bridge `zbNe` of `Pi1.Ids.Build` (legacy
-- `b928045d:formal/legacy/UniSound/UniSound/Ids/Cvec.lean`'s `zBad_ne_zero`, there from `FunctionalsCorrect`; here from one
-- coefficient of `y_0`).
module

public import Pi1.Ids.Degrees
public import Pi1.Sound.Inst.Parts

@[expose] public section

/-!
# The merge polynomial is not zero

`Z_bad = (y_0 + X)(y_0 + p_0)`, `y_0 = Σ_m a_{0,m} X^(2^m)` (`zBad`, the verifier's `coordinate_functionals`,
`crates/leanvm/univariate/src/domain.rs`). At both reference shapes `a_{0,1} ≠ 0` (`SHA3`'s heights `15`, `11`,
evaluated by the kernel), so both factors have the coefficient `a_{0,1}` at `X²` and neither is zero
(**`zb_ne_zero`**, the bridge `zbNe`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Polynomial

theorem listSum_map_range {R : Type} [AddCommMonoid R] (f : ℕ → R) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, listSum_map_range f n, Finset.sum_range_succ]
    simp

/-- **`y_l`'s coefficient at `X²`** is `a_{l,1}`. -/
theorem yP_coeff_two (a : Array (Array K)) (l : ℕ) (h : 2 ≤ a.size) :
    (yP a l).coeff 2 = ofK ((a.getD l #[]).getD 1 0) := by
  unfold yP
  rw [listSum_map_range, show ∀ p : Polynomial E, p.coeff 2 = Polynomial.lcoeff E 2 p from fun _ ↦ rfl, map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single 1]
  · rw [coeff_C_mul_X_pow]; simp
  · intro m _ hm
    rw [coeff_C_mul_X_pow]
    split_ifs with h2
    · exfalso
      rcases m with _ | _ | m
      · simp at h2
      · exact hm rfl
      · have : 2 ^ 2 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    · rfl
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- `a_{0,1}` at `SHA3`'s height at the reference shape. -/
theorem cf15_ne : ((coordinateFunctionals 15).getD 0 #[]).getD 1 0 ≠ 0 := by decide +kernel

/-- `a_{0,1}` at `SHA3`'s height at 8 signatures. -/
theorem cf11_ne : ((coordinateFunctionals 11).getD 0 #[]).getD 1 0 ≠ 0 := by decide +kernel

theorem cf_ne_of_shape {S : Shape} (hs : S ∈ Security.Pi1.shapes) :
    2 ≤ (coordinateFunctionals (S.heights.getD opSha3 0)).size ∧
      ((coordinateFunctionals (S.heights.getD opSha3 0)).getD 0 #[]).getD 1 0 ≠ 0 := by
  rw [size_coordinateFunctionals]
  rcases Pi1.Sound.Inst.shape_cases hs with rfl | rfl
  · exact ⟨by decide, cf15_ne⟩
  · exact ⟨by decide, cf11_ne⟩

/-- **`zbNe`**: at both reference shapes, `Z_bad ≠ 0`. -/
theorem zb_ne_zero (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) (fd : Done) : zb D fd ≠ 0 := by
  obtain ⟨h2, hne⟩ := cf_ne_of_shape hs
  have hc : ofK ((((coordinateFunctionals (D.shape.heights.getD opSha3 0)).getD 0 #[]).getD 1 0)) ≠ 0 := by
    intro h
    exact hne (ofK_injective (h.trans (map_zero (algebraMap K E)).symm))
  unfold zb zBad
  refine mul_ne_zero (fun h ↦ hc ?_) (fun h ↦ hc ?_)
  · have := congrArg (·.coeff 2) h
    simp only [coeff_add, coeff_X, coeff_zero, yP_coeff_two _ _ h2] at this
    simpa using this
  · have := congrArg (·.coeff 2) h
    simp only [coeff_add, coeff_C, coeff_zero, yP_coeff_two _ _ h2] at this
    simpa using this

end Pi1.Ids

end

/-- info: 'Pi1.Ids.zb_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.zb_ne_zero
