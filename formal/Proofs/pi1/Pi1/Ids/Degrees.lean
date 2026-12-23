-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The bridge `zbDeg` of `Pi1.Ids.Build`.
module

public import Pi1.Ids.Model

@[expose] public section

/-!
# The merge polynomial's degree

`Z_bad = (y_0 + X)(y_0 + p_0)`, `y_0 = Σ_{m < r} a_{0,m} X^(2^m)` over `SHA3`'s `r` coordinate functionals: of degree
at most `2 · 2^r` (`zb_natDegree_le`, the bridge `zbDeg` at `degBad = 2 · 2^r`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Polynomial

theorem natDegree_list_sum_le (B : ℕ) : ∀ (l : List (Polynomial E)), (∀ p ∈ l, p.natDegree ≤ B) →
    l.sum.natDegree ≤ B
  | [], _ => by simp
  | p :: l, h => by
    rw [List.sum_cons]
    exact (natDegree_add_le _ _).trans (max_le (h p List.mem_cons_self)
      (natDegree_list_sum_le B l fun q hq ↦ h q (List.mem_cons_of_mem _ hq)))

/-- **A coordinate functional has degree at most `2^size`.** -/
theorem natDegree_yP_le (a : Array (Array K)) (l : ℕ) : (yP a l).natDegree ≤ 2 ^ a.size := by
  unfold yP
  refine natDegree_list_sum_le _ _ fun p hp ↦ ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
  refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans ?_)
  exact Nat.pow_le_pow_right (by norm_num) (List.mem_range.mp hm).le

theorem size_coordinateFunctionals (r : ℕ) : (coordinateFunctionals r).size = r := by
  simp [coordinateFunctionals]

/-- **`zbDeg`**: `Z_bad` has degree at most `2 · 2^r`, `r` `SHA3`'s height. -/
theorem zb_natDegree_le (D : Dep) (fd : Done) :
    (zb D fd).natDegree ≤ 2 * 2 ^ D.shape.heights.getD opSha3 0 := by
  unfold zb zBad
  set r := D.shape.heights.getD opSha3 0
  have hy := natDegree_yP_le (coordinateFunctionals r) 0
  rw [size_coordinateFunctionals] at hy
  have h1 : (1 : ℕ) ≤ 2 ^ r := Nat.one_le_two_pow
  refine (natDegree_mul_le).trans ?_
  have e1 : (yP (coordinateFunctionals r) 0 + X).natDegree ≤ 2 ^ r :=
    (natDegree_add_le _ _).trans (max_le hy (natDegree_X_le.trans h1))
  have e2 : (yP (coordinateFunctionals r) 0 + C ((flockPointAt D.κ fd).getD 0 0)).natDegree ≤ 2 ^ r :=
    (natDegree_add_le _ _).trans (max_le hy (by rw [natDegree_C]; exact Nat.zero_le _))
  omega

/-- info: 'Pi1.Ids.zb_natDegree_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Ids.zb_natDegree_le

end Pi1.Ids

end
