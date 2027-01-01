module

public import Pi1.Rounds.FoldMle

/-!
# The joint sumcheck's sum as products of three tables

`Joint` is `Σ_(k<n) Σ_(i ∈ {0,1}^V) A_k(i) B_k(i) C_k(i)`, each table read multilinearly and folded low coordinate
first (`Pi1.Rounds.foldAll`), as `Pi1.Rounds.ProdSum` is for two. Its partial sum after the challenges `r` is `T r`,
and the true round polynomial there is `H r`, of degree at most `3` (`deg_H`), with `H r (x) = T (r ++ [x])`
(`eval_H`) and `T r = H r (0) + H r (1)` (`T_eq`). At a full point `T r` is the sum of the products of the tables'
extensions (`T_full`). π1's sumcheck on the rows is one `Joint`. The packed χ argument's terms and those of the other
parts of π1 are its products.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Finset Polynomial Pi1.Rounds
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- **A sum of products of three tables** over `vars` variables. -/
structure Joint where
  vars : ℕ
  n : ℕ
  A : ℕ → ℕ → E
  B : ℕ → ℕ → E
  C : ℕ → ℕ → E

namespace Joint

variable (J : Joint)

/-- The true partial sum after the challenges `r`. -/
def T (r : List E) : E :=
  ∑ k ∈ range J.n, ∑ i ∈ range (2 ^ (J.vars - r.length)),
    foldAll (J.A k) r i * foldAll (J.B k) r i * foldAll (J.C k) r i

/-- The true round polynomial after the challenges `r`. -/
noncomputable def H (r : List E) : Polynomial E :=
  ∑ k ∈ range J.n, ∑ i ∈ range (2 ^ (J.vars - r.length - 1)),
    ProdSum.lin (foldAll (J.A k) r) i * ProdSum.lin (foldAll (J.B k) r) i * ProdSum.lin (foldAll (J.C k) r) i

theorem eval_H (r : List E) (x : E) : (J.H r).eval x = J.T (r ++ [x]) := by
  unfold H T
  simp only [eval_finsetSum, Polynomial.eval_mul, ProdSum.eval_lin, List.length_append, List.length_singleton,
    foldAll_append]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show J.vars - (r.length + 1) = J.vars - r.length - 1 by omega]

theorem T_eq (r : List E) (hr : r.length < J.vars) : J.T r = (J.H r).eval 0 + (J.H r).eval 1 := by
  unfold H T
  simp only [eval_finsetSum, Polynomial.eval_mul, ProdSum.eval_lin]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_add_distrib, show J.vars - r.length = (J.vars - r.length - 1) + 1 by omega, pow_succ, mul_comm,
    ProdSum.sum_range_two_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ a b : E, a + 1 * (a + b) = b := fun a b ↦ by
    linear_combination a * (CharTwo.two_eq_zero : (2 : E) = 0)
  simp only [foldT, zero_mul, add_zero, h1]

theorem deg_H (r : List E) : (J.H r).natDegree ≤ 3 := by
  unfold H
  refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  have hl : ∀ f : ℕ → E, (ProdSum.lin f i).natDegree ≤ 1 := fun f ↦ natDegree_CX_le _ _
  refine natDegree_mul_le.trans ?_
  have h1 := (natDegree_mul_le (p := ProdSum.lin (foldAll (J.A k) r) i)
    (q := ProdSum.lin (foldAll (J.B k) r) i))
  have := hl (foldAll (J.A k) r)
  have := hl (foldAll (J.B k) r)
  have := hl (foldAll (J.C k) r)
  omega

/-- At a full point the partial sum is the sum of the products of the tables' extensions there. -/
theorem T_full (r : List E) (hr : r.length = J.vars) :
    J.T r = ∑ k ∈ range J.n, foldAll (J.A k) r 0 * foldAll (J.B k) r 0 * foldAll (J.C k) r 0 := by
  unfold T
  rw [hr, Nat.sub_self, pow_zero]
  simp

end Joint

end Pi1.Proof

end
