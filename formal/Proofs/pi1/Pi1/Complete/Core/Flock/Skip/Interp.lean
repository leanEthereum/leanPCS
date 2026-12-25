-- New here: the skip's interpolation over sixteen nodes.
module

public import Pi1.Complete.Core.Flock.Skip.Poly

/-!
# The interpolation over `φ(0) … φ(15)`

The code's `lagrangeWeights 16 z` is the Lagrange basis over the sixteen nodes at `z` (`lagrangeWeights16`), so the
interpolation of the values of a polynomial of degree below `16` at the nodes is the polynomial at `z`
(`dot_eq_eval`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Flock.Skip

open LeanVM.Parameters Spec Spec.Pi1 Finset Polynomial

/-- The nodes `φ(0) … φ(15)`. -/
def node16 (q : Fin (2 ^ 4)) : E := KeccakVmProofs.UniStatement.Flock.phi q

theorem node16_injective : Function.Injective node16 := by
  intro p q h
  have hp := p.isLt
  have hq := q.isLt
  exact Fin.ext (KeccakVmProofs.UniStatement.phi_injOn (by omega) (by omega) h)

/-- The code's weights over the sixteen nodes are their Lagrange basis. -/
theorem lagrangeWeights16 (z : E) (i : Fin (2 ^ 4)) :
    (KeccakVmProofs.UniStatement.Flock.lagrangeWeights (2 ^ 4) z).getD i 0 = (Lagrange.basis univ node16 i).eval z := by
  have h := Pi1.Flock.Uni.tx_lag_eval_code (Equiv.refl (Fin (2 ^ 4))) i z
  simp only [Equiv.refl_apply] at h
  exact h.symm

/-- **Lagrange interpolation over the sixteen nodes.** -/
theorem interp16 (P : E[X]) (hP : P.natDegree ≤ 15) (z : E) :
    P.eval z = ∑ i : Fin (2 ^ 4), (Lagrange.basis univ node16 i).eval z * P.eval (node16 i) := by
  have hv : Set.InjOn node16 ((univ : Finset (Fin (2 ^ 4))) : Set (Fin (2 ^ 4))) :=
    fun a _ b _ h ↦ node16_injective h
  have hdeg : P.degree < (univ : Finset (Fin (2 ^ 4))).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le hP)
  conv_lhs => rw [Lagrange.eq_interpolate hv hdeg]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

/-- **The code's interpolation** of a polynomial's values at the sixteen nodes, of degree below `16`, is the
polynomial at the point. -/
theorem dot_eq_eval (P : E[X]) (hP : P.natDegree ≤ 15) (vals : List E)
    (hvals : ∀ i < 16, vals.getD i 0 = P.eval (KeccakVmProofs.UniStatement.Flock.phi i)) (z : E) :
    KeccakVmProofs.UniStatement.dot (KeccakVmProofs.UniStatement.Flock.lagrangeWeights 16 z) vals = P.eval z := by
  rw [KeccakVmProofs.UniStatement.tx_dot_eq, KeccakVmProofs.UniStatement.lagrangeWeights_length, interp16 P hP z,
    ← Fin.sum_univ_eq_sum_range
      (fun i ↦ (KeccakVmProofs.UniStatement.Flock.lagrangeWeights 16 z).getD i 0 * vals.getD i 0) 16]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hvals i i.isLt]
  exact congrArg (· * _) (lagrangeWeights16 z i)

end Pi1.Complete.Core.Flock.Skip

end
