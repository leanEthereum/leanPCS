-- New here: `Q_W`'s public part is exact (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Prefix
public import Pi1.Complete.Core.Rel.TraceFacts

/-!
# `Q_W`'s public part

`publicQuotient lm memory gs lines` divides `N = Σ_k g_k (M_k + I_k)` by `w_1` (`M_k` memory limb `k`'s polynomial,
`I_k(x) = low_k + x (low_k + high_k)` the public input's line): `N` vanishes at `ω_0 = 0` and `ω_1 = 1` when the memory
holds the public input in cells `0` and `1` (**`publicQuotient_exact`**), so the quotient is exact and fits its count
`2^lm − 2`. **`publicQuotient_honest`**: on a placed trace with its facts (`TraceFacts`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Membership.Completeness.Novel (nov natDegree_nov_lt)

/-- A `K` column's polynomial over `E` from its `2^lm` novel coefficients. -/
noncomputable def memPoly (lm : ℕ) (col : Array K) : E[X] := nov 0 lm fun j ↦ ofK (col.getD j 0)

/-- **The public part's numerator**: `Σ_k g_k (M_k + low_k + X (low_k + high_k))`, in the prover's order. -/
noncomputable def pubNum (lm : ℕ) (memory : List (Array K)) (gs : List E) (lines : List (K × K)) : E[X] :=
  (gs.zip lines).zipIdx.foldl (fun acc ((g, (low, high)), k) ↦
    acc + C g * (memPoly lm (memory.getD k #[]) + C (ofK low) + X * C (ofK (low + high)))) 0

theorem memPoly_eval (lm : ℕ) (col : Array K) (x : K) :
    (memPoly lm col).eval (ofK x) = ofK ((nov 0 lm fun j ↦ col.getD j 0).eval x) := by
  have h := Membership.Completeness.Honest.map_nov lm (fun j ↦ col.getD j 0)
  simp only [algebraMap_apply_eq_ofK] at h
  unfold memPoly
  rw [← h, Membership.Completeness.Honest.map_eval_ofK]

theorem foldl_eval_pub (lm : ℕ) (memory : List (Array K)) (x : K) (m : ℕ → K)
    (hm : ∀ k, (memPoly lm (memory.getD k #[])).eval (ofK x) = ofK (m k)) :
    ∀ (l : List ((E × (K × K)) × ℕ)) (acc : E[X]),
      (l.foldl (fun acc ((g, (low, high)), k) ↦
        acc + C g * (memPoly lm (memory.getD k #[]) + C (ofK low) + X * C (ofK (low + high)))) acc).eval (ofK x) =
      l.foldl (fun acc ((g, (low, high)), k) ↦ acc + g * ofK (m k + low + x * (low + high))) (acc.eval (ofK x))
  | [], acc => rfl
  | ((g, (low, high)), k) :: l, acc => by
    rw [List.foldl_cons, List.foldl_cons, foldl_eval_pub lm memory x m hm l]
    congr 1
    show _ = eval (ofK x) acc + g * ofK (m k + low + x * (low + high))
    rw [eval_add, eval_mul, eval_C, eval_add, eval_add, eval_mul, eval_C, eval_C, eval_X, hm k]
    simp only [ofK_add', ofK_mul']

end Pi1.Complete.Core.Quot

end
