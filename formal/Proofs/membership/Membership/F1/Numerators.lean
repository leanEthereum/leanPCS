-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F1.Cleared

@[expose] public section

/-!
# The copy part `A`, the errors' part `B`, and the merge by `Y³`

* `copySum a σ v α = Σ_c v c (1/(α + a c) + 1/(α + a (σ c)))` (the linear copy argument, `docs/membership.md` §5) and
  `errSum a σ own e α = Σ_t e t / Π_{c ∈ own t} (α + a c)(α + a (σ c))` (`docs/membership.md` §5: a row owns the edges of
  its `X` and `Y` cells, a pin the edge of its cell).
* Their **cleared numerators** over `denom a k` (`numA`, `numB`), polynomials with coefficients where `v`, `e` and
  the labels are: `eval_numA`, `eval_numB`.
* **`linearCopy_residues`**: `numA = 0` (at `k = 2`) iff `v` is constant on `σ`'s cycles.
* **`merge_Y3`**: for `p q : K[X]` and `Y³ ∈ E ∖ K`, `p + Y³ q = 0` over `E` iff `p = q = 0`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.F1

section Sums

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {τ : Type*} [Fintype τ]

/-- **The copy part** `Σ_c v c (1/(α + a c) + 1/(α + a (σ c)))`. -/
noncomputable def copySum (a : ι → F) (σ : Equiv.Perm ι) (v : ι → F) (α : F) : F :=
  ∑ c, v c * ((α + a c)⁻¹ + (α + a (σ c))⁻¹)

/-- **The errors' part** `Σ_t e t / Π_{c ∈ own t} (α + a c)(α + a (σ c))`. -/
noncomputable def errSum (a : ι → F) (σ : Equiv.Perm ι) (own : τ → Finset ι) (e : τ → F) (α : F) : F :=
  ∑ t, e t * (∏ c ∈ own t, ((α + a c) * (α + a (σ c))))⁻¹

/-- The copy part's cleared numerator over `denom a k`: residue `v x + v (σ⁻¹ x)` at each label. -/
noncomputable def numA (a : ι → F) (k : ι → ℕ) (σ : Equiv.Perm ι) (v : ι → F) : F[X] :=
  ∑ x, C (v x + v (σ.symm x)) * cof a k (single x)

/-- The errors' part's cleared numerator over `denom a k`. -/
noncomputable def numB (a : ι → F) (k : ι → ℕ) (σ : Equiv.Perm ι) (own : τ → Finset ι) (e : τ → F) : F[X] :=
  ∑ t, C (e t) * cof a k (mu σ own t)

/-- `numA` at `α` off the labels is the denominator times `copySum`. -/
theorem eval_numA (a : ι → F) {k : ι → ℕ} (hk : ∀ x, 1 ≤ k x) (σ : Equiv.Perm ι) (v : ι → F) {α : F}
    (hα : ∀ x, α + a x ≠ 0) :
    (numA a k σ v).eval α = (denom a k).eval α * copySum a σ v α := by
  have hs : ∀ x, ∀ y, single x y ≤ k y := fun x y => by
    unfold single; split_ifs
    · exact hk y
    · exact Nat.zero_le _
  unfold numA copySum
  rw [eval_finsetSum, mul_sum]
  simp only [mul_add, sum_add_distrib]
  have h2 : ∑ c, v c * (α + a (σ c))⁻¹ = ∑ x, v (σ.symm x) * (α + a x)⁻¹ := by
    rw [← Equiv.sum_comp σ (fun x => v (σ.symm x) * (α + a x)⁻¹)]
    simp only [Equiv.symm_apply_apply]
  have h2' : ∑ c, (denom a k).eval α * (v c * (α + a (σ c))⁻¹) =
      ∑ x, (denom a k).eval α * (v (σ.symm x) * (α + a x)⁻¹) := by
    rw [← mul_sum, ← mul_sum, h2]
  rw [h2', ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [eval_mul, eval_C, eval_cof a (hs x) hα, denom_single]
  simp only [eval_add, eval_X, eval_C]
  ring

/-- `numB` at `α` off the labels is the denominator times `errSum`. -/
theorem eval_numB (a : ι → F) {k : ι → ℕ} (σ : Equiv.Perm ι) (own : τ → Finset ι)
    (hk : ∀ t x, mu σ own t x ≤ k x) (e : τ → F) {α : F} (hα : ∀ x, α + a x ≠ 0) :
    (numB a k σ own e).eval α = (denom a k).eval α * errSum a σ own e α := by
  unfold numB errSum
  rw [eval_finsetSum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [eval_mul, eval_C, eval_cof a (hk t) hα, denom_mu]
  simp only [eval_prod, eval_mul, eval_add, eval_X, eval_C]
  ring

/-- Raising the common denominator multiplies the copy numerator by one polynomial. -/
theorem numA_mono (a : ι → F) {k k' : ι → ℕ} (hk : ∀ x, 1 ≤ k x) (hkk : ∀ x, k x ≤ k' x)
    (σ : Equiv.Perm ι) (v : ι → F) : numA a k' σ v = numA a k σ v * cof a k' k := by
  unfold numA
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have hs : ∀ y, single x y ≤ k y := fun y => by
    unfold single; split_ifs
    · exact hk y
    · exact Nat.zero_le _
  rw [cof_mono a hs hkk, mul_assoc]

/-- Raising the multiplicities `k` to `k'` multiplies `numB` by the cofactor. -/
theorem numB_mono (a : ι → F) {k k' : ι → ℕ} (σ : Equiv.Perm ι) (own : τ → Finset ι)
    (hk : ∀ t x, mu σ own t x ≤ k x) (hkk : ∀ x, k x ≤ k' x) (e : τ → F) :
    numB a k' σ own e = numB a k σ own e * cof a k' k := by
  unfold numB
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [cof_mono a (hk t) hkk, mul_assoc]

/-- `numA` has degree at most `∑ x, k x`. -/
theorem natDegree_numA_le (a : ι → F) (k : ι → ℕ) (σ : Equiv.Perm ι) (v : ι → F) :
    (numA a k σ v).natDegree ≤ ∑ x, k x := by
  unfold numA
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_C_mul_le _ _ |>.trans ?_
  exact natDegree_cof_le a k _

/-- `numB` has degree at most `∑ x, k x`. -/
theorem natDegree_numB_le (a : ι → F) (k : ι → ℕ) (σ : Equiv.Perm ι) (own : τ → Finset ι) (e : τ → F) :
    (numB a k σ own e).natDegree ≤ ∑ x, k x := by
  unfold numB
  refine natDegree_sum_le_of_forall_le _ _ fun t _ => natDegree_C_mul_le _ _ |>.trans ?_
  exact natDegree_cof_le a k _

end Sums

section Map

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {τ : Type*} [Fintype τ]

theorem map_cof (a : ι → K) (k m : ι → ℕ) :
    (cof a k m).map (algebraMap K E) = cof (fun x => algebraMap K E (a x)) k m := by
  simp [cof, Polynomial.map_prod]

/-- `numA` commutes with mapping from `K` to `E`. -/
theorem map_numA (a : ι → K) (k : ι → ℕ) (σ : Equiv.Perm ι) (v : ι → K) :
    (numA a k σ v).map (algebraMap K E) =
      numA (fun x => algebraMap K E (a x)) k σ (fun x => algebraMap K E (v x)) := by
  simp [numA, Polynomial.map_sum, map_cof]

/-- `numB` commutes with mapping from `K` to `E`. -/
theorem map_numB (a : ι → K) (k : ι → ℕ) (σ : Equiv.Perm ι) (own : τ → Finset ι) (e : τ → K) :
    (numB a k σ own e).map (algebraMap K E) =
      numB (fun x => algebraMap K E (a x)) k σ own (fun t => algebraMap K E (e t)) := by
  simp [numB, Polynomial.map_sum, map_cof]

/-- **The merge by `Y³`** (`docs/membership.md` §5): `1` and `Y³ ∉ K` are independent over `K`, so
`p + Y³ q = 0` over `E`, with `p q : K[X]`, forces `p = q = 0`. -/
theorem merge_Y3 {Y3 : E} (hY : Y3 ∉ Set.range (algebraMap K E)) {p q : K[X]}
    (h : p.map (algebraMap K E) + C Y3 * q.map (algebraMap K E) = 0) : p = 0 ∧ q = 0 := by
  have hc : ∀ n, algebraMap K E (p.coeff n) + Y3 * algebraMap K E (q.coeff n) = 0 := fun n => by
    have := congrArg (fun r => r.coeff n) h
    simpa [coeff_map, coeff_C_mul] using this
  have hq : ∀ n, q.coeff n = 0 := fun n => by
    by_contra hn
    apply hY
    refine ⟨-p.coeff n / q.coeff n, ?_⟩
    have hq' : algebraMap K E (q.coeff n) ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap K E).injective]
    rw [map_div₀, map_neg, div_eq_iff hq', neg_eq_iff_add_eq_zero]
    exact hc n
  have hp : ∀ n, p.coeff n = 0 := fun n => by
    have := hc n
    rw [hq n, map_zero, mul_zero, add_zero, map_eq_zero_iff _ (algebraMap K E).injective] at this
    exact this
  refine ⟨?_, ?_⟩ <;> ext n <;> simp [hp n, hq n]

/-- **The count after the merge**: unless `p = q = 0`, `p + Y³ q` has at most `max deg` roots in `E`. -/
theorem card_merge_le [Fintype E] [DecidableEq E] {Y3 : E} (hY : Y3 ∉ Set.range (algebraMap K E))
    {p q : K[X]} (hpq : ¬ (p = 0 ∧ q = 0)) {D : ℕ} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (S : Finset E) (hS : ∀ α ∈ S, (p.map (algebraMap K E) + C Y3 * q.map (algebraMap K E)).eval α = 0) :
    S.card ≤ D := by
  set N := p.map (algebraMap K E) + C Y3 * q.map (algebraMap K E)
  have hN : N ≠ 0 := fun h => hpq (merge_Y3 hY h)
  have hdeg : N.natDegree ≤ D := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_map_le).trans hp
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_map_le).trans hq)
  have hsub : S ⊆ N.roots.toFinset := fun α hα => by
    rw [Multiset.mem_toFinset, mem_roots hN, IsRoot.def]
    exact hS α hα
  calc S.card ≤ N.roots.toFinset.card := card_le_card hsub
    _ ≤ Multiset.card N.roots := Multiset.toFinset_card_le _
    _ ≤ N.natDegree := card_roots' _
    _ ≤ D := hdeg

end Map

section Copy

variable {F : Type*} [Field F] [CharP F 2]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The linear copy argument's residues** (`docs/membership.md` §5): over the denominator `Π (X + a)²`, the copy part's
numerator is zero iff `v` is constant on `σ`'s cycles. The derivative at `−a x₀` reads the residue
`v x₀ + v (σ⁻¹ x₀)`. -/
theorem linearCopy_residues {a : ι → F} (ha : Function.Injective a) (σ : Equiv.Perm ι) (v : ι → F) :
    numA a (fun _ => 2) σ v = 0 ↔ ∀ c, v (σ c) = v c := by
  constructor
  · intro h
    have hres : ∀ x₀, v x₀ = v (σ.symm x₀) := fun x₀ => by
      have h0 := congrArg (fun p => (derivative p).eval (-a x₀)) h
      simp only [derivative_zero, eval_zero] at h0
      unfold numA at h0
      rw [derivative_sum, eval_finsetSum, sum_eq_single x₀] at h0
      · rw [derivative_C_mul, eval_mul, eval_C,
          eval_derivative_cof_of_succ a (by simp [single])] at h0
        exact CharTwo.add_eq_zero.mp
          ((mul_eq_zero.mp h0).resolve_right (eval_rest_ne_zero ha _ _ x₀))
      · intro x _ hx
        rw [derivative_C_mul, eval_mul, eval_derivative_cof_of_add_two_le a (by simp [single, Ne.symm hx]),
          mul_zero]
      · exact fun h' => absurd (mem_univ x₀) h'
    intro c
    have := hres (σ c)
    rwa [Equiv.symm_apply_apply] at this
  · intro h
    unfold numA
    refine sum_eq_zero fun x _ => ?_
    have := h (σ.symm x)
    rw [Equiv.apply_symm_apply] at this
    rw [← this, CharTwo.add_self_eq_zero, C_0, zero_mul]

end Copy

end Membership.F1

end
