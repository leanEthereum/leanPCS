-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-N; `docs/membership/V5Z_HIDING.md` §4, "The `c`-words").
import Zk5Reveal.Recip

/-!
# The bad set of `x`-words and its size

Padding row `i` has its point `t_i ∈ K` and `τ_i = S(t_i) = t_i² + t_i`, the `τ_i` distinct. The `c`-words' map is
onto (`Reveal.lean`) when `NoRel τ (1, t, x)` holds: no quadratics `(ℓ₀, ℓ₁, ℓ₂) ≠ 0` with
`ℓ₀(τ_i) + t_i ℓ₁(τ_i) + x_i ℓ₂(τ_i) = 0` at every row. **`Bad t`** is the set of `x`-words where it fails; it
depends on the points `t` alone (not on `s`, `α` or the witness). With `N ≥ 6` rows (`V5Z_HIDING.md` §4):

* `ℓ₂ = 0` is impossible (`l2_ne_zero`): `ℓ₀(t² + t) + t ℓ₁(t² + t)` is a polynomial of degree `≤ 5` in `t`, zero at
  `N ≥ 6` distinct points, and its six coefficients determine `ℓ₀, ℓ₁` (characteristic 2);
* for `ℓ₂ ≠ 0`, `ℓ₂` vanishes at two `τ_i` at most, and at the other rows the relation fixes `x_i`: at most `|K|²`
  words `x` (`card_relSet_le`);
* so `|Bad t| ≤ |K|^9 · |K|^2 = |K|^11` (`card_bad_le`), and over a uniform `x`, `Pr[x ∈ Bad t] ≤ |K|^11 / |K|^N`
  (`prob_bad_le`).
-/

set_option linter.unusedSectionVars false

namespace Zk5Reveal

open Polynomial

section Vanish

variable {K : Type*} [Field K] [Fintype K]

/-- **A polynomial of degree `< n` zero at `n` distinct points is zero**, by its coefficients. -/
theorem coeffs_eq_zero {n : ℕ} (cf : Fin n → K) {ι : Type*} [Fintype ι] (f : ι → K)
    (hf : Function.Injective f) (hn : n ≤ Fintype.card ι)
    (h : ∀ i, ∑ j : Fin n, cf j * f i ^ (j : ℕ) = 0) : cf = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · funext j; exact j.elim0
  let P : K[X] := ∑ j : Fin n, C (cf j) * X ^ (j : ℕ)
  have hcoeff : ∀ j : Fin n, P.coeff j = cf j := by
    intro j
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      exact fun h ↦ absurd (Fin.ext h.symm) hb
    · simp
  have hdeg : P.natDegree < Fintype.card ι := by
    have : P.natDegree ≤ n - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    omega
  have hP : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf (fun i ↦ by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact h i) hdeg
  funext j
  rw [← hcoeff j, hP, coeff_zero, Pi.zero_apply]

theorem q3_eq_sum (ℓ : Fin 3 → K) (τ : K) : q3 ℓ τ = ∑ j : Fin 3, ℓ j * τ ^ (j : ℕ) := by
  simp [q3, Fin.sum_univ_three]

/-- **A nonzero quadratic has at most two roots among distinct points.** -/
theorem card_roots_le {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι → K) (hτ : Function.Injective τ)
    (ℓ : Fin 3 → K) (hℓ : ℓ ≠ 0) [DecidablePred fun i ↦ q3 ℓ (τ i) = 0] :
    (Finset.univ.filter fun i ↦ q3 ℓ (τ i) = 0).card ≤ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  set Z := Finset.univ.filter fun i ↦ q3 ℓ (τ i) = 0
  apply hℓ
  refine coeffs_eq_zero ℓ (fun i : Z ↦ τ i.1) (hτ.comp Subtype.val_injective) ?_ fun i ↦ ?_
  · rw [Fintype.card_coe]; omega
  · rw [← q3_eq_sum]
    exact (Finset.mem_filter.1 i.2).2

end Vanish

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `S(t) = t² + t`, the padding point's image (`(s + t)(s + t + 1) = S(s) + S(t)` in characteristic 2). -/
def S (t : K) : K := t ^ 2 + t

/-- The `c`-words' functions `g = (1, t, x)` (`V5Z_HIDING.md`'s normal form `(1, t, x_t)/(σ + τ_t)`). -/
def gC (t x : ι → K) : Fin 3 → ι → K := ![fun _ ↦ 1, t, x]

/-- **The bad set of `x`-words**: a quadratic relation `ℓ₀(τ_i) + t_i ℓ₁(τ_i) + x_i ℓ₂(τ_i) = 0` with `ℓ ≠ 0`.
It depends on the padding points `t` alone. -/
def Bad (t : ι → K) : Set (ι → K) := {x | ¬ NoRel (fun i ↦ S (t i)) (gC t x)}

/-- The relation, unfolded. -/
def Rel3 (t x : ι → K) (ℓ : Fin 3 → Fin 3 → K) : Prop :=
  ∀ i, q3 (ℓ 0) (S (t i)) + t i * q3 (ℓ 1) (S (t i)) + x i * q3 (ℓ 2) (S (t i)) = 0

theorem rel_iff (t x : ι → K) (ℓ : Fin 3 → Fin 3 → K) :
    (∀ i, ∑ k, gC t x k i * q3 (ℓ k) (S (t i)) = 0) ↔ Rel3 t x ℓ := by
  simp [Rel3, gC, Fin.sum_univ_three]

theorem mem_bad_iff (t x : ι → K) : x ∈ Bad t ↔ ∃ ℓ, ℓ ≠ 0 ∧ Rel3 t x ℓ := by
  simp only [Bad, NoRel, Set.mem_ofPred_eq, rel_iff, not_forall, exists_prop]
  exact exists_congr fun ℓ ↦ and_comm

/-- **`ℓ₂ = 0` is impossible**: with `N ≥ 6` rows, a relation with `ℓ₂ = 0` is `ℓ = 0`. -/
theorem l2_ne_zero [CharP K 2] {t x : ι → K} (ht : Function.Injective fun i ↦ S (t i))
    (hN : 6 ≤ Fintype.card ι) {ℓ : Fin 3 → Fin 3 → K} (hrel : Rel3 t x ℓ) (h2 : ℓ 2 = 0) : ℓ = 0 := by
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  have ht' : Function.Injective t := fun i j h ↦ ht (by simp only [S, h])
  let cf : Fin 6 → K := ![ℓ 0 0, ℓ 0 1 + ℓ 1 0, ℓ 0 1 + ℓ 0 2 + ℓ 1 1, ℓ 1 1 + ℓ 1 2, ℓ 0 2, ℓ 1 2]
  have hcf := coeffs_eq_zero cf t ht' hN fun i ↦ by
    have hi := hrel i
    rw [h2] at hi
    simp only [q3, Pi.zero_apply, zero_mul, add_zero, mul_zero, S] at hi
    simp [Fin.sum_univ_succ, cf]
    linear_combination hi - (ℓ 0 2 * t i ^ 3 + ℓ 1 2 * t i ^ 4) * h2K
  have c0 : ℓ 0 0 = 0 := congrFun hcf 0
  have c1 : ℓ 0 1 + ℓ 1 0 = 0 := congrFun hcf 1
  have c2 : ℓ 0 1 + ℓ 0 2 + ℓ 1 1 = 0 := congrFun hcf 2
  have c3 : ℓ 1 1 + ℓ 1 2 = 0 := congrFun hcf 3
  have c4 : ℓ 0 2 = 0 := congrFun hcf 4
  have c5 : ℓ 1 2 = 0 := congrFun hcf 5
  have hb1 : ℓ 1 1 = 0 := by rw [c5, add_zero] at c3; exact c3
  have ha1 : ℓ 0 1 = 0 := by rw [c4, hb1, add_zero, add_zero] at c2; exact c2
  have hb0 : ℓ 1 0 = 0 := by rw [ha1, zero_add] at c1; exact c1
  funext k j
  fin_cases k
  · fin_cases j <;> simp [c0, ha1, c4]
  · fin_cases j <;> simp [hb0, hb1, c5]
  · simp [h2]

/-- The `x`-words meeting one relation `ℓ`. -/
noncomputable def relSet (t : ι → K) (ℓ : Fin 3 → Fin 3 → K) : Finset (ι → K) := by
  classical exact Finset.univ.filter fun x ↦ Rel3 t x ℓ

/-- **One relation with `ℓ₂ ≠ 0` fixes `x` but at two rows at most**: at most `|K|²` words. -/
theorem card_relSet_le (t : ι → K) (ht : Function.Injective fun i ↦ S (t i)) (ℓ : Fin 3 → Fin 3 → K)
    (h2 : ℓ 2 ≠ 0) : (relSet t ℓ).card ≤ Fintype.card K ^ 2 := by
  classical
  set Z := Finset.univ.filter fun i ↦ q3 (ℓ 2) (S (t i)) = 0
  have hZ : Z.card ≤ 2 := card_roots_le _ ht (ℓ 2) h2
  have hinj : Set.InjOn (fun x : ι → K ↦ fun i : Z ↦ x i) (relSet t ℓ : Set (ι → K)) := by
    intro x hx y hy hxy
    simp only [relSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    funext i
    by_cases hi : i ∈ Z
    · exact congrFun hxy ⟨i, hi⟩
    · have hq : q3 (ℓ 2) (S (t i)) ≠ 0 := fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have := hx i
      have := hy i
      apply mul_right_cancel₀ hq
      linear_combination hx i - hy i
  calc (relSet t ℓ).card ≤ (Finset.univ : Finset (Z → K)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    _ = Fintype.card K ^ Z.card := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    _ ≤ Fintype.card K ^ 2 := Nat.pow_le_pow_right Fintype.card_pos hZ

/-- **`|Bad t| ≤ |K|^11`** (`V5Z_HIDING.md` §4: `|K|^9` relations, `|K|^2` words each). -/
theorem card_bad_le [CharP K 2] (t : ι → K) (ht : Function.Injective fun i ↦ S (t i))
    (hN : 6 ≤ Fintype.card ι) [Fintype (Bad t)] : Fintype.card (Bad t) ≤ Fintype.card K ^ 11 := by
  classical
  let L : Finset (Fin 3 → Fin 3 → K) := Finset.univ.filter fun ℓ ↦ ℓ 2 ≠ 0
  have hsub : (Bad t).toFinset ⊆ L.biUnion (relSet t) := by
    intro x hx
    rw [Set.mem_toFinset, mem_bad_iff] at hx
    obtain ⟨ℓ, hℓ, hrel⟩ := hx
    refine Finset.mem_biUnion.2 ⟨ℓ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact fun h2 ↦ hℓ (l2_ne_zero ht hN hrel h2)
    · simp only [relSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hrel
  calc Fintype.card (Bad t) = (Bad t).toFinset.card := (Set.toFinset_card _).symm
    _ ≤ (L.biUnion (relSet t)).card := Finset.card_le_card hsub
    _ ≤ ∑ ℓ ∈ L, (relSet t ℓ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ℓ ∈ L, Fintype.card K ^ 2 :=
        Finset.sum_le_sum fun ℓ hℓ ↦ card_relSet_le t ht ℓ (Finset.mem_filter.1 hℓ).2
    _ ≤ Fintype.card (Fin 3 → Fin 3 → K) * Fintype.card K ^ 2 := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    _ = Fintype.card K ^ 11 := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]

open scoped ENNReal in
/-- **`Pr[x ∈ Bad t] ≤ |K|^11 / |K|^N`** over a uniform `x`. -/
theorem prob_bad_le [CharP K 2] (t : ι → K) (ht : Function.Injective fun i ↦ S (t i))
    (hN : 6 ≤ Fintype.card ι) :
    (PMF.uniformOfFintype (ι → K)).toOuterMeasure (Bad t) ≤
      (Fintype.card K : ℝ≥0∞) ^ 11 / (Fintype.card K : ℝ≥0∞) ^ Fintype.card ι := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_fun]
  push_cast
  gcongr
  exact_mod_cast card_bad_le t ht hN

end Zk5Reveal
