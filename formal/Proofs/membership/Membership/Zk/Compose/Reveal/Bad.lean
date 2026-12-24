-- Ported from b928045d:formal/legacy/Zk5Reveal/Zk5Reveal/Bad.lean: leanVM module style; at `Spec.Field`'s `K` (`S` renamed
-- `padS`).
module

public import Membership.Zk.Compose.Reveal.Recip
public import Membership.Zk.Compose.Reveal.Uniform
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# The bad set of `x`-words and its size

Padding row `i` has its point `t_i ∈ K` and `τ_i = padS(t_i) = t_i² + t_i`, the `τ_i` distinct. The `c`-word of row
`i` moves `(X, C, S)` by `κ/D_i · ((1 + x_i)(s + t_i), s + t_i + 1, 1 + x_i (s + t_i + 1))`, `D_i = σ + τ_i`, an
`E`-linear image of the four sums `Σ c_i g_k(i)/D_i`, `g = (1, t, x, t x)` (`gC`). The four-fold map is onto
(`Reveal.lean`) when `NoRel τ (gC t x)` holds: no quadratics `(ℓ₀, ℓ₁, ℓ₂, ℓ₃) ≠ 0` with
`ℓ₀(τ_i) + t_i ℓ₁(τ_i) + x_i (ℓ₂(τ_i) + t_i ℓ₃(τ_i)) = 0` at every row. **`Bad t`** is the set of `x`-words where it
fails; it depends on the points `t` alone (not on `s`, `α` or the witness). With `N ≥ 6` rows:

* a pair of quadratics `(m₀, m₁)` with `m₀(τ_i) + t_i m₁(τ_i) = 0` at six distinct points is zero (`pair_eq_zero`: the
  left side is a polynomial of degree `≤ 5` in `t`, whose six coefficients determine `m₀, m₁`), so a nonzero pair
  vanishes at five rows at most (`card_pairRoots_le`);
* so a relation with `(ℓ₂, ℓ₃) = 0` is zero (`pair_zero`), and one with `(ℓ₂, ℓ₃) ≠ 0` fixes `x_i` at every other
  row: at most `|K|^5` words `x` (`card_relSet_le`);
* so `|Bad t| ≤ |K|^12 · |K|^5 = |K|^17` (`card_bad_le`), and over a uniform `x`, `Pr[x ∈ Bad t] ≤ |K|^17 / |K|^N`
  (`prob_bad_le`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Zk.Compose

open Polynomial LeanVM.Parameters

section Vanish

variable {F : Type*} [Field F] [Fintype F]

/-- **A polynomial of degree `< n` zero at `n` distinct points is zero**, by its coefficients. -/
theorem coeffs_eq_zero {n : ℕ} (cf : Fin n → F) {ι : Type*} [Fintype ι] (f : ι → F)
    (hf : Function.Injective f) (hn : n ≤ Fintype.card ι)
    (h : ∀ i, ∑ j : Fin n, cf j * f i ^ (j : ℕ) = 0) : cf = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · funext j; exact j.elim0
  let P : F[X] := ∑ j : Fin n, C (cf j) * X ^ (j : ℕ)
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

end Vanish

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


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `padS(t) = t² + t`, the padding point's image (`(s + t)(s + t + 1) = padS(s) + padS(t)` in characteristic 2). -/
def padS (t : K) : K := t ^ 2 + t

/-- The `c`-words' four functions `g = (1, t, x, t x)` (the weights of v5c's `c`-words are `E`-combinations of
`g_k(i)/(σ + τ_i)`). -/
def gC (t x : ι → K) : Fin 4 → ι → K := ![fun _ ↦ 1, t, x, fun i ↦ t i * x i]

/-- **The bad set of `x`-words**: a quadratic relation `ℓ₀(τ_i) + t_i ℓ₁(τ_i) + x_i (ℓ₂(τ_i) + t_i ℓ₃(τ_i)) = 0`
with `ℓ ≠ 0`. It depends on the padding points `t` alone. -/
def Bad (t : ι → K) : Set (ι → K) := {x | ¬ NoRel (fun i ↦ padS (t i)) (gC t x)}

/-- The relation, unfolded. -/
def Rel4 (t x : ι → K) (ℓ : Fin 4 → Fin 3 → K) : Prop :=
  ∀ i, q3 (ℓ 0) (padS (t i)) + t i * q3 (ℓ 1) (padS (t i)) +
    x i * (q3 (ℓ 2) (padS (t i)) + t i * q3 (ℓ 3) (padS (t i))) = 0

theorem rel_iff (t x : ι → K) (ℓ : Fin 4 → Fin 3 → K) :
    (∀ i, ∑ k, gC t x k i * q3 (ℓ k) (padS (t i)) = 0) ↔ Rel4 t x ℓ := by
  refine forall_congr' fun i ↦ ?_
  have : ∑ k, gC t x k i * q3 (ℓ k) (padS (t i)) = q3 (ℓ 0) (padS (t i)) + t i * q3 (ℓ 1) (padS (t i)) +
      x i * (q3 (ℓ 2) (padS (t i)) + t i * q3 (ℓ 3) (padS (t i))) := by
    simp [gC, Fin.sum_univ_succ]
    ring
  rw [this]

theorem mem_bad_iff (t x : ι → K) : x ∈ Bad t ↔ ∃ ℓ, ℓ ≠ 0 ∧ Rel4 t x ℓ := by
  simp only [Bad, NoRel, Set.mem_ofPred_eq, rel_iff, not_forall, exists_prop]
  exact exists_congr fun ℓ ↦ and_comm

/-- The pair polynomial `m₀(τ_i) + t_i m₁(τ_i)`. -/
def pairP (t : ι → K) (m : Fin 2 → Fin 3 → K) (i : ι) : K :=
  q3 (m 0) (padS (t i)) + t i * q3 (m 1) (padS (t i))

/-- **A pair of quadratics vanishing at six rows is zero** (characteristic 2). -/
theorem pair_eq_zero {t : ι → K} (ht : Function.Injective fun i ↦ padS (t i)) (Z : Finset ι)
    (hZ : 6 ≤ Z.card) {m : Fin 2 → Fin 3 → K} (h : ∀ i ∈ Z, pairP t m i = 0) : m = 0 := by
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  have ht' : Function.Injective t := fun i j h ↦ ht (by simp only [padS, h])
  let cf : Fin 6 → K := ![m 0 0, m 0 1 + m 1 0, m 0 1 + m 0 2 + m 1 1, m 1 1 + m 1 2, m 0 2, m 1 2]
  have hcf := coeffs_eq_zero cf (fun i : Z ↦ t i.1) (ht'.comp Subtype.val_injective)
    (by rw [Fintype.card_coe]; exact hZ) fun i ↦ by
    have hi := h i.1 i.2
    simp only [pairP, q3, padS] at hi
    simp [Fin.sum_univ_succ, cf]
    linear_combination hi - (m 0 2 * t i ^ 3 + m 1 2 * t i ^ 4) * h2K
  have c0 : m 0 0 = 0 := congrFun hcf 0
  have c1 : m 0 1 + m 1 0 = 0 := congrFun hcf 1
  have c2 : m 0 1 + m 0 2 + m 1 1 = 0 := congrFun hcf 2
  have c3 : m 1 1 + m 1 2 = 0 := congrFun hcf 3
  have c4 : m 0 2 = 0 := congrFun hcf 4
  have c5 : m 1 2 = 0 := congrFun hcf 5
  have hb1 : m 1 1 = 0 := by rw [c5, add_zero] at c3; exact c3
  have ha1 : m 0 1 = 0 := by rw [c4, hb1, add_zero, add_zero] at c2; exact c2
  have hb0 : m 1 0 = 0 := by rw [ha1, zero_add] at c1; exact c1
  funext k j
  fin_cases k <;> fin_cases j <;> simp [c0, ha1, c4, hb0, hb1, c5]

/-- **A nonzero pair vanishes at five rows at most.** -/
theorem card_pairRoots_le {t : ι → K} (ht : Function.Injective fun i ↦ padS (t i))
    {m : Fin 2 → Fin 3 → K} (hm : m ≠ 0) [DecidablePred fun i ↦ pairP t m i = 0] :
    (Finset.univ.filter fun i ↦ pairP t m i = 0).card ≤ 5 := by
  by_contra hlt
  rw [not_le] at hlt
  exact hm (pair_eq_zero ht _ hlt fun i hi ↦ (Finset.mem_filter.1 hi).2)

/-- The `(ℓ₂, ℓ₃)` pair of a relation. -/
def hiPair (ℓ : Fin 4 → Fin 3 → K) : Fin 2 → Fin 3 → K := ![ℓ 2, ℓ 3]
/-- The `(ℓ₀, ℓ₁)` pair of a relation. -/
def loPair (ℓ : Fin 4 → Fin 3 → K) : Fin 2 → Fin 3 → K := ![ℓ 0, ℓ 1]

theorem rel_pairs {t x : ι → K} {ℓ : Fin 4 → Fin 3 → K} (h : Rel4 t x ℓ) (i : ι) :
    pairP t (loPair ℓ) i + x i * pairP t (hiPair ℓ) i = 0 := by
  simpa [pairP, loPair, hiPair] using h i

/-- **A relation with `(ℓ₂, ℓ₃) = 0` is zero**: with `N ≥ 6` rows. -/
theorem pair_zero {t x : ι → K} (ht : Function.Injective fun i ↦ padS (t i))
    (hN : 6 ≤ Fintype.card ι) {ℓ : Fin 4 → Fin 3 → K} (hrel : Rel4 t x ℓ) (h2 : hiPair ℓ = 0) : ℓ = 0 := by
  have hlo : loPair ℓ = 0 := by
    refine pair_eq_zero ht Finset.univ (by simpa using hN) fun i _ ↦ ?_
    have := rel_pairs hrel i
    rw [h2] at this
    simpa [pairP, q3] using this
  have h20 : ℓ 2 = 0 := by simpa [hiPair] using congrFun h2 0
  have h30 : ℓ 3 = 0 := by simpa [hiPair] using congrFun h2 1
  have h00 : ℓ 0 = 0 := by simpa [loPair] using congrFun hlo 0
  have h10 : ℓ 1 = 0 := by simpa [loPair] using congrFun hlo 1
  funext k
  fin_cases k <;> simpa

/-- The `x`-words meeting one relation `ℓ`. -/
noncomputable def relSet (t : ι → K) (ℓ : Fin 4 → Fin 3 → K) : Finset (ι → K) := by
  classical exact Finset.univ.filter fun x ↦ Rel4 t x ℓ

/-- **One relation with `(ℓ₂, ℓ₃) ≠ 0` fixes `x` but at five rows at most**: at most `|K|^5` words. -/
theorem card_relSet_le (t : ι → K) (ht : Function.Injective fun i ↦ padS (t i))
    (ℓ : Fin 4 → Fin 3 → K) (h2 : hiPair ℓ ≠ 0) : (relSet t ℓ).card ≤ Fintype.card K ^ 5 := by
  classical
  set Z := Finset.univ.filter fun i ↦ pairP t (hiPair ℓ) i = 0
  have hZ : Z.card ≤ 5 := card_pairRoots_le ht h2
  have hinj : Set.InjOn (fun x : ι → K ↦ fun i : Z ↦ x i) (relSet t ℓ : Set (ι → K)) := by
    intro x hx y hy hxy
    simp only [relSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    funext i
    by_cases hi : i ∈ Z
    · exact congrFun hxy ⟨i, hi⟩
    · have hq : pairP t (hiPair ℓ) i ≠ 0 := fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      apply mul_right_cancel₀ hq
      linear_combination rel_pairs hx i - rel_pairs hy i
  calc (relSet t ℓ).card ≤ (Finset.univ : Finset (Z → K)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    _ = Fintype.card K ^ Z.card := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    _ ≤ Fintype.card K ^ 5 := Nat.pow_le_pow_right Fintype.card_pos hZ

/-- **`|Bad t| ≤ |K|^17`** (`|K|^12` relations, `|K|^5` words each). -/
theorem card_bad_le (t : ι → K) (ht : Function.Injective fun i ↦ padS (t i))
    (hN : 6 ≤ Fintype.card ι) [Fintype (Bad t)] : Fintype.card (Bad t) ≤ Fintype.card K ^ 17 := by
  classical
  let L : Finset (Fin 4 → Fin 3 → K) := Finset.univ.filter fun ℓ ↦ hiPair ℓ ≠ 0
  have hsub : (Bad t).toFinset ⊆ L.biUnion (relSet t) := by
    intro x hx
    rw [Set.mem_toFinset, mem_bad_iff] at hx
    obtain ⟨ℓ, hℓ, hrel⟩ := hx
    refine Finset.mem_biUnion.2 ⟨ℓ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact fun h2 ↦ hℓ (pair_zero ht hN hrel h2)
    · simp only [relSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hrel
  calc Fintype.card (Bad t) = (Bad t).toFinset.card := (Set.toFinset_card _).symm
    _ ≤ (L.biUnion (relSet t)).card := Finset.card_le_card hsub
    _ ≤ ∑ ℓ ∈ L, (relSet t ℓ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ℓ ∈ L, Fintype.card K ^ 5 :=
        Finset.sum_le_sum fun ℓ hℓ ↦ card_relSet_le t ht ℓ (Finset.mem_filter.1 hℓ).2
    _ ≤ Fintype.card (Fin 4 → Fin 3 → K) * Fintype.card K ^ 5 := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    _ = Fintype.card K ^ 17 := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_add]

open scoped ENNReal in
/-- **`Pr[x ∈ Bad t] ≤ |K|^17 / |K|^N`** over a uniform `x`. -/
theorem prob_bad_le (t : ι → K) (ht : Function.Injective fun i ↦ padS (t i))
    (hN : 6 ≤ Fintype.card ι) :
    (uniformPmf (ι → K)).toOuterMeasure (Bad t) ≤
      (Fintype.card K : ℝ≥0∞) ^ 17 / (Fintype.card K : ℝ≥0∞) ^ Fintype.card ι := by
  classical
  rw [toOuterMeasure_uniformPmf_apply, Fintype.card_fun]
  push_cast
  gcongr
  exact_mod_cast card_bad_le t ht hN

end Membership.Zk.Compose

end
