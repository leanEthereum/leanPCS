-- Ported from b928045d:formal/legacy/Zk5Reveal/Zk5Reveal/Quad.lean: leanVM module style; at `Spec.Field`'s `K ⊂ E`, with the
-- Frobenius and trace of the vendored `LeanPcs.ZkAlg` (`LeanVM/Pcs/Zk/Alg/Frobenius.lean`).
module

public import LeanVM.Pcs.Zk.Alg.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-!
# An element of `E` off `K` has degree 3

With the Frobenius `φ` of `E` over `K` (`LeanPcs.ZkAlg.frob`):

* `quad_rel_eq_zero`: for `s ∉ K`, `a + b s + c s² = 0` (`a, b, c ∈ K`) forces `a = b = c = 0` (a monic quadratic
  over `K` with root `s` has `φ s` as its other root, so `s + φ s ∈ K`, and then `φ² s = s`);
* `exists_coords`: `1, s, s²` is a `K`-basis of `E`;
* `factor`: with `s³ = C + B s + A s²`, `ν(τ) = τ³ + A τ² + B τ + C ∈ K` is `(s + τ)(τ² + Q₁ τ + Q₀)` for every
  `τ ∈ K`, never zero, and `θ ∈ E` with `trK θ = trK (θ Q₁) = trK (θ Q₀) = 0` is zero: `1/(s + τ) =
  (τ² + Q₁ τ + Q₀)/ν(τ)`, a numerator of degree 2 in `τ` whose `E` coefficients span `E`
  (`docs/membership/V5Z_HIDING.md` §3, Lemma A (iii)).
-/

@[expose] public section

namespace Membership.Zk.Compose

open LeanVM.Parameters
open LeanPcs.ZkAlg (frob trK trForm trForm_apply trForm_injective frob_algebraMap frob_ne_self_of_notMem
  frob_frob_ne_self_of_notMem finrank_K_E)

/-- **No `K`-quadratic relation off `K`.** -/
theorem quad_rel_eq_zero {s : E} (hs : s ∉ Set.range (algebraMap K E)) {a b c : K}
    (h : algebraMap K E a + algebraMap K E b * s + algebraMap K E c * s ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  by_cases hc : c = 0
  · subst hc
    by_cases hb : b = 0
    · subst hb
      simp only [map_zero, zero_mul, add_zero] at h
      exact ⟨(map_eq_zero_iff _ (algebraMap K E).injective).1 h, rfl, rfl⟩
    · exfalso
      apply hs
      have hb' : algebraMap K E b ≠ 0 := (map_ne_zero_iff _ (algebraMap K E).injective).2 hb
      simp only [map_zero, zero_mul, add_zero] at h
      refine ⟨-a / b, ?_⟩
      rw [map_div₀, map_neg]
      field_simp
      linear_combination -h
  · exfalso
    have hc' : algebraMap K E c ≠ 0 := (map_ne_zero_iff _ (algebraMap K E).injective).2 hc
    set A := algebraMap K E (a / c) with hA
    set B := algebraMap K E (b / c) with hB
    have hq : s ^ 2 + B * s + A = 0 := by
      rw [hA, hB, map_div₀, map_div₀]
      field_simp
      linear_combination h
    have hq' : frob s ^ 2 + B * frob s + A = 0 := by
      have := congrArg frob hq
      rwa [map_add, map_add, map_mul, map_pow, map_zero, hA, hB, frob_algebraMap, frob_algebraMap] at this
    have hne := frob_ne_self_of_notMem hs
    have h1 : frob s = -s - B := by
      have : (s - frob s) * (s + frob s + B) = 0 := by linear_combination hq - hq'
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h).symm hne
      · linear_combination h
    have h2 : frob (frob s) = s := by
      rw [h1, map_sub, map_neg, h1, hB, frob_algebraMap]
      ring
    exact frob_frob_ne_self_of_notMem hs h2

/-- `1, s, s²` are `K`-linearly independent for `s ∉ K`. -/
theorem linearIndependent_powers {s : E} (hs : s ∉ Set.range (algebraMap K E)) :
    LinearIndependent K ![(1 : E), s, s ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Algebra.smul_def, mul_one] at hg
  obtain ⟨h0, h1, h2⟩ := quad_rel_eq_zero hs hg
  intro i
  fin_cases i <;> assumption

/-- **`1, s, s²` is a `K`-basis of `E`** for `s ∉ K`: every `y` is `a + b s + c s²`. -/
theorem exists_coords {s : E} (hs : s ∉ Set.range (algebraMap K E)) (y : E) :
    ∃ a b c : K, y = algebraMap K E a + algebraMap K E b * s + algebraMap K E c * s ^ 2 := by
  have : FiniteDimensional K E := Module.Finite.of_finite
  have hcard : Fintype.card (Fin 3) = Module.finrank K E := by
    rw [finrank_K_E, Fintype.card_fin]
  let Bs := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_powers hs) hcard
  refine ⟨Bs.repr y 0, Bs.repr y 1, Bs.repr y 2, ?_⟩
  conv_lhs => rw [← Bs.sum_repr y]
  rw [Fin.sum_univ_three]
  simp only [Bs, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Algebra.smul_def, mul_one]

/-- `trK (ofK a * y) = a * trK y`. -/
theorem trK_algebraMap_mul (a : K) (y : E) : trK (algebraMap K E a * y) = a * trK y := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- **The factorization of `1/(s + τ)`**: for `s ∉ K` there are `Q₀, Q₁ ∈ E` and `ν : K → K` with
`(s + τ)(τ² + Q₁ τ + Q₀) = ν(τ)` and `ν(τ) ≠ 0` for every `τ ∈ K`, and the traces against `1, Q₁, Q₀` determine an
element of `E`. -/
theorem factor {s : E} (hs : s ∉ Set.range (algebraMap K E)) :
    ∃ (Q₀ Q₁ : E) (ν : K → K),
      (∀ τ : K, (s + algebraMap K E τ) * (algebraMap K E τ ^ 2 + Q₁ * algebraMap K E τ + Q₀)
          = algebraMap K E (ν τ)) ∧
      (∀ τ : K, ν τ ≠ 0) ∧
      (∀ θ : E, trK θ = 0 → trK (θ * Q₁) = 0 → trK (θ * Q₀) = 0 → θ = 0) := by
  obtain ⟨c0, c1, c2, h3⟩ := exists_coords hs (s ^ 3)
  have h2E : (2 : E) = 0 := CharTwo.two_eq_zero
  set C := algebraMap K E c0
  set B := algebraMap K E c1
  set A := algebraMap K E c2
  refine ⟨s ^ 2 + A * s + B, s + A, fun τ ↦ τ ^ 3 + c2 * τ ^ 2 + c1 * τ + c0, ?_, ?_, ?_⟩
  · intro τ
    simp only [map_add, map_mul, map_pow]
    linear_combination h3 +
      (s * algebraMap K E τ ^ 2 + (s ^ 2 + A * s) * algebraMap K E τ + A * s ^ 2 + B * s) * h2E
  · intro τ hν
    have hfac : (s + algebraMap K E τ) *
        (algebraMap K E τ ^ 2 + (s + A) * algebraMap K E τ + (s ^ 2 + A * s + B))
        = algebraMap K E (τ ^ 3 + c2 * τ ^ 2 + c1 * τ + c0) := by
      simp only [map_add, map_mul, map_pow]
      linear_combination h3 +
        (s * algebraMap K E τ ^ 2 + (s ^ 2 + A * s) * algebraMap K E τ + A * s ^ 2 + B * s) * h2E
    simp only at hν
    rw [hν, map_zero] at hfac
    rcases mul_eq_zero.1 hfac with h | h
    · apply hs
      exact ⟨-τ, by rw [map_neg]; linear_combination -h⟩
    · have := quad_rel_eq_zero (a := τ ^ 2 + c2 * τ + c1) (b := τ + c2) (c := 1) hs (by
        simp only [map_add, map_mul, map_pow, map_one]
        linear_combination h)
      exact one_ne_zero this.2.2
  · intro θ h0 h1 h2
    -- `trK (θ s) = 0` and `trK (θ s²) = 0`, so `trK (θ y) = 0` for every `y`
    have hs1 : trK (θ * s) = 0 := by
      have : θ * (s + A) = θ * s + algebraMap K E c2 * θ := by ring
      rw [this, map_add, trK_algebraMap_mul, h0, mul_zero, add_zero] at h1
      exact h1
    have hs2 : trK (θ * s ^ 2) = 0 := by
      have : θ * (s ^ 2 + A * s + B) =
          θ * s ^ 2 + algebraMap K E c2 * (θ * s) + algebraMap K E c1 * θ := by
        ring
      rw [this, map_add, map_add, trK_algebraMap_mul, trK_algebraMap_mul, hs1, h0] at h2
      simpa using h2
    apply trForm_injective
    ext y
    obtain ⟨a, b, c, rfl⟩ := exists_coords hs y
    rw [trForm_apply, map_zero, LinearMap.zero_apply]
    have : θ * (algebraMap K E a + algebraMap K E b * s + algebraMap K E c * s ^ 2) =
        algebraMap K E a * θ + algebraMap K E b * (θ * s) + algebraMap K E c * (θ * s ^ 2) := by ring
    rw [this, map_add, map_add, trK_algebraMap_mul, trK_algebraMap_mul, trK_algebraMap_mul, h0, hs1, hs2]
    ring

end Membership.Zk.Compose

end
