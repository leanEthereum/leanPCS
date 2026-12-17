-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-A).
import Mathlib
import V5zCore.Field

/-!
# The Frobenius of `E/K` and the trace

`K ⊂ E` finite fields with `[E : K] = 3` (`ZK_PLAIN_WHIR.md`'s `K = GF(2^64)`, `E = GF(2^192)`), abstract. Without
Mathlib's Galois API (`LEAN_V5Z_PLAN.md`, R6):

* `frob x = x ^ |K|`, a `K`-algebra map (`FiniteField.frobeniusAlgHom`) with `frob^[3] = id` (`frob_iter_three`),
  whose fixed points are exactly `K` (`frob_eq_self_iff`);
* `tr x = x + frob x + frob (frob x)`, fixed by `frob`, so `K`-valued: `trK : E →ₗ[K] K`
  (`algebraMap_trK : ofK (trK x) = tr x`);
* nondegenerate (`exists_trK_ne_zero`: `X + X^q + X^{q²}` has fewer than `|E| = q³` roots), so every `K`-linear form
  on `E` is `x ↦ trK (θ x)` for one `θ` (`exists_unique_trK_repr`), and every `x` is recovered from its traces
  against a dual basis (`exists_trace_dual_basis`).
-/

set_option linter.unusedSectionVars false

namespace ZkAlg

open Polynomial V5zCore

variable (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E]

/-- **The Frobenius of `E/K`**: `x ↦ x ^ |K|`, a `K`-algebra endomorphism of `E`. -/
noncomputable def frob : E →ₐ[K] E := FiniteField.frobeniusAlgHom K E

variable {K E}

theorem frob_apply (x : E) : frob K E x = x ^ Fintype.card K := FiniteField.frobeniusAlgHom_apply K E x

theorem frob_iter_apply (t : ℕ) (x : E) : (frob K E)^[t] x = x ^ Fintype.card K ^ t := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, frob_apply, ← pow_mul, pow_succ]

theorem frob_algebraMap (a : K) : frob K E (algebraMap K E a) = algebraMap K E a :=
  (frob K E).commutes a

/-- `φ^t` is a `K`-algebra map too. -/
theorem frob_iter_algebraMap (t : ℕ) (a : K) : (frob K E)^[t] (algebraMap K E a) = algebraMap K E a := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, frob_algebraMap]

theorem frob_iter_add (t : ℕ) (x y : E) : (frob K E)^[t] (x + y) = (frob K E)^[t] x + (frob K E)^[t] y := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem frob_iter_mul (t : ℕ) (x y : E) : (frob K E)^[t] (x * y) = (frob K E)^[t] x * (frob K E)^[t] y := by
  simp only [frob_iter_apply, mul_pow]

theorem frob_iter_zero (t : ℕ) : (frob K E)^[t] (0 : E) = 0 := by
  rw [frob_iter_apply, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]

theorem frob_iter_one (t : ℕ) : (frob K E)^[t] (1 : E) = 1 := by
  rw [frob_iter_apply, one_pow]

theorem frob_iter_sub (t : ℕ) (x y : E) : (frob K E)^[t] (x - y) = (frob K E)^[t] x - (frob K E)^[t] y := by
  have h := frob_iter_add (K := K) t (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem frob_iter_sum {ι : Type*} (s : Finset ι) (t : ℕ) (f : ι → E) :
    (frob K E)^[t] (∑ i ∈ s, f i) = ∑ i ∈ s, (frob K E)^[t] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, frob_iter_add, ih]

theorem frob_iter_prod {ι : Type*} (s : Finset ι) (t : ℕ) (f : ι → E) :
    (frob K E)^[t] (∏ i ∈ s, f i) = ∏ i ∈ s, (frob K E)^[t] (f i) := by
  simp only [frob_iter_apply, Finset.prod_pow]

/-- `φ^t (a • y) = a • φ^t y` for `a ∈ K`. -/
theorem frob_iter_smul (t : ℕ) (a : K) (y : E) : (frob K E)^[t] (a • y) = a • (frob K E)^[t] y := by
  rw [Algebra.smul_def, frob_iter_mul, frob_iter_algebraMap, ← Algebra.smul_def]

theorem frob_injective : Function.Injective (frob K E) := (frob K E).toRingHom.injective

theorem frob_iter_injective (t : ℕ) : Function.Injective ((frob K E)^[t]) :=
  Function.Injective.iterate frob_injective t

variable [Fintype E] [CubicOver K E]

theorem card_E_eq : Fintype.card E = Fintype.card K ^ 3 := by
  rw [Module.card_eq_pow_finrank (K := K) (V := E), CubicOver.finrank_eq]

/-- **`φ³ = id`**: `x ^ (q³) = x ^ |E| = x`. -/
theorem frob_iter_three (x : E) : (frob K E)^[3] x = x := by
  rw [frob_iter_apply, ← card_E_eq (K := K) (E := E)]; exact FiniteField.pow_card x

theorem frob_frob_frob (x : E) : frob K E (frob K E (frob K E x)) = x := frob_iter_three (K := K) x

/-- `φ^(t + 3) = φ^t`. -/
theorem frob_iter_add_three (t : ℕ) (x : E) : (frob K E)^[t + 3] x = (frob K E)^[t] x := by
  rw [Function.iterate_add_apply, frob_iter_three]

theorem frob_iter_mod_three (t : ℕ) (x : E) : (frob K E)^[t % 3] x = (frob K E)^[t] x := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 3
    · rw [Nat.mod_eq_of_lt ht]
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
      rw [frob_iter_add_three, Nat.add_mod_right, ih s (by omega)]

omit [Fintype E] [CubicOver K E] in
theorem two_le_card_K : 2 ≤ Fintype.card K := Fintype.one_lt_card

omit [Fintype E] [CubicOver K E] in
/-- **The fixed points of `φ` are `K`**: the `q` elements of `K` are roots of `X^q − X`, which has at most `q`. -/
theorem frob_eq_self_iff (x : E) : frob K E x = x ↔ x ∈ Set.range (algebraMap K E) := by
  classical
  constructor
  · intro hx
    by_contra hxK
    set q := Fintype.card K
    have hq := two_le_card_K (K := K)
    set P : E[X] := X ^ q - X
    have hdeg : P.natDegree = q := by
      simp only [P]; rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp; omega
    have hP0 : P ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg; omega
    have hroot : ∀ y : E, y ^ q = y → y ∈ P.roots := fun y hy ↦ by
      rw [mem_roots hP0]; simp [P, hy]
    let S : Finset E := insert x (Finset.univ.image (algebraMap K E))
    have hS : S ⊆ P.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset]
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hroot _ (by rwa [frob_apply] at hx)
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
        exact hroot _ (by rw [← map_pow, FiniteField.pow_card])
    have hcard : S.card = q + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (algebraMap K E).injective,
        Finset.card_univ]
      intro hmem
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hmem
      exact hxK ⟨a, rfl⟩
    have := (Finset.card_le_card hS).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
    omega
  · rintro ⟨a, rfl⟩; exact frob_algebraMap a

omit [Fintype E] [CubicOver K E] in
theorem frob_ne_self_of_notMem {x : E} (hx : x ∉ Set.range (algebraMap K E)) : frob K E x ≠ x :=
  fun h ↦ hx ((frob_eq_self_iff x).1 h)

/-- For `x ∉ K`, `φ² x ≠ x` too (else `φ x = φ³ x = x`). -/
theorem frob_frob_ne_self_of_notMem {x : E} (hx : x ∉ Set.range (algebraMap K E)) :
    frob K E (frob K E x) ≠ x := by
  intro h
  apply frob_ne_self_of_notMem hx
  have := congrArg (frob K E) h
  rwa [frob_frob_frob, eq_comm] at this

/-! ## The trace -/

/-- **The trace** `Tr x = x + φ x + φ² x`, as a map `E → E`. -/
noncomputable def tr (x : E) : E := x + frob K E x + frob K E (frob K E x)

omit [Fintype E] [CubicOver K E] in
theorem tr_def (x : E) : tr (K := K) x = x + frob K E x + frob K E (frob K E x) := rfl

theorem frob_tr (x : E) : frob K E (tr (K := K) x) = tr (K := K) x := by
  simp only [tr, map_add, frob_frob_frob]; ring

theorem tr_mem_range (x : E) : tr (K := K) x ∈ Set.range (algebraMap K E) :=
  (frob_eq_self_iff _).1 (frob_tr x)

/-- **The trace `E → K`**, `K`-linear. -/
noncomputable def trK : E →ₗ[K] K where
  toFun x := (tr_mem_range (K := K) x).choose
  map_add' x y := by
    apply (algebraMap K E).injective
    rw [map_add, (tr_mem_range x).choose_spec, (tr_mem_range y).choose_spec,
      (tr_mem_range (x + y)).choose_spec]
    simp only [tr, map_add]; ring
  map_smul' a x := by
    apply (algebraMap K E).injective
    rw [RingHom.id_apply, smul_eq_mul, map_mul, (tr_mem_range x).choose_spec,
      (tr_mem_range (a • x)).choose_spec]
    simp only [tr, Algebra.smul_def, map_mul, frob_algebraMap]; ring

/-- `ofK (trK x) = x + φ x + φ² x`. -/
theorem algebraMap_trK (x : E) : algebraMap K E (trK x) = x + frob K E x + frob K E (frob K E x) :=
  (tr_mem_range x).choose_spec

/-- The trace as a sum over the three iterates. -/
theorem algebraMap_trK_eq_sum (x : E) :
    algebraMap K E (trK x) = ∑ t : Fin 3, (frob K E)^[t] x := by
  rw [algebraMap_trK, Fin.sum_univ_three]; rfl

/-- **The trace is not zero**: `X + X^q + X^{q²}` is a nonzero polynomial of degree `q² < q³ = |E|`. -/
theorem exists_trK_ne_zero : ∃ x : E, trK (K := K) x ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  set q := Fintype.card K
  have hq := two_le_card_K (K := K)
  set P : E[X] := X + X ^ q + X ^ (q ^ 2)
  have hcoeff : P.coeff 1 = 1 := by
    have h1 : q ≠ 1 := by omega
    have h2 : q ^ 2 ≠ 1 := by
      have : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
      omega
    simp [P, coeff_X_pow, Ne.symm h1, Ne.symm h2]
  have hP0 : P ≠ 0 := fun h ↦ by rw [h, coeff_zero] at hcoeff; exact zero_ne_one hcoeff
  have hdeg : P.natDegree ≤ q ^ 2 := by
    have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
    simp only [P]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · simpa using h1
    · simpa using h2
    · simp
  have hsub : (Finset.univ : Finset E) ⊆ P.roots.toFinset := by
    intro y _
    rw [Multiset.mem_toFinset, mem_roots hP0]
    have hy := algebraMap_trK (K := K) y
    rw [hall y, map_zero, frob_apply, frob_apply, ← pow_mul, ← sq] at hy
    simp only [P, IsRoot, eval_add, eval_X, eval_pow]
    exact hy.symm
  have h := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans hdeg))
  rw [Finset.card_univ, card_E_eq (K := K)] at h
  have : q ^ 2 < q ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  exact (not_le.2 this) h

/-- For `θ ≠ 0`, `x ↦ trK (θ x)` is not zero. -/
theorem exists_trK_mul_ne_zero {θ : E} (hθ : θ ≠ 0) : ∃ x : E, trK (K := K) (θ * x) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_trK_ne_zero (K := K) (E := E)
  exact ⟨θ⁻¹ * x, by rwa [← mul_assoc, mul_inv_cancel₀ hθ, one_mul]⟩

/-- The trace form: `θ ↦ (x ↦ trK (θ x))`. -/
noncomputable def trForm : E →ₗ[K] Module.Dual K E where
  toFun θ := trK ∘ₗ LinearMap.mulLeft K θ
  map_add' θ θ' := by ext x; simp [add_mul]
  map_smul' a θ := by ext x; simp

theorem trForm_apply (θ x : E) : trForm (K := K) θ x = trK (θ * x) := rfl

theorem trForm_injective : Function.Injective (trForm (K := K) (E := E)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro θ hθ
  by_contra hne
  obtain ⟨x, hx⟩ := exists_trK_mul_ne_zero (K := K) hne
  exact hx (by rw [← trForm_apply, hθ, LinearMap.zero_apply])

theorem trForm_bijective : Function.Bijective (trForm (K := K) (E := E)) := by
  have : FiniteDimensional K E := Module.Finite.of_finite
  refine ⟨trForm_injective, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1
    trForm_injective

/-- **Every `K`-linear form on `E` is `x ↦ trK (θ x)`**, for exactly one `θ`. -/
theorem exists_unique_trK_repr (ℓ : Module.Dual K E) : ∃! θ : E, ∀ x, ℓ x = trK (θ * x) := by
  obtain ⟨θ, hθ⟩ := trForm_bijective.2 ℓ
  refine ⟨θ, fun x ↦ by rw [← hθ, trForm_apply], fun θ' h' ↦ trForm_injective (K := K) ?_⟩
  rw [hθ]; ext x; rw [trForm_apply, h']

theorem exists_trK_repr (ℓ : Module.Dual K E) : ∃ θ : E, ∀ x, ℓ x = trK (θ * x) :=
  (exists_unique_trK_repr ℓ).exists

/-- **A trace-dual basis**: every `x` is `Σ_j ofK (trK (θ_j x)) b_j`. -/
theorem exists_trace_dual_basis :
    ∃ b θ : Fin 3 → E, ∀ x : E, x = ∑ j, algebraMap K E (trK (θ j * x)) * b j := by
  have : FiniteDimensional K E := Module.Finite.of_finite
  let B := Module.finBasisOfFinrankEq K E (CubicOver.finrank_eq (K := K) (E := E))
  choose θ hθ using fun j ↦ exists_trK_repr (B.coord j)
  refine ⟨B, θ, fun x ↦ ?_⟩
  conv_lhs => rw [← B.sum_repr x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Algebra.smul_def, ← hθ j x, Module.Basis.coord_apply]

end ZkAlg
