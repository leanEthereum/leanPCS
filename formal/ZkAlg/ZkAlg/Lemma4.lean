-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-A; `docs/ZK_PLAIN_WHIR.md` Lemma 4 (a), (c)).
import ZkAlg.Frobenius

/-!
# Lemma 4 (a) and (c): `K`-surjectivity by conjugates, annihilators

`ZK_PLAIN_WHIR.md` Lemma 4, over abstract `K ⊂ E` with `[E : K] = 3`.

* **(a)** `combo_surjective`: for `e : κ → ι → E`, the `K`-linear map `K^ι → E^κ`, `x ↦ (Σ_n x_n e_k(n))_k`, is onto
  when the `3 |κ|` vectors `φ^t ∘ e_k` (`t < 3`) are linearly independent over `E`. A `K`-linear form on `E^κ` is
  `y ↦ Σ_k trK (θ_k y_k)` (`dual_pi_repr`); one vanishing on the image gives the relation
  `Σ_{k,t} φ^t(θ_k) φ^t(e_k) = 0`.
* **(c)** `span_rel_eq_annih`: for any `w : U → E`, the `E`-span of the `K`-relations
  `N = {ν ∈ K^U : Σ_u ν_u w_u = 0}` is exactly `{ℓ ∈ E^U : Σ_u ℓ_u φ^t(w_u) = 0, t < 3}`. This holds **without**
  the note's hypotheses (`w` spanning, the conjugates independent), which only serve its dimension count: for `ℓ`
  in the right side, `u ↦ trK (θ ℓ_u)` is a relation for every `θ`, and a trace-dual basis recovers `ℓ` from them.
-/

set_option linter.unusedSectionVars false

namespace ZkAlg

open V5zCore

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E] [CubicOver K E]

/-! ## (a) -/

section A

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The `K`-linear map `x ↦ (Σ_n x_n e_k(n))_k`. -/
def combo (e : κ → ι → E) : (ι → K) →ₗ[K] (κ → E) where
  toFun x k := ∑ n, x n • e k n
  map_add' x y := by funext k; simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by funext k; simp [Finset.smul_sum, smul_smul]

theorem combo_apply (e : κ → ι → E) (x : ι → K) (k : κ) :
    combo (K := K) e x k = ∑ n, algebraMap K E (x n) * e k n := by
  simp [combo, Algebra.smul_def]

omit [Fintype E] [CubicOver K E] [DecidableEq ι] in
/-- A `K`-linear form on `E^κ` is the sum of its restrictions to the coordinates. -/
theorem dual_pi_sum (f : Module.Dual K (κ → E)) (y : κ → E) :
    f y = ∑ k, f (Pi.single k (y k)) := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum]

/-- **Every `K`-linear form on `E^κ` is `y ↦ Σ_k trK (θ_k y_k)`.** -/
theorem dual_pi_repr (f : Module.Dual K (κ → E)) :
    ∃ θ : κ → E, ∀ y, f y = ∑ k, trK (θ k * y k) := by
  choose θ hθ using fun k ↦ exists_trK_repr (f ∘ₗ LinearMap.single K (fun _ : κ ↦ E) k)
  refine ⟨θ, fun y ↦ ?_⟩
  rw [dual_pi_sum f y]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hθ k (y k)]; rfl

/-- **Lemma 4 (a).** If the vectors `φ^t ∘ e_k` (`k ∈ κ`, `t < 3`) are `E`-linearly independent, then
`x ↦ (Σ_n x_n e_k(n))_k` maps `K^ι` onto `E^κ`. -/
theorem combo_surjective (e : κ → ι → E)
    (h : LinearIndependent E (fun p : κ × Fin 3 ↦ fun n ↦ (frob K E)^[p.2] (e p.1 n))) :
    Function.Surjective (combo (K := K) e) := by
  by_contra hns
  have hlt : LinearMap.range (combo (K := K) e) < ⊤ :=
    lt_top_iff_ne_top.2 fun htop ↦ hns (LinearMap.range_eq_top.1 htop)
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  obtain ⟨θ, hθ⟩ := dual_pi_repr f
  -- `f` vanishes on the image of every basis vector.
  have hvan : ∀ n, ∑ k, trK (K := K) (θ k * e k n) = 0 := by
    intro n
    have : f (combo (K := K) e (Pi.single n 1)) = 0 := by
      have h' : f (combo (K := K) e (Pi.single n 1)) ∈ Submodule.map f (LinearMap.range (combo e)) :=
        ⟨_, ⟨_, rfl⟩, rfl⟩
      rw [hf] at h'; exact h'
    rw [hθ] at this
    convert this using 2 with k
    congr 1
    rw [combo_apply, Finset.sum_eq_single n (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  -- So the conjugates satisfy an `E`-linear relation with coefficients `φ^t (θ_k)`.
  have hrel : ∑ p : κ × Fin 3, (frob K E)^[p.2] (θ p.1) • (fun n ↦ (frob K E)^[p.2] (e p.1 n)) = 0 := by
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Fintype.sum_prod_type]
    have := congrArg (algebraMap K E) (hvan n)
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [algebraMap_trK_eq_sum]
    exact Finset.sum_congr rfl fun t _ ↦ (frob_iter_mul _ _ _).symm
  have hz := Fintype.linearIndependent_iff.1 h _ hrel
  apply hf0
  refine LinearMap.ext fun y ↦ ?_
  rw [hθ]
  simp only [LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have : θ k = 0 := hz (k, 0)
  rw [this, zero_mul, map_zero]

end A

/-! ## (c) -/

section C

variable {U : Type*} [Fintype U]

variable (K) in
/-- `ν ↦ Σ_u ν_u w_u`. -/
def relMap (w : U → E) : (U → K) →ₗ[K] E where
  toFun ν := ∑ u, ν u • w u
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

variable (K) in
/-- The `K`-relations of `w`: `N = {ν ∈ K^U : Σ_u ν_u w_u = 0}`. -/
def rel (w : U → E) : Submodule K (U → K) := LinearMap.ker (relMap K w)

omit [Fintype E] [CubicOver K E] in
theorem mem_rel {w : U → E} {ν : U → K} : ν ∈ rel K w ↔ ∑ u, algebraMap K E (ν u) * w u = 0 := by
  simp [rel, relMap, Algebra.smul_def]

/-- A vector of `K^U` in `E^U`. -/
def liftE (ν : U → K) : U → E := fun u ↦ algebraMap K E (ν u)

/-- The conjugate pairings `ℓ ↦ (Σ_u ℓ_u φ^t(w_u))_{t < 3}`, `E`-linear. -/
noncomputable def conjMap (w : U → E) : (U → E) →ₗ[E] (Fin 3 → E) where
  toFun ℓ t := ∑ u, ℓ u * (frob K E)^[t] (w u)
  map_add' x y := by funext t; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by funext t; simp [Finset.mul_sum, mul_assoc]

/-- `{ℓ ∈ E^U : Σ_u ℓ_u φ^t(w_u) = 0, t < 3}`. -/
noncomputable def annih (w : U → E) : Submodule E (U → E) := LinearMap.ker (conjMap (K := K) w)

omit [Fintype E] [CubicOver K E] in
theorem mem_annih {w : U → E} {ℓ : U → E} :
    ℓ ∈ annih (K := K) w ↔ ∀ t : Fin 3, ∑ u, ℓ u * (frob K E)^[t] (w u) = 0 := by
  simp only [annih, LinearMap.mem_ker, conjMap, LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply]

/-- For `ℓ` in the annihilator, `u ↦ trK (θ ℓ_u)` is a relation of `w`. -/
theorem trK_mem_rel {w : U → E} {ℓ : U → E} (hℓ : ℓ ∈ annih (K := K) w) (θ : E) :
    (fun u ↦ trK (K := K) (θ * ℓ u)) ∈ rel K w := by
  rw [mem_annih] at hℓ
  rw [mem_rel]
  simp only [algebraMap_trK]
  have h0 := hℓ 0
  have h1 := hℓ 1
  have h2 := hℓ 2
  simp only [Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_one, Function.iterate_one, Fin.val_two]
    at h0 h1 h2
  -- the `φ`-part is `φ` of the `t = 2` sum, the `φ²`-part `φ²` of the `t = 1` sum
  have e1 : ∑ u, frob K E (θ * ℓ u) * w u = frob K E θ * frob K E (∑ u, ℓ u * (frob K E)^[2] (w u)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hw : frob K E ((frob K E)^[2] (w u)) = w u := frob_frob_frob (K := K) (w u)
    rw [map_mul, map_mul, hw]; ring
  have e2 : ∑ u, frob K E (frob K E (θ * ℓ u)) * w u =
      frob K E (frob K E θ) * frob K E (frob K E (∑ u, ℓ u * frob K E (w u))) := by
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [map_mul]
    rw [frob_frob_frob]; ring
  have e0 : ∑ u, θ * ℓ u * w u = θ * ∑ u, ℓ u * w u := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
  calc ∑ u, (θ * ℓ u + frob K E (θ * ℓ u) + frob K E (frob K E (θ * ℓ u))) * w u
      = ∑ u, θ * ℓ u * w u + ∑ u, frob K E (θ * ℓ u) * w u +
          ∑ u, frob K E (frob K E (θ * ℓ u)) * w u := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
    _ = 0 := by rw [e0, e1, e2, h0, h2, h1]; simp

/-- **Lemma 4 (c).** The `E`-span of the `K`-relations of `w` is the annihilator of the three conjugates of `w`. -/
theorem span_rel_eq_annih (w : U → E) :
    Submodule.span E (liftE (K := K) '' (rel K w : Set (U → K))) = annih (K := K) w := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    rw [SetLike.mem_coe, mem_annih]
    intro t
    rw [SetLike.mem_coe, mem_rel] at hν
    have := congrArg ((frob K E)^[t]) hν
    rw [frob_iter_sum, frob_iter_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [frob_iter_mul, frob_iter_algebraMap]; rfl
  · intro ℓ hℓ
    obtain ⟨b, θ, hb⟩ := exists_trace_dual_basis (K := K) (E := E)
    have hsum : ℓ = ∑ j, b j • liftE (K := K) (fun u ↦ trK (K := K) (θ j * ℓ u)) := by
      funext u
      rw [hb (ℓ u)]
      simp only [Finset.sum_apply, Pi.smul_apply, liftE, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨_, trK_mem_rel hℓ (θ j), rfl⟩

end C

end ZkAlg
