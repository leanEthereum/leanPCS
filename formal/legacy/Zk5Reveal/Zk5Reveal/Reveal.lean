-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-N; `docs/membership/V5Z_HIDING.md` §1, §2, §4), adapted to v5c (`docs/night/mgas.md` §2.2).
import Zk5Reveal.Bad
import Mathlib.Probability.Distributions.Uniform

/-!
# `revealedUniform5` (v5c): `(X, C, S)` is uniform on `E³` over the padding rows

v5c's version of `V5Z_HIDING.md`'s theorem (`docs/night/mgas.md` §2.2) over **abstract half-domain data**. v5c reveals
`X = ũ(s)`, `C = ṽ(s + 1)`, `S = ũ(s + 1) + ṽ(s)` (v5z revealed `(ũ(s), ũ(s+1), ṽ(s), ṽ(s+1))`, uniform on `E⁴`).

* the padding rows `ι` (`N = |ι|`), row `i` with its points `t_i` and `t_i + 1` in `K`, the `S(t_i) = t_i² + t_i`
  distinct;
* the interpolation weights `L p z` of the domain point `p` at `z` (`ũ(z) = Σ_p L p z · u(p)`), given at the padding
  points and `z ∈ {s, s + 1}` by `L p z = κ/(z + p)`, `κ ≠ 0` (`LagrangeAt`, unchanged);
* padding row `i` has three words `x_i, c_i, e_i ∈ K`: `u(t_i) = x_i` (the `X` cell), `v(t_i) = e_i` (`Y`),
  `v(t_i + 1) = c_i` (`C`), `u(t_i + 1) = e_i + c_i + x_i c_i` (`V`); the rest of the witness enters `(X, C, S)` as a
  constant `w ∈ E³` (`revealed5`).

**Theorem** (`revealedUniform5`). For `N ≥ 6` there is a set `Bad t` of `x`-words, depending on the points alone, with
`Pr[x ∈ Bad t] ≤ |K|^17/|K|^N` (v5z: `|K|^11`), such that for every `s ∉ K`, every weights `L` of the shape above,
every `x ∉ Bad t` and every `w`, `(X, C, S) = revealed5 …` is **exactly uniform on `E³`** over uniform `c`- and
`e`-words (the `c`-words alone already suffice: `e` moves `(X, C, S)` by a constant-in-`c` translate). No `α` appears.

*Proof.* Given `x`, `(c, e) ↦ (X, C, S)` is `K`-affine (`revealed5_eq`), its linear part `Λ` onto `E³`
(`lin_surjective`): by the closed forms (`weights`) the `c`-words alone move `(X, C, S)` by
`κ · ((s F₀ + F₁ + s F₂ + F₃), ((s + 1) F₀ + F₁), (F₀ + (s + 1) F₂ + F₃))`, `F_k = Σ_i c_i g_k(i)/(σ + τ_i)`,
`g = (1, t, x, t x)`; the four-fold `F` is onto `E⁴` (Lemmas A and B, `x ∉ Bad t`), and the above is onto `E³`
(solved with `F₃ = 0`). An affine map onto has all fibers of the size of its kernel (`card_fiber_affine`), so the image
of the uniform distribution is uniform (`map_uniform_of_card_fiber`).
-/

set_option linter.unusedSectionVars false

namespace Zk5Reveal

open ZkAlg V5zCore

section Fibers

/-- The fibers of an affine map over a surjective homomorphism all have the size of its kernel
(`QuotientSecurity.ZeroKnowledge`'s lemma, restated). -/
theorem card_fiber_affine {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [DecidableEq G] [DecidableEq H] (φ : G →+ H) (hs : Function.Surjective φ) (e b : H) :
    (Finset.univ.filter fun x ↦ e + φ x = b).card = (Finset.univ.filter fun x ↦ φ x = 0).card := by
  obtain ⟨x₀, hx₀⟩ := hs (b - e)
  refine Finset.card_bij (fun x _ ↦ x - x₀) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [map_sub, hx₀, ← hx.2]
    abel
  · intro x _ y _ h
    exact sub_left_injective h
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨y + x₀, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [map_add, hy.2, hx₀]
    abel

open scoped ENNReal in
theorem sum_ite_const {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (c : ℝ≥0∞) :
    (∑ x, if p x then c else 0) = (Finset.univ.filter p).card * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

open scoped ENNReal in
/-- **Equal fibers make the image of the uniform distribution uniform.** -/
theorem map_uniform_of_card_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty α]
    [Nonempty β] (f : α → β) (k : ℕ) (hk : ∀ b, (Finset.univ.filter fun a ↦ f a = b).card = k) :
    PMF.map f (PMF.uniformFintype α) = PMF.uniformFintype β := by
  have hα : Fintype.card α = Fintype.card β * k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _))]
    simp only [hk, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hα
    exact Fintype.card_ne_zero hα
  ext b
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  simp only [PMF.uniformFintype_apply]
  erw [sum_ite_const]
  have hfc : ∀ [DecidablePred fun a ↦ b = f a], (Finset.univ.filter fun a ↦ b = f a).card = k :=
    fun {_} ↦ by
      rw [← hk b]
      congr 1
      ext a
      simp [eq_comm]
  rw [@hfc (fun a ↦ Classical.propDecidable _), hα, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
    (Or.inr (by exact_mod_cast hk0)), mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hk0) (ENNReal.natCast_ne_top _), mul_one]

end Fibers

section Model

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {ι : Type*}

/-- **The interpolation weights at `s` and `s + 1`** at the padding points: `L p z (z + p) = κ`, `κ ≠ 0`. -/
structure LagrangeAt (L : K → E → E) (κ s : E) (t : ι → K) : Prop where
  ne : κ ≠ 0
  weight : ∀ i (p : K) (z : E), (p = t i ∨ p = t i + 1) → (z = s ∨ z = s + 1) →
    L p z * (z + algebraMap K E p) = κ

variable [Fintype ι]

/-- The padding rows' part of `ũ(z)`: `Σ_i x_i L_{t_i}(z) + (e_i + c_i + x_i c_i) L_{t_i + 1}(z)`. -/
noncomputable def padU (L : K → E → E) (t x c e : ι → K) (z : E) : E :=
  ∑ i, (algebraMap K E (x i) * L (t i) z + algebraMap K E (e i + c i + x i * c i) * L (t i + 1) z)

/-- The padding rows' part of `ṽ(z)`: `Σ_i e_i L_{t_i}(z) + c_i L_{t_i + 1}(z)`. -/
noncomputable def padV (L : K → E → E) (t c e : ι → K) (z : E) : E :=
  ∑ i, (algebraMap K E (e i) * L (t i) z + algebraMap K E (c i) * L (t i + 1) z)

/-- **The revealed values** `(X, C, S) = (ũ(s), ṽ(s + 1), ũ(s + 1) + ṽ(s))`, the witness's other cells
contributing `w`. -/
noncomputable def revealed5 (L : K → E → E) (s : E) (t : ι → K) (w : E × E × E) (x c e : ι → K) :
    E × E × E :=
  (w.1 + padU L t x c e s, w.2.1 + padV L t c e (s + 1),
    w.2.2 + (padU L t x c e (s + 1) + padV L t c e s))

end Model

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [Field E] [Fintype E] [Algebra K E]
  [CubicOver K E] [CharP E 2]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear part in `(c, e)`, `x` fixed. -/
noncomputable def lin (L : K → E → E) (s : E) (t x : ι → K) : ((ι → K) × (ι → K)) →+ E × E × E where
  toFun ce :=
    (∑ i, algebraMap K E (ce.2 i + ce.1 i + x i * ce.1 i) * L (t i + 1) s,
      ∑ i, (algebraMap K E (ce.2 i) * L (t i) (s + 1) + algebraMap K E (ce.1 i) * L (t i + 1) (s + 1)),
      ∑ i, (algebraMap K E (ce.2 i + ce.1 i + x i * ce.1 i) * L (t i + 1) (s + 1) +
        (algebraMap K E (ce.2 i) * L (t i) s + algebraMap K E (ce.1 i) * L (t i + 1) s)))
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, map_mul, Prod.mk_add_mk,
      ← Finset.sum_add_distrib]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `revealed5` is `const + lin`. -/
theorem revealed5_eq (L : K → E → E) (s : E) (t x : ι → K) (w : E × E × E) (c e : ι → K) :
    revealed5 L s t w x c e =
      (w.1 + ∑ i, algebraMap K E (x i) * L (t i) s, w.2.1,
        w.2.2 + ∑ i, algebraMap K E (x i) * L (t i) (s + 1)) + lin L s t x (c, e) := by
  simp only [revealed5, lin, padU, padV, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [add_assoc, ← Finset.sum_add_distrib]
  · rfl
  · simp only [add_assoc, ← Finset.sum_add_distrib]

/-- **The closed forms** (`V5Z_HIDING.md` §2): with `T = t_i`, `D = σ + τ_i = (s + T)(s + T + 1)`,
`L_T(s) = L_{T+1}(s+1) = κ (s + T + 1)/D` and `L_{T+1}(s) = L_T(s+1) = κ (s + T)/D`. -/
theorem weights {L : K → E → E} {κ s : E} {t : ι → K} (hL : LagrangeAt L κ s t) (i : ι)
    (hD : s ^ 2 + s + algebraMap K E (S (t i)) ≠ 0) :
    L (t i) s = κ * (s + algebraMap K E (t i) + 1) * (s ^ 2 + s + algebraMap K E (S (t i)))⁻¹ ∧
    L (t i + 1) s = κ * (s + algebraMap K E (t i)) * (s ^ 2 + s + algebraMap K E (S (t i)))⁻¹ ∧
    L (t i) (s + 1) = κ * (s + algebraMap K E (t i)) * (s ^ 2 + s + algebraMap K E (S (t i)))⁻¹ ∧
    L (t i + 1) (s + 1) = κ * (s + algebraMap K E (t i) + 1) * (s ^ 2 + s + algebraMap K E (S (t i)))⁻¹ := by
  have h2E : (2 : E) = 0 := CharTwo.two_eq_zero
  set T := algebraMap K E (t i)
  set D := s ^ 2 + s + algebraMap K E (S (t i))
  have hD' : D = (s + T) * (s + T + 1) := by
    simp only [D, T, S, map_add, map_pow]
    linear_combination (-(s * algebraMap K E (t i))) * h2E
  -- `L a = κ` and `a b = D` give `L = κ b / D`
  have key : ∀ (l a b : E), l * a = κ → a * b = D → l = κ * b * D⁻¹ := by
    intro l a b hl hab
    calc l = l * (D * D⁻¹) := by rw [mul_inv_cancel₀ hD, mul_one]
      _ = (l * a) * b * D⁻¹ := by rw [← hab]; ring
      _ = κ * b * D⁻¹ := by rw [hl]
  have w1 := hL.weight i (t i) s (Or.inl rfl) (Or.inl rfl)
  have w2 := hL.weight i (t i + 1) s (Or.inr rfl) (Or.inl rfl)
  have w3 := hL.weight i (t i) (s + 1) (Or.inl rfl) (Or.inr rfl)
  have w4 := hL.weight i (t i + 1) (s + 1) (Or.inr rfl) (Or.inr rfl)
  rw [map_add, map_one] at w2 w4
  refine ⟨key _ _ _ w1 (by rw [hD']), key _ _ _ w2 (by rw [hD']; ring), key _ _ _ w3 (by rw [hD']; ring),
    key _ _ _ w4 (by rw [hD']; linear_combination (s + T + 1) * h2E)⟩

/-- `σ = s² + s ∉ K` for `s ∉ K`. -/
theorem sigma_notMem {s : E} (hs : s ∉ Set.range (algebraMap K E)) :
    s ^ 2 + s ∉ Set.range (algebraMap K E) := by
  rintro ⟨k, hk⟩
  have := quad_rel_eq_zero (a := -k) (b := 1) (c := 1) hs (by
    rw [map_neg, map_one, hk]; ring)
  exact one_ne_zero this.2.2

/-- `CharP K 2` from `CharP E 2`. -/
theorem charP_K (E : Type*) [Field E] [Algebra K E] [CharP E 2] : CharP K 2 :=
  ⟨fun n ↦ by
    rw [← (algebraMap K E).injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff E 2]⟩

/-- The algebra of the solution: `F` as chosen gives `(X, C, S)` as asked (characteristic 2). -/
theorem solve_aux {κ s ρ1 ρ2 ρ3 r1 r2 r3 : E} (h2E : (2 : E) = 0) (h1 : κ * ρ1 = r1) (h2 : κ * ρ2 = r2)
    (h3 : κ * ρ3 = r3) :
    κ * (s * (ρ1 + ρ2 + s * (ρ1 + ρ2 + ρ3)) + (ρ2 + (s + 1) * (ρ1 + ρ2 + s * (ρ1 + ρ2 + ρ3))) +
        s * (ρ1 + ρ2 + ρ3) + 0) = r1 ∧
      κ * ((s + 1) * (ρ1 + ρ2 + s * (ρ1 + ρ2 + ρ3)) + (ρ2 + (s + 1) * (ρ1 + ρ2 + s * (ρ1 + ρ2 + ρ3)))) = r2 ∧
      κ * ((ρ1 + ρ2 + s * (ρ1 + ρ2 + ρ3)) + (s + 1) * (ρ1 + ρ2 + ρ3) + 0) = r3 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (κ * (ρ2 + s * (ρ1 + ρ2 + ρ3) + s * (ρ1 + ρ2 + s * (ρ1 + ρ2 + ρ3)))) * h2E + h1
  · linear_combination (κ * (s + 1) * (ρ1 + ρ2 + s * (ρ1 + ρ2 + ρ3))) * h2E + h2
  · linear_combination (κ * (ρ1 + ρ2 + s * (ρ1 + ρ2 + ρ3))) * h2E + h3

/-- **The linear part is onto `E³`** for `s ∉ K` and `x ∉ Bad t`. -/
theorem lin_surjective {s : E} (hs : s ∉ Set.range (algebraMap K E)) {L : K → E → E} {κ : E} {t : ι → K}
    (hL : LagrangeAt L κ s t) (_ht : Function.Injective fun i ↦ S (t i)) (_hN : 6 ≤ Fintype.card ι)
    {x : ι → K} (hx : x ∉ Bad t) : Function.Surjective (lin L s t x) := by
  have : CharP K 2 := charP_K E
  have h2E : (2 : E) = 0 := CharTwo.two_eq_zero
  have hκ := hL.ne
  have hσ : s ^ 2 + s ∉ Set.range (algebraMap K E) := sigma_notMem hs
  set τ : ι → K := fun i ↦ S (t i)
  have hD : ∀ i, s ^ 2 + s + algebraMap K E (τ i) ≠ 0 := by
    intro i h0
    exact hσ ⟨-τ i, by rw [map_neg]; linear_combination -h0⟩
  have hw := fun i ↦ weights hL i (hD i)
  -- the `c`-words' four sums
  have hF : Function.Surjective (combo (K := K) (recipW (s ^ 2 + s) τ (gC t x))) := by
    apply recip_surjective hσ τ (gC t x)
    by_contra h
    exact hx h
  set F := combo (K := K) (recipW (s ^ 2 + s) τ (gC t x))
  have g0 : gC t x 0 = fun _ ↦ 1 := rfl
  have g1 : gC t x 1 = t := rfl
  have g2 : gC t x 2 = x := rfl
  have g3 : gC t x 3 = fun i ↦ t i * x i := rfl
  have hc1 : ∀ c, (lin L s t x (c, 0)).1 = κ * (s * F c 0 + F c 1 + s * F c 2 + F c 3) := by
    intro c
    simp only [lin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, F, combo_apply, recipW, g0, g1, g2, g3, Finset.mul_sum,
      ← Finset.sum_add_distrib, Pi.zero_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hw i).2.1]
    simp only [div_eq_mul_inv, map_one, map_add, map_mul, map_zero, τ]
    ring
  have hc2 : ∀ c, (lin L s t x (c, 0)).2.1 = κ * ((s + 1) * F c 0 + F c 1) := by
    intro c
    simp only [lin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, F, combo_apply, recipW, g0, g1, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.zero_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hw i).2.2.2]
    simp only [div_eq_mul_inv, map_one, map_zero, τ]
    ring
  have hc3 : ∀ c, (lin L s t x (c, 0)).2.2 = κ * (F c 0 + (s + 1) * F c 2 + F c 3) := by
    intro c
    simp only [lin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, F, combo_apply, recipW, g0, g2, g3, Finset.mul_sum,
      ← Finset.sum_add_distrib, Pi.zero_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hw i).2.1, (hw i).2.2.2]
    simp only [div_eq_mul_inv, map_one, map_add, map_mul, map_zero, τ]
    linear_combination (κ * (s ^ 2 + s + algebraMap K E (S (t i)))⁻¹ * algebraMap K E (c i) *
      (s + algebraMap K E (t i))) * h2E
  -- solve
  rintro ⟨r1, r2, r3⟩
  have hκi : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ
  obtain ⟨ρ1, hρ1⟩ : ∃ ρ, κ * ρ = r1 := ⟨κ⁻¹ * r1, mul_inv_cancel_left₀ hκ r1⟩
  obtain ⟨ρ2, hρ2⟩ : ∃ ρ, κ * ρ = r2 := ⟨κ⁻¹ * r2, mul_inv_cancel_left₀ hκ r2⟩
  obtain ⟨ρ3, hρ3⟩ : ∃ ρ, κ * ρ = r3 := ⟨κ⁻¹ * r3, mul_inv_cancel_left₀ hκ r3⟩
  obtain ⟨c, hcF⟩ := hF ![ρ1 + ρ2 + s * (ρ1 + ρ2 + ρ3),
    ρ2 + (s + 1) * (ρ1 + ρ2 + s * (ρ1 + ρ2 + ρ3)), ρ1 + ρ2 + ρ3, 0]
  have e0 : F c 0 = ρ1 + ρ2 + s * (ρ1 + ρ2 + ρ3) := by rw [hcF]; rfl
  have e1 : F c 1 = ρ2 + (s + 1) * (ρ1 + ρ2 + s * (ρ1 + ρ2 + ρ3)) := by rw [hcF]; rfl
  have e2 : F c 2 = ρ1 + ρ2 + ρ3 := by rw [hcF]; rfl
  have e3 : F c 3 = 0 := by rw [hcF]; rfl
  obtain ⟨q1, q2, q3'⟩ := solve_aux (s := s) h2E hρ1 hρ2 hρ3
  refine ⟨(c, 0), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · rw [hc1, e0, e1, e2, e3]; exact q1
  · rw [hc2, e0, e1]; exact q2
  · rw [hc3, e0, e2, e3]; exact q3'

/-- **Given `x ∉ Bad t`, `(X, C, S)` is exactly uniform on `E³`** over uniform `c`- and `e`-words. -/
theorem revealed5_uniform {s : E} (hs : s ∉ Set.range (algebraMap K E)) {L : K → E → E} {κ : E}
    {t : ι → K} (hL : LagrangeAt L κ s t) (ht : Function.Injective fun i ↦ S (t i))
    (hN : 6 ≤ Fintype.card ι) {x : ι → K} (hx : x ∉ Bad t) (w : E × E × E) :
    PMF.map (fun ce : (ι → K) × (ι → K) ↦ revealed5 L s t w x ce.1 ce.2) (PMF.uniformFintype _) =
      PMF.uniformFintype (E × E × E) := by
  classical
  apply map_uniform_of_card_fiber _ (Finset.univ.filter fun ce ↦ lin L s t x ce = 0).card
  intro r
  rw [← card_fiber_affine (lin L s t x) (lin_surjective hs hL ht hN hx)
    (w.1 + ∑ i, algebraMap K E (x i) * L (t i) s, w.2.1,
      w.2.2 + ∑ i, algebraMap K E (x i) * L (t i) (s + 1)) r]
  congr 1
  exact Finset.filter_congr fun ce _ ↦ by rw [revealed5_eq]

open scoped ENNReal in
/-- **`revealedUniform5`** (v5c). For `N ≥ 6` padding rows with distinct `S(t_i)`, the bad set of `x`-words has
probability at most `|K|^17/|K|^N`, and off it, for every `s ∉ K`, every interpolation weights at `s, s + 1` of the
Lagrange shape and every witness (`w`), the revealed `(X, C, S)` is exactly uniform on `E³` over the padding rows'
`c`- and `e`-words. -/
theorem revealedUniform5 (t : ι → K) (ht : Function.Injective fun i ↦ S (t i)) (hN : 6 ≤ Fintype.card ι) :
    (PMF.uniformFintype (ι → K)).toOuterMeasure (Bad t) ≤
        (Fintype.card K : ℝ≥0∞) ^ 17 / (Fintype.card K : ℝ≥0∞) ^ Fintype.card ι ∧
      ∀ s : E, s ∉ Set.range (algebraMap K E) → ∀ (L : K → E → E) (κ : E), LagrangeAt L κ s t →
        ∀ x ∉ Bad t, ∀ w : E × E × E,
          PMF.map (fun ce : (ι → K) × (ι → K) ↦ revealed5 L s t w x ce.1 ce.2) (PMF.uniformFintype _) =
            PMF.uniformFintype (E × E × E) := by
  have : CharP K 2 := charP_K E
  exact ⟨prob_bad_le t ht hN, fun s hs L κ hL x hx w ↦ revealed5_uniform hs hL ht hN hx w⟩

/-- info: 'Zk5Reveal.revealedUniform5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms revealedUniform5

end Zk5Reveal
