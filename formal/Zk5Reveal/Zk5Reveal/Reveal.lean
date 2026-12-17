-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-N; `docs/membership/V5Z_HIDING.md` §1, §2, §4).
import Zk5Reveal.Bad
import Mathlib.Probability.Distributions.Uniform

/-!
# `revealedUniform5`: `(X, C, Y, V)` is uniform on `E⁴` over the padding rows

`V5Z_HIDING.md`'s theorem over **abstract half-domain data**:

* the padding rows `ι` (`N = |ι|`), row `i` with its points `t_i` (its `X`- and `Y`-cells) and `t_i + 1` (its `C`-
  and `V`-cells) in `K`, the `S(t_i) = t_i² + t_i` distinct;
* the interpolation weights `L p z` of the domain point `p` at `z` (`ũ(z) = Σ_p L p z · u(p)`), given at the padding
  points and `z ∈ {s, s + 1}` by `L p z = κ/(z + p)`, `κ ≠ 0` (`LagrangeAt`: the Lagrange basis of `T'` at `s`, with
  `κ = Z'(s)/Z'(0)'`, `Z'` linearized; `κ(s + 1) = κ(s)` as `1 ∈ T'`);
* padding row `i` has three words `x_i, c_i, e_i ∈ K`: `u(t_i) = x_i`, `u(t_i + 1) = c_i`, `v(t_i) = e_i`,
  `v(t_i + 1) = e_i + c_i + x_i c_i`; the rest of the witness enters `(X, C, Y, V)` as a constant `w ∈ E⁴`
  (`revealed5`).

**Theorem** (`revealedUniform5`). For `N ≥ 6` there is a set `Bad t` of `x`-words, depending on the points alone, with
`Pr[x ∈ Bad t] ≤ |K|^11/|K|^N`, such that for every `s ∉ K`, every weights `L` of the shape above, every `x ∉ Bad t`
and every `w`, `(X, C, Y, V) = revealed5 …` is **exactly uniform on `E⁴`** over uniform `c`- and `e`-words. No `α`
appears: the revealed values are `W`'s evaluations.

*Proof.* Given `x`, `(c, e) ↦ (X, C, Y, V)` is `K`-affine (`revealed5_eq`), its linear part `Λ` onto `E⁴`
(`lin_surjective`): by the closed forms (`weights`) `Λ` is, in the note's normal form, the `c`-words' map
`F = (Σ c_i (1, t_i, x_i)/(σ + τ_i))` onto `E³` (Lemmas A and B, `x ∉ Bad t`) for `(X, C, Y + V)`, then the `e`-words'
`G = Σ e_i/(σ + τ_i)` onto `E` for `Y`. An affine map onto has all fibers of the size of its kernel
(`card_fiber_affine`), so the image of the uniform distribution is uniform (`map_uniform_of_card_fiber`).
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
/-- **Equal fibers make the image of the uniform distribution uniform.** -/
theorem map_uniform_of_card_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] [Nonempty α]
    [Nonempty β] (f : α → β) (k : ℕ) (hk : ∀ b, (Finset.univ.filter fun a ↦ f a = b).card = k) :
    PMF.map f (PMF.uniformOfFintype α) = PMF.uniformOfFintype β := by
  have hα : Fintype.card α = Fintype.card β * k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _))]
    simp only [hk, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, mul_zero] at hα
    exact Fintype.card_ne_zero hα
  ext b
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfil : (Finset.univ.filter fun a ↦ b = f a) = Finset.univ.filter fun a ↦ f a = b :=
    Finset.filter_congr fun _ _ ↦ eq_comm
  rw [hfil, hk, hα, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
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

/-- The padding rows' part of `ũ(z)`: `Σ_i x_i L_{t_i}(z) + c_i L_{t_i + 1}(z)`. -/
noncomputable def padU (L : K → E → E) (t x c : ι → K) (z : E) : E :=
  ∑ i, (algebraMap K E (x i) * L (t i) z + algebraMap K E (c i) * L (t i + 1) z)

/-- The padding rows' part of `ṽ(z)`: `Σ_i e_i L_{t_i}(z) + (e_i + c_i + x_i c_i) L_{t_i + 1}(z)`. -/
noncomputable def padV (L : K → E → E) (t x c e : ι → K) (z : E) : E :=
  ∑ i, (algebraMap K E (e i) * L (t i) z + algebraMap K E (e i + c i + x i * c i) * L (t i + 1) z)

/-- **The revealed values** `(X, C, Y, V) = (ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1))`, the witness's other cells
contributing `w`. -/
noncomputable def revealed5 (L : K → E → E) (s : E) (t : ι → K) (w : E × E × E × E) (x c e : ι → K) :
    E × E × E × E :=
  (w.1 + padU L t x c s, w.2.1 + padU L t x c (s + 1), w.2.2.1 + padV L t x c e s,
    w.2.2.2 + padV L t x c e (s + 1))

end Model

variable {K E : Type*} [Field K] [Fintype K] [DecidableEq K] [Field E] [Fintype E] [Algebra K E]
  [CubicOver K E] [CharP E 2]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear part in `(c, e)`, `x` fixed. -/
noncomputable def lin (L : K → E → E) (s : E) (t x : ι → K) : ((ι → K) × (ι → K)) →+ E × E × E × E where
  toFun ce :=
    (∑ i, algebraMap K E (ce.1 i) * L (t i + 1) s, ∑ i, algebraMap K E (ce.1 i) * L (t i + 1) (s + 1),
      ∑ i, (algebraMap K E (ce.2 i) * L (t i) s + algebraMap K E (ce.2 i + ce.1 i + x i * ce.1 i) * L (t i + 1) s),
      ∑ i, (algebraMap K E (ce.2 i) * L (t i) (s + 1) +
        algebraMap K E (ce.2 i + ce.1 i + x i * ce.1 i) * L (t i + 1) (s + 1)))
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, map_mul, Prod.mk_add_mk,
      ← Finset.sum_add_distrib]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `revealed5` is `const + lin`. -/
theorem revealed5_eq (L : K → E → E) (s : E) (t x : ι → K) (w : E × E × E × E) (c e : ι → K) :
    revealed5 L s t w x c e =
      (w.1 + ∑ i, algebraMap K E (x i) * L (t i) s, w.2.1 + ∑ i, algebraMap K E (x i) * L (t i) (s + 1),
        w.2.2.1, w.2.2.2) + lin L s t x (c, e) := by
  simp only [revealed5, lin, padU, padV, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [add_assoc, ← Finset.sum_add_distrib]
  · simp only [add_assoc, ← Finset.sum_add_distrib]
  · rfl
  · rfl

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

/-- **The linear part is onto `E⁴`** for `s ∉ K` and `x ∉ Bad t`. -/
theorem lin_surjective {s : E} (hs : s ∉ Set.range (algebraMap K E)) {L : K → E → E} {κ : E} {t : ι → K}
    (hL : LagrangeAt L κ s t) (ht : Function.Injective fun i ↦ S (t i)) (hN : 6 ≤ Fintype.card ι)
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
  -- the `c`-words' map `F` and the `e`-words' map `G`
  have hF : Function.Surjective (combo (K := K) (recipW (s ^ 2 + s) τ (gC t x))) := by
    apply recip_surjective hσ τ (gC t x)
    by_contra h
    exact hx h
  have hG : Function.Surjective (combo (K := K) (recipW (s ^ 2 + s) τ ![fun _ : ι ↦ (1 : K)])) := by
    apply recip_surjective hσ τ
    intro ℓ hℓ
    funext k
    fin_cases k
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul] at hℓ
    have := coeffs_eq_zero (ℓ 0) τ ht (by omega) fun i ↦ by rw [← q3_eq_sum]; exact hℓ i
    simpa using this
  -- the four components in terms of `F`, `G`
  set F := combo (K := K) (recipW (s ^ 2 + s) τ (gC t x))
  set G := combo (K := K) (recipW (s ^ 2 + s) τ ![fun _ : ι ↦ (1 : K)])
  let H : (ι → K) → E := fun c ↦ ∑ i, algebraMap K E (c i) * (1 + algebraMap K E (x i)) * κ *
    (s + algebraMap K E (t i)) * (s ^ 2 + s + algebraMap K E (τ i))⁻¹
  have hc1 : ∀ c e, (lin L s t x (c, e)).1 = κ * (s * F c 0 + F c 1) := by
    intro c e
    simp only [lin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, F, combo_apply, recipW, gC, Matrix.cons_val_zero,
      Matrix.cons_val_one, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hw i).2.1]
    simp only [div_eq_mul_inv, map_one, τ]
    ring
  have hc2 : ∀ c e, (lin L s t x (c, e)).2.1 = κ * ((s + 1) * F c 0 + F c 1) := by
    intro c e
    simp only [lin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, F, combo_apply, recipW, gC, Matrix.cons_val_zero,
      Matrix.cons_val_one, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hw i).2.2.2]
    simp only [div_eq_mul_inv, map_one, τ]
    ring
  have hc3 : ∀ c e, (lin L s t x (c, e)).2.2.1 = κ * G e 0 + H c := by
    intro c e
    simp only [lin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, G, H, combo_apply, recipW, Matrix.cons_val_zero,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hw i).1, (hw i).2.1]
    simp only [div_eq_mul_inv, map_one, map_add, map_mul, τ]
    linear_combination (algebraMap K E (e i) * κ * (s + algebraMap K E (t i)) *
      (s ^ 2 + s + algebraMap K E (S (t i)))⁻¹) * h2E
  have hc34 : ∀ c e, (lin L s t x (c, e)).2.2.1 + (lin L s t x (c, e)).2.2.2 = κ * (F c 0 + F c 2) := by
    intro c e
    simp only [lin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, F, combo_apply, recipW, gC, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hw i).1, (hw i).2.1, (hw i).2.2.1, (hw i).2.2.2]
    simp only [div_eq_mul_inv, map_one, map_add, map_mul, τ]
    linear_combination (κ * (s ^ 2 + s + algebraMap K E (S (t i)))⁻¹ *
      (algebraMap K E (e i) * (2 * s + 2 * algebraMap K E (t i) + 1) +
        (algebraMap K E (c i) + algebraMap K E (x i) * algebraMap K E (c i)) *
          (s + algebraMap K E (t i)))) * h2E
  -- solve
  rintro ⟨r1, r2, r3, r4⟩
  have hκi : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ
  obtain ⟨c, hcF⟩ := hF ![(r1 + r2) * κ⁻¹, r1 * κ⁻¹ + s * ((r1 + r2) * κ⁻¹),
    (r3 + r4) * κ⁻¹ + (r1 + r2) * κ⁻¹]
  obtain ⟨e, heG⟩ := hG ![(r3 + H c) * κ⁻¹]
  have hF0 : F c 0 = (r1 + r2) * κ⁻¹ := by rw [hcF]; rfl
  have hF1 : F c 1 = r1 * κ⁻¹ + s * ((r1 + r2) * κ⁻¹) := by rw [hcF]; rfl
  have hF2 : F c 2 = (r3 + r4) * κ⁻¹ + (r1 + r2) * κ⁻¹ := by rw [hcF]; rfl
  have hG0 : G e 0 = (r3 + H c) * κ⁻¹ := by rw [heG]; rfl
  refine ⟨(c, e), ?_⟩
  have e1 : (lin L s t x (c, e)).1 = r1 := by
    rw [hc1, hF0, hF1]
    linear_combination (r1 + 2 * s * (r1 + r2)) * hκi + (s * (r1 + r2)) * h2E
  have e2 : (lin L s t x (c, e)).2.1 = r2 := by
    rw [hc2, hF0, hF1]
    linear_combination (2 * s * (r1 + r2) + 2 * r1 + r2) * hκi + (s * (r1 + r2) + r1) * h2E
  have e3 : (lin L s t x (c, e)).2.2.1 = r3 := by
    rw [hc3, hG0]
    linear_combination (r3 + H c) * hκi + H c * h2E
  have e4 : (lin L s t x (c, e)).2.2.2 = r4 := by
    have := hc34 c e
    rw [e3, hF0, hF2] at this
    linear_combination this + (2 * (r1 + r2) + r3 + r4) * hκi + (r1 + r2) * h2E
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))

/-- **Given `x ∉ Bad t`, `(X, C, Y, V)` is exactly uniform on `E⁴`** over uniform `c`- and `e`-words. -/
theorem revealed5_uniform {s : E} (hs : s ∉ Set.range (algebraMap K E)) {L : K → E → E} {κ : E}
    {t : ι → K} (hL : LagrangeAt L κ s t) (ht : Function.Injective fun i ↦ S (t i))
    (hN : 6 ≤ Fintype.card ι) {x : ι → K} (hx : x ∉ Bad t) (w : E × E × E × E) :
    PMF.map (fun ce : (ι → K) × (ι → K) ↦ revealed5 L s t w x ce.1 ce.2) (PMF.uniformOfFintype _) =
      PMF.uniformOfFintype (E × E × E × E) := by
  classical
  apply map_uniform_of_card_fiber _ (Finset.univ.filter fun ce ↦ lin L s t x ce = 0).card
  intro r
  rw [← card_fiber_affine (lin L s t x) (lin_surjective hs hL ht hN hx)
    (w.1 + ∑ i, algebraMap K E (x i) * L (t i) s, w.2.1 + ∑ i, algebraMap K E (x i) * L (t i) (s + 1),
      w.2.2.1, w.2.2.2) r]
  congr 1
  exact Finset.filter_congr fun ce _ ↦ by rw [revealed5_eq]

open scoped ENNReal in
/-- **`revealedUniform5`** (`V5Z_HIDING.md`'s theorem). For `N ≥ 6` padding rows with distinct `S(t_i)`, the bad
set of `x`-words has probability at most `|K|^11/|K|^N`, and off it, for every `s ∉ K`, every interpolation
weights at `s, s + 1` of the Lagrange shape and every witness (`w`), the revealed `(X, C, Y, V)` is exactly uniform
on `E⁴` over the padding rows' `c`- and `e`-words. -/
theorem revealedUniform5 (t : ι → K) (ht : Function.Injective fun i ↦ S (t i)) (hN : 6 ≤ Fintype.card ι) :
    (PMF.uniformOfFintype (ι → K)).toOuterMeasure (Bad t) ≤
        (Fintype.card K : ℝ≥0∞) ^ 11 / (Fintype.card K : ℝ≥0∞) ^ Fintype.card ι ∧
      ∀ s : E, s ∉ Set.range (algebraMap K E) → ∀ (L : K → E → E) (κ : E), LagrangeAt L κ s t →
        ∀ x ∉ Bad t, ∀ w : E × E × E × E,
          PMF.map (fun ce : (ι → K) × (ι → K) ↦ revealed5 L s t w x ce.1 ce.2) (PMF.uniformOfFintype _) =
            PMF.uniformOfFintype (E × E × E × E) := by
  have : CharP K 2 := charP_K E
  exact ⟨prob_bad_le t ht hN, fun s hs L κ hL x hx w ↦ revealed5_uniform hs hL ht hN hx w⟩

end Zk5Reveal
