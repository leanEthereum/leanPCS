-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F1.Protocol
public import Base.Ntt.Basis

@[expose] public section

/-!
# The identity on `T'`, and the sum by the layout

* **`hSum` over `E`** (`sum_T'_eval_eq_zero`): `Params.hSum` is over `K[X]`; by coordinates (`Σ_{T'} y^i = 0` for
  `i ≤ n' − 2`), a polynomial over `E` of degree `≤ n' − 2` sums to zero on `T'` too.
* **The sum by the layout** (`consistent_sum`, `docs/membership.md` §3): if `I ≡ 0` and `D_u D_v(0) ≠ 0`, then
  `P(0) = 0`, so `B₀(0) = 0`, `h := P / y = B₀ / y + Z' B₁` with `B₀ / y` of degree `≤ n' − 2`: `Σ_{T'} h = 0`, and
  dividing by `y`, `Z' q = h D_u D_v + rest` as polynomials.
* **The identity on `T'`** (`identityOnT'_of`): there it is `Half.lean`'s `IdentityOnT'` with `κ = (Z'/Z_{P'})(ũ + v)`
  and `z = Z_{R'+1} G` (`rest_eval_pos`: `D_u, D_v, S_u, S_v` at position `y_r + j` are `Dc, Sc` of the cells
  there).
* **The errors** (`errOf_row`, `errOf_pin`): row `r`'s is `Z_{R'+1}(y_r) · gate`, `Z_{R'+1}(y_r) ≠ 0`; pin `k`'s is
  `κ_k (w + stmt k)`, `κ_k = (Z'/Z_{P'})(y_k + 1) ≠ 0`; `z` vanishes on `R' + 1` and `κ` on `R'` and on the rows'
  `C` positions but the pins' (`hz_of`, `hk0_of`, `hk1_of`). So every error zero and the copies give the relation
  (`sat_of_errOf`).
-/

open Finset Polynomial

namespace Membership.F1

open Base.Ntt

open Membership.F1 (Wiring Cell Term Params label pinCount)
open Chi (gate)

variable {K E : Type*} [Field K] [DecidableEq K]

/-! ### The half domain's geometry -/

theorem label_uCell (P : Params K) (r : P.R') (j : Fin 2) : P.ℓ (uCell P r j) = pos P r j := by
  fin_cases j <;> simp [uCell, pos, Params.ℓ, label]

/-- The `ṽ`-cell the slot at `y_r + j` pairs: `C` is labelled `y_r + 1 + γ`, `Y` is labelled
`y_r + γ = (y_r + 1) + 1 + γ` (characteristic 2). -/
theorem label_vCell [CharP K 2] (P : Params K) (r : P.R') (j : Fin 2) : P.ℓ (vCell P r j) = pos P r j + (P.γ + 1) := by
  have h2 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  fin_cases j
  · simp [vCell, pos, Params.ℓ, label]; ring
  · simp [vCell, pos, Params.ℓ, label]
    linear_combination (-1 : K) * h2

/-- A row's point is no row's point plus one. -/
theorem row_ne_succ (P : Params K) (r r' : P.R') : r.1 ≠ r'.1 + 1 := fun h => by
  have : P.ℓ (r, 0) = P.ℓ (r', 3) := by rw [label_X, label_V]; exact h
  have := congrArg Prod.snd (P.hLabel this)
  simp at this

theorem pos_mem (P : Params K) (r : P.R') (j : Fin 2) : pos P r j ∈ P.T' := by
  unfold Params.T' pos
  split_ifs
  · rw [add_zero]; exact mem_union_left _ r.2
  · exact mem_union_right _ (mem_image.mpr ⟨r.1, r.2, rfl⟩)

theorem succ_mem (P : Params K) (r : P.R') : r.1 + 1 ∈ P.T' := by
  have := pos_mem P r 1
  simpa [pos] using this

theorem row_mem (P : Params K) (r : P.R') : r.1 ∈ P.T' := by
  have := pos_mem P r 0
  simpa [pos] using this

/-- `n' = 2 |R'|`. -/
theorem card_T' [CharP K 2] (P : Params K) : P.T'.card = 2 * P.R'.card := by
  rw [card_eq_sum_ones, sum_T' P (fun _ => 1)]
  simp [mul_comm]

/-- Eight anchor rows: at least eight rows. -/
theorem eight_le_card_R' [CharP K 2] (P : Params K) : 8 ≤ P.R'.card := by
  have h := Fintype.card_le_of_embedding P.wiring.pins
  rw [Fintype.card_fin, Fintype.card_coe] at h
  exact h

/-- The `ũ` cell at position `y_r + j` holds `u` there. -/
theorem cells_uCell [CharP K 2] (P : Params K) (g : WMsg K) (r : P.R') (j : Fin 2) :
    cells P g (uCell P r j) = g.u.eval (pos P r j) := by
  fin_cases j <;> simp [cells, uCell, pos]

/-- The `ṽ` cell at position `y_r + j` holds `v` at the position plus `1`. -/
theorem cells_vCell [CharP K 2] (P : Params K) (g : WMsg K) (r : P.R') (j : Fin 2) :
    cells P g (vCell P r j) = g.v.eval (pos P r j + 1) := by
  have h2 : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
  fin_cases j
  · simp [cells, vCell, pos]
  · simp [cells, vCell, pos, add_assoc, h2]

/-! ### `hSum` over `E` -/

variable [Field E] [Algebra K E] in
/-- **`hSum` over `E`**, by coordinates: a polynomial over `E` of degree `≤ n' − 2` sums to zero on `T'`. -/
theorem sum_T'_eval_eq_zero (P : Params K) (p : E[X]) (hp : p.natDegree + 2 ≤ 2 * P.R'.card) :
    ∑ y ∈ P.T', p.eval (algebraMap K E y) = 0 := by
  simp_rw [eval_eq_sum_range (p := p)]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h := P.hSum (X ^ i) (by rw [natDegree_X_pow]; omega)
  simp only [eval_pow, eval_X] at h
  rw [← mul_sum]
  simp_rw [← map_pow]
  rw [← map_sum]
  unfold Params.T'
  rw [h, map_zero, mul_zero]

/-- `vT'` vanishes on `T'`. -/
theorem vT'_eval_eq_zero [CharP K 2] (P : Params K) {y : K} (hy : y ∈ P.T') : (vT' P).eval y = 0 := by
  rw [vT', eval_prod]
  exact prod_eq_zero hy (by simp)

/-! ### `D_u, D_v, S_u, S_v` on `T'` -/

section
variable [CharP K 2] [Field E] [Algebra K E]
variable {P : Params K}

omit [CharP K 2] [Field E] [Algebra K E] in
/-- `D_u` at position `y_r + j` is `Dc` of the `ũ` cell there. -/
theorem Du_eval_pos [CharP K 2] [Field E] [Algebra K E] {P : Params K} (I : Index P) (α : E) (r : P.R') (j : Fin 2) :
    (DuPoly I α).eval (algebraMap K E (pos P r j)) = Dc P α (uCell P r j) := by
  rw [Dc, label_uCell, ← I.hu r j]
  simp only [DuPoly, eval_mul, eval_add, eval_C, eval_X, mapE, mapE_eval]

/-- `D_v` at position `y_r + j` is `Dc` of the `ṽ` cell there. -/
theorem Dv_eval_pos (I : Index P) (α : E) (r : P.R') (j : Fin 2) :
    (DvPoly I α).eval (algebraMap K E (pos P r j)) = Dc P α (vCell P r j) := by
  rw [Dc, label_vCell, ← I.hv r j]
  simp only [DvPoly, eval_mul, eval_add, eval_C, eval_X, mapE, mapE_eval, map_add, add_assoc]

omit [CharP K 2] [Field E] [Algebra K E] in
/-- `S_u` at position `y_r + j` is `Sc` of the `ũ` cell there. -/
theorem Su_eval_pos [CharP K 2] [Field E] [Algebra K E] {P : Params K} (I : Index P) (r : P.R') (j : Fin 2) :
    algebraMap K E ((SuPoly I).eval (pos P r j)) = Sc P (uCell P r j) := by
  rw [Sc, label_uCell, ← I.hu r j]
  simp [SuPoly]

/-- `S_v` at position `y_r + j` is `Sc` of the `ṽ` cell there. -/
theorem Sv_eval_pos (I : Index P) (r : P.R') (j : Fin 2) :
    algebraMap K E ((SvPoly I).eval (pos P r j)) = Sc P (vCell P r j) := by
  rw [Sc, label_vCell, ← I.hv r j]
  simp [SvPoly]

variable (Y3 : E)

/-- **`rest` at position `y_r + j`**, in `IdentityOnT'`'s terms. -/
theorem rest_eval_pos (I : Index P) (stmt : Params.Stmt K) (g : WMsg K) (α : E) (r : P.R') (j : Fin 2) :
    (restPoly Y3 I stmt g α).eval (algebraMap K E (pos P r j)) =
      algebraMap K E (cells P g (uCell P r j)) * Sc P (uCell P r j) * Dc P α (vCell P r j) +
        algebraMap K E (cells P g (vCell P r j)) * Sc P (vCell P r j) * Dc P α (uCell P r j) +
          Y3 * (algebraMap K E ((kapPoly P stmt g).eval (pos P r j)) * Dc P α (vCell P r j) +
            algebraMap K E ((zPoly P g).eval (pos P r j))) := by
  simp only [restPoly, eval_add, eval_mul, eval_C, mapE, mapE_eval, Du_eval_pos, Dv_eval_pos, map_mul,
    Su_eval_pos, Sv_eval_pos, cells_uCell, cells_vCell, eval_comp, eval_X, eval_one]

/-! ### The sum by the layout -/

/-- **The identity on `T'`**: dividing the identity by `y` gives `Half.lean`'s `IdentityOnT'`, `h` the quotient
`P / y`, `κ = (Z'/Z_{P'})(ũ + v)`, `z = Z_{R'+1} G`. -/
theorem identityOnT'_of [CharP E 2] (I : Index P) (stmt : Params.Stmt K) (g : WMsg K) (R : TMsg E) (α : E)
    (hp : E[X])
    (hdiv : mapE (vT' P) * qPoly P R = hp * (DuPoly I α * DvPoly I α) + restPoly Y3 I stmt g α) :
    IdentityOnT' P (cells P g) (fun y => (kapPoly P stmt g).eval y) (fun y => (zPoly P g).eval y) α Y3
      (fun y => hp.eval (algebraMap K E y)) := by
  intro r j
  have e := congrArg (eval (algebraMap K E (pos P r j))) hdiv
  simp only [eval_mul, eval_add, mapE, mapE_eval, vT'_eval_eq_zero P (pos_mem P r j), map_zero,
    zero_mul, Du_eval_pos, Dv_eval_pos] at e
  rw [rest_eval_pos] at e
  exact CharTwo.add_eq_zero.mp e.symm

/-- **The sum, by the layout** (`docs/membership.md` §3): a consistent second message whose `B₀` is below `n'`, at an
`α` with `D_u D_v(0) ≠ 0`: `P = y h`, the identity divided by `y`, and `Σ_{T'} h = 0`. -/
theorem consistent_sum [CharP E 2] (I : Index P) (stmt : Params.Stmt K) (g : WMsg K) (R : TMsg E)
    (hB : R.B₀.natDegree < P.T'.card) (α : E) (h : Consistent Y3 I stmt g R α)
    (h0 : (DuPoly I α * DvPoly I α).eval 0 ≠ 0) :
    ∃ hp : E[X], xhPoly P R = X * hp ∧
      mapE (vT' P) * qPoly P R = hp * (DuPoly I α * DvPoly I α) + restPoly Y3 I stmt g α ∧
      ∑ y ∈ P.T', hp.eval (algebraMap K E y) = 0 := by
  unfold Consistent identity at h
  rw [eval_mul] at h0
  -- At `y = 0`: `D_u D_v(0) P(0) = 0`, so `B₀(0) = 0`.
  have e0 := congrArg (eval 0) h
  simp only [eval_add, eval_mul, eval_X, zero_mul, zero_add, add_zero, eval_zero] at e0
  have hP0 : (xhPoly P R).eval 0 = 0 := (mul_eq_zero.mp e0).resolve_left h0
  have hB0 : R.B₀.eval 0 = 0 := by
    simp only [xhPoly, zeta, eval_add, eval_mul, eval_X, mul_zero, zero_mul, add_zero] at hP0
    exact hP0
  obtain ⟨b, hb⟩ : X ∣ R.B₀ := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero]; exact hB0)
  refine ⟨b + mapE (vT' P) * R.B₁, by rw [xhPoly, zeta, hb]; ring, ?_, ?_⟩
  · -- Dividing by `y`.
    have hI : X * (mapE (vT' P) * qPoly P R + ((b + mapE (vT' P) * R.B₁) * (DuPoly I α * DvPoly I α) +
        restPoly Y3 I stmt g α)) = 0 := by
      rw [← h, xhPoly, zeta, hb]; ring
    exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hI).resolve_left X_ne_zero)
  · -- `b` has degree `≤ n' − 2`; `Z' B₁` vanishes on `T'`.
    have hsplit : ∀ y ∈ P.T', (b + mapE (vT' P) * R.B₁).eval (algebraMap K E y) = b.eval (algebraMap K E y) :=
      fun y hy => by
        rw [eval_add, eval_mul, mapE, mapE_eval, vT'_eval_eq_zero P hy, map_zero, zero_mul, add_zero]
    rw [sum_congr rfl hsplit]
    refine sum_T'_eval_eq_zero P b ?_
    have h11 := eight_le_card_R' P
    rw [card_T'] at hB
    by_cases hb0 : b = 0
    · rw [hb0, natDegree_zero]; omega
    · have : R.B₀.natDegree = b.natDegree + 1 := by
        rw [hb, natDegree_mul X_ne_zero hb0, natDegree_X]; ring
      omega

end

/-! ### The errors -/

/-- `Z_{R'+1}` vanishes on `R' + 1`. -/
theorem hz_of [CharP K 2] (P : Params K) (g : WMsg K) (r : P.R') : (zPoly P g).eval (r.1 + 1) = 0 := by
  rw [zPoly, eval_mul, vRows1, eval_prod, prod_eq_zero r.2 (by simp), zero_mul]

theorem not_mem_pinSet_row (P : Params K) (r : P.R') : r.1 ∉ pinSet P := fun h => by
  obtain ⟨k, -, hk⟩ := mem_image.mp h
  exact row_ne_succ P r (P.wiring.pins k) hk.symm

/-- `κ` vanishes on `R'`. -/
theorem hk0_of [CharP K 2] (P : Params K) (stmt : Params.Stmt K) (g : WMsg K) (r : P.R') :
    (kapPoly P stmt g).eval r.1 = 0 := by
  rw [kapPoly, eval_mul, cofPins, eval_prod,
    prod_eq_zero (mem_sdiff.mpr ⟨row_mem P r, not_mem_pinSet_row P r⟩) (by simp), zero_mul]

/-- `κ` vanishes at the `C` positions of the rows that are not anchors. -/
theorem hk1_of [CharP K 2] (P : Params K) (stmt : Params.Stmt K) (g : WMsg K) (r : P.R')
    (hr : ∀ k, P.wiring.pins k ≠ r) : (kapPoly P stmt g).eval (r.1 + 1) = 0 := by
  have hn : r.1 + 1 ∉ pinSet P := fun h => by
    obtain ⟨k, -, hk⟩ := mem_image.mp h
    exact hr k (Subtype.ext (add_right_cancel hk))
  rw [kapPoly, eval_mul, cofPins, eval_prod, prod_eq_zero (mem_sdiff.mpr ⟨succ_mem P r, hn⟩) (by simp),
    zero_mul]

theorem vRows1_eval_ne (P : Params K) (r : P.R') : (vRows1 P).eval r.1 ≠ 0 := by
  rw [vRows1, eval_prod, prod_ne_zero_iff]
  intro r' hr'
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr (row_ne_succ P r ⟨r', hr'⟩)

/-- The pins' positions are distinct. -/
theorem pinPos_injective [CharP K 2] (P : Params K) : Function.Injective (pinPos P) := fun _ _ h =>
  P.wiring.pins.injective (Subtype.ext (add_right_cancel h))

/-- The pin polynomial takes the statement's `k`-th value at pin `k`'s position. -/
theorem pinPoly_eval_pin [CharP K 2] (P : Params K) (stmt : Params.Stmt K) (k : Fin pinCount) :
    (pinPoly P stmt).eval (pinPos P k) = stmt k :=
  Lagrange.eval_interpolate_at_node _ (pinPos_injective P).injOn (mem_univ k)

/-- `κ_k = (Z'/Z_{P'})(y_k + 1) ≠ 0`. -/
theorem cofPins_eval_pin_ne (P : Params K) (k : Fin pinCount) : (cofPins P).eval (pinPos P k) ≠ 0 := by
  rw [cofPins, eval_prod, prod_ne_zero_iff]
  intro y hy
  rw [eval_sub, eval_X, eval_C]
  refine sub_ne_zero.mpr fun h => (mem_sdiff.mp hy).2 ?_
  rw [← h]
  exact mem_image.mpr ⟨k, mem_univ _, rfl⟩

/-- **Row `r`'s error** is `Z_{R'+1}(y_r)` times its gate. -/
theorem errOf_row [CharP K 2] (P : Params K) (stmt : Params.Stmt K) (g : WMsg K) (r : P.R') :
    errOf P (fun y => (kapPoly P stmt g).eval y) (fun y => (zPoly P g).eval y) (.inl r) =
      (vRows1 P).eval r.1 *
        gate (cells P g (r, 0)) (cells P g (r, 1)) (cells P g (r, 2)) (cells P g (r, 3)) := by
  simp only [errOf, zPoly, gPoly, eval_mul, eval_add, eval_comp, eval_X, eval_one, cells, gate]
  simp [-mul_eq_mul_left_iff]
  ring

/-- **Pin `k`'s error** is `κ_k (w + stmt k)`. -/
theorem errOf_pin [CharP K 2] (P : Params K) (stmt : Params.Stmt K) (g : WMsg K) (k : Fin pinCount) :
    errOf P (fun y => (kapPoly P stmt g).eval y) (fun y => (zPoly P g).eval y) (.inr k) =
      (cofPins P).eval (pinPos P k) * (cells P g (P.wiring.pinCell k) + stmt k) := by
  show (kapPoly P stmt g).eval (pinPos P k) = _
  rw [kapPoly, eval_mul, eval_add, pinPoly_eval_pin]
  simp [cells, Wiring.pinCell, pinPos]

/-- **No error and the copies give the relation.** -/
theorem sat_of_errOf [CharP K 2] (P : Params K) (stmt : Params.Stmt K) (g : WMsg K)
    (h : (∀ c, cells P g (P.wiring.σ c) = cells P g c) ∧
      ∀ t, errOf P (fun y => (kapPoly P stmt g).eval y) (fun y => (zPoly P g).eval y) t = 0) :
    P.Sat stmt (cells P g) := by
  refine ⟨fun r => ?_, h.1, fun k => ?_⟩
  · have e := h.2 (.inl r)
    rw [errOf_row] at e
    exact (mul_eq_zero.mp e).resolve_left (vRows1_eval_ne P r)
  · have e := h.2 (.inr k)
    rw [errOf_pin] at e
    exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (cofPins_eval_pin_ne P k))

end Membership.F1

end
