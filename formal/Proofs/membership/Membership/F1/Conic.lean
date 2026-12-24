-- Ported from b928045d:formal/legacy/Kc5/Kc5/Conic.lean: leanVM module style, namespaces `V5zCore.Kc5`, `Kc5` as `Membership.F1`, declarations unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5c, `docs/night/mgas.md` §2): the conic witness claim's binding.
module

public import Membership.F1.Protocol

@[expose] public section

/-!
# The conic witness claim binds `(X, C, V + Y)` (v5c)

`wRead c₀ c₂₃ s x` reads `x = (ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1))` through the rank-one point `(1 + c₂₃, c₂₃) ⊗ (1 + c₀, c₀)`.
On the conic `c₂₃ = t`, `c₀ = (t + s)/(1 + t + s)` it reads `x` through `(x₀, x₁ + x₂, x₃) = (X, V + Y, C)` alone:
`(1 + t + s) · wRead = (1 + t²) x₀ + t² x₃ + (t + t²)(x₁ + x₂)` (`wRead_conic`, characteristic 2), the three
coefficients being independent quadratics in `t`, so a wrong triple passes for at most two `t` (`card_conic_le`).
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.F1

variable {E : Type*} [Field E] [CharP E 2]

/-- `wRead` expanded (as `Kc5.wRead_eq` of `Rounds`, which this file does not import). -/
private theorem wRead_eq' (c0 c23 s : E) (x : Fin 4 → E) :
    wRead c0 c23 s x =
      ((x 0 + s * (x 0 + x 1)) + c0 * ((x 0 + s * (x 0 + x 1)) + (x 0 + x 1))) +
        c23 * (((x 0 + s * (x 0 + x 1)) + c0 * ((x 0 + s * (x 0 + x 1)) + (x 0 + x 1))) +
          ((x 2 + s * (x 2 + x 3)) + c0 * ((x 2 + s * (x 2 + x 3)) + (x 2 + x 3)))) := by
  simp only [wRead, Fin.sum_univ_four, rankOne, partials, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **The conic's reading**: `(1 + t + s) · wRead = (1 + t²) x₀ + t² x₃ + (t + t²)(x₁ + x₂)`. -/
theorem wRead_conic (t s : E) (h : 1 + t + s ≠ 0) (x : Fin 4 → E) :
    (1 + t + s) * wRead (conicC0 t s) t s x =
      (1 + t ^ 2) * x 0 + t ^ 2 * x 3 + (t + t ^ 2) * (x 1 + x 2) := by
  rw [wRead_eq', conicC0]
  field_simp
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination (t * x 0 + t * x 1 + t * x 2 + t ^ 2 * x 0 + t * x 3 + t ^ 2 * x 1 + t ^ 2 * x 2 + (3*t*s*x 0 + 2*t*s*x 1 + 2*t*s*x 2 + t*s*x 3 + t*s^2*(x 0+x 1+x 2+x 3) + t*x 0 - t*x 1 - t*x 2 - t*x 3 + t^2*s*(x 0+x 1+x 2+x 3) - t^2*x 1 + 2*s*x 0 + s*x 1 + s^2*x 0 + s^2*x 1)) * h2

open Classical in
/-- **At most two `t` pass with a wrong triple**: if `(x₀, x₁ + x₂, x₃) ≠ (y₀, y₁ + y₂, y₃)`, at most two values
`t` (with `1 + t + s ≠ 0`) make the witness claim read `x` and `y` alike. -/
theorem card_conic_le [Fintype E] (s : E) (x y : Fin 4 → E)
    (hxy : x 0 ≠ y 0 ∨ x 1 + x 2 ≠ y 1 + y 2 ∨ x 3 ≠ y 3) :
    (univ.filter fun t : E => 1 + t + s ≠ 0 ∧
      wRead (conicC0 t s) t s x = wRead (conicC0 t s) t s y).card ≤ 2 := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  set a : E := x 0 - y 0 with ha
  set b : E := (x 1 + x 2) - (y 1 + y 2) with hb
  set c : E := x 3 - y 3 with hc
  let p : E[X] := C (a + b + c) * X ^ 2 + C b * X + C a
  have hp : p ≠ 0 := by
    intro h0
    have h2c := congrArg (fun q => q.coeff 2) h0
    have h1c := congrArg (fun q => q.coeff 1) h0
    have h0c := congrArg (fun q => q.coeff 0) h0
    simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h2c h1c h0c
    norm_num at h2c h1c h0c
    rcases hxy with h | h | h
    · exact h (sub_eq_zero.mp h0c)
    · exact h (sub_eq_zero.mp h1c)
    · exact h (sub_eq_zero.mp (by linear_combination h2c - h1c - h0c))
  refine (card_le_card fun t ht => ?_).trans ((Multiset.toFinset_card_le p.roots).trans
    ((card_roots' p).trans (natDegree_quadratic_le)))
  simp only [mem_filter, mem_univ, true_and] at ht
  obtain ⟨h, he⟩ := ht
  have e1 := wRead_conic t s h x
  have e2 := wRead_conic t s h y
  rw [Multiset.mem_toFinset, mem_roots hp, IsRoot, eval_add, eval_add, eval_mul, eval_mul, eval_C, eval_C,
    eval_C, eval_pow, eval_X]
  rw [he] at e1
  linear_combination e1 - e2 + (t ^ 2 * (a + b + c) + t * b + a) * h2

end Membership.F1

/-- info: 'Membership.F1.wRead_conic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.F1.wRead_conic

/-- info: 'Membership.F1.card_conic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.F1.card_conic_le

end
