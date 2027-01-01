module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.CharP.Two

/-!
# Sums over a set with unit derivative weights

In characteristic 2 the polynomial `w = ∏_(y ∈ V) (X + y)` is the nodal polynomial of `V`. When `w' = 1` on `V`, each
Lagrange weight is `1`. The barycentric form of the interpolant then gives the pulls' sum (**`sum_div_add_eq`**), and
the top coefficient of the interpolant gives the pushes' sum (**`sum_eval_eq_coeff`**).
-/

@[expose] public section

namespace Middle.Proof

open Finset Polynomial

variable {F : Type} [Field F] [CharP F 2] [DecidableEq F]

omit [DecidableEq F] in
/-- In characteristic 2 the product of `X + C y` is the nodal polynomial of `V`. -/
theorem prod_X_add_C_eq_nodal (V : Finset F) : ∏ y ∈ V, (X + C y) = Lagrange.nodal V id := by
  simp only [Lagrange.nodal, id, CharTwo.sub_eq_add]

/-- When `w' = 1` on `V`, the product of `x - y` over the other points `y` of `V` is `1`. -/
theorem prod_erase_sub_eq_one (V : Finset F)
    (hw : ∀ x ∈ V, (derivative (∏ y ∈ V, (X + C y))).eval x = 1) {x : F} (hx : x ∈ V) :
    ∏ y ∈ V.erase x, (x - y) = 1 := by
  have h := Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hx
  rw [← prod_X_add_C_eq_nodal, id, hw x hx, Lagrange.eval_nodal] at h
  exact h.symm

omit [CharP F 2] [DecidableEq F] in
/-- A `natDegree` below `|V|` gives a `degree` below `|V|`. -/
theorem degree_lt_card {V : Finset F} {f : F[X]} (hf : f.natDegree < V.card) : f.degree < V.card :=
  degree_le_natDegree.trans_lt (by exact_mod_cast hf)

/-- **The pulls' sum.** For a set `V` whose vanishing polynomial `w` has derivative `1` on `V`, and `f` of degree
below `|V|`, `Σ_(x ∈ V) f(x) / (z + x) = f(z) / w(z)` at a point `z` outside `V`. -/
theorem sum_div_add_eq (V : Finset F) (f : F[X]) (hf : f.natDegree < V.card)
    (hw : ∀ x ∈ V, (derivative (∏ y ∈ V, (X + C y))).eval x = 1) {z : F} (hz : z ∉ V) :
    ∑ x ∈ V, f.eval x / (z + x) = f.eval z / (∏ y ∈ V, (X + C y)).eval z := by
  have hzV : ∀ x ∈ V, z ≠ id x := fun x hx h ↦ hz (h ▸ hx)
  have h := congrArg (eval z) (Lagrange.eq_interpolate (s := V) Function.injective_id.injOn (degree_lt_card hf))
  rw [Lagrange.eval_interpolate_not_at_node _ hzV] at h
  rw [prod_X_add_C_eq_nodal, h, mul_div_cancel_left₀ _ (Lagrange.eval_nodal_not_at_node hzV)]
  refine sum_congr rfl fun x hx ↦ ?_
  simp only [Lagrange.nodalWeight, prod_inv_distrib, id_eq]
  rw [prod_erase_sub_eq_one V hw hx, CharTwo.sub_eq_add, inv_one, one_mul, div_eq_inv_mul]

/-- **The pushes' sum.** Under the same conditions `Σ_(x ∈ V) f(x)` is the coefficient of `X^(|V| − 1)` of `f`. -/
theorem sum_eval_eq_coeff (V : Finset F) (f : F[X]) (hf : f.natDegree < V.card)
    (hw : ∀ x ∈ V, (derivative (∏ y ∈ V, (X + C y))).eval x = 1) :
    ∑ x ∈ V, f.eval x = f.coeff (V.card - 1) := by
  rw [Lagrange.coeff_eq_sum (v := id) Function.injective_id.injOn (degree_lt_card hf)]
  exact sum_congr rfl fun x hx ↦ by simp only [id_eq, prod_erase_sub_eq_one V hw hx, div_one]

end Middle.Proof

end
