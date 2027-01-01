-- New here: the prover's Lagrange weights of the skip are the Lagrange basis at the point.
module

public import Pi1.Complete.Core.Flock.Algebra

/-!
# The skip's Lagrange weights

`Spec.Pi1.FlockProver.lagrange 8 z` (the prover's weights of the nodes `φ(0) … φ(7)` at `z`) is the Lagrange basis
over those nodes at `z` (`lagrange_eval`), the code's `lagrangeWeights 8 z` (`lagrange_getD`); the nodes are distinct
(`KeccakVmProofs.UniStatement.phi_injOn`); on a node in `K` the weights lie in `K` (`Skip/InK.lean`'s `inK_lagrange`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Flock.Skip

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.FlockProver Finset Polynomial

/-- A product over `List.range` as a `Finset` product. -/
theorem list_prod_map_range (f : Nat → E) : ∀ n : Nat, ((List.range n).map f).prod = ∏ j ∈ range n, f j
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, list_prod_map_range f n, Finset.prod_range_succ]
    simp

/-- A sum over `List.range` as a `Finset` sum. -/
theorem list_sum_map_range {α : Type} [AddCommMonoid α] (f : Nat → α) : ∀ n : Nat, ((List.range n).map f).sum =
    ∑ j ∈ range n, f j
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_map_range f n, Finset.sum_range_succ]
    simp

/-- An entry of `Array.ofFn` read with `!`. -/
theorem ofFn_getElem! {α : Type} [Inhabited α] {n : Nat} (f : Fin n → α) {i : Nat} (hi : i < n) :
    (Array.ofFn f)[i]! = f ⟨i, hi⟩ := by
  rw [getElem!_pos (Array.ofFn f) i (by simpa using hi), Array.getElem_ofFn]

/-- The prover's Lagrange weight `s` as a product: the window denominator times `Π_(j ≠ s) (p + φ(j))`. -/
theorem lagrange_getD (count : Nat) (p : E) {s : Nat} (hs : s < count) :
    (lagrange count p).getD s 0 =
      windowDenominator count * ∏ j ∈ (range count).erase s, (p + Spec.Pi1.phi j) := by
  rw [lagrange, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hs, ↓reduceDIte, Option.getD_some]
  have hfold : ∀ (l : List Nat) (a : E),
      l.foldl (fun acc j ↦ if j = s then acc else acc * (p + Spec.Pi1.phi j)) a =
        a * (l.map fun j ↦ if j = s then 1 else p + Spec.Pi1.phi j).prod := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x l ih =>
      intro a
      simp only [List.foldl_cons, ih, List.map_cons, List.prod_cons]
      split <;> ring
  rw [hfold]
  congr 1
  rw [list_prod_map_range]
  rw [← Finset.mul_prod_erase (range count) _ (Finset.mem_range.mpr hs)]
  simp only [↓reduceIte, one_mul]
  exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]

/-- The prover's weight `s` at `z` is the Lagrange basis over `φ(0) … φ(7)` at `z`, written out. -/
theorem lagrange_prod (z : E) {s : Nat} (hs : s < 8) :
    (lagrange 8 z).getD s 0 =
      ∏ j ∈ (range 8).erase s, (Spec.Pi1.phi s - Spec.Pi1.phi j)⁻¹ * (z - Spec.Pi1.phi j) := by
  rw [lagrange_getD 8 z hs, show (8 : Nat) = 2 ^ 3 from rfl,
    show Spec.Pi1.windowDenominator (2 ^ 3) = KeccakVmProofs.UniStatement.Flock.windowDenominator (2 ^ 3) from rfl,
    KeccakVmProofs.UniStatement.windowDenominator_eq (n := 3) hs, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  simp only [KeccakVmProofs.UniStatement.sub_eq_add_E]
  rfl

/-- The nodes `φ(0) … φ(7)` indexed by `Fin 8`. -/
def node8 (q : Fin 8) : E := Spec.Pi1.phi q

/-- **The prover's weights are the Lagrange basis at the point.** -/
theorem lagrange_eval (z : E) (s : Fin 8) :
    (lagrange 8 z).getD s 0 = (Lagrange.basis univ node8 s).eval z := by
  rw [lagrange_prod z s.isLt]
  have h := Pi1.Flock.Uni.tx_basis_eval (Equiv.refl (Fin 8)) (fun n ↦ Spec.Pi1.phi n) s z
  simp only [Equiv.refl_apply] at h
  exact h.symm

end Pi1.Complete.Core.Flock.Skip

end
