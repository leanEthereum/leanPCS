module

public import Pi2.Piop.Basic

/-!
# π2's pushes at the row's cells

`crates/leanvm/rec/src/pi2/verifier.rs`: the pushes' fraction `A / B` at the row's cells `v` (`pushesAtCells`, `reduce`'s
accumulation over the groups with `at_t`'s group fractions), the sum plan's atoms (`planAtoms`, `SumPlan::new`'s
cells, products and pair sums) and the plan's exactness on the diagonal (`PlanDiag`, proved of the verifier's view in
`Pi2.Piop.SumPlan`).
-/

@[expose] public section

namespace Pi2.Piop

open Finset LeanVM.Parameters Spec.Pi2

/-- Past the end of an array, `at!` is `0`. -/
theorem at!_of_size_le {p : Array E} {j : ℕ} (h : p.size ≤ j) : at! p j = 0 := by
  simp [at!, Array.getD_eq_getD_getElem?, h]

/-- `at!` after a `push` reads the old entries, then `x`, then `0`. -/
theorem at!_push (arr : Array E) (x : E) (j : ℕ) :
    at! (arr.push x) j = if j < arr.size then at! arr j else if j = arr.size then x else 0 := by
  simp only [at!, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split
  · rename_i h; simp [h]
  · rename_i h
    split
    · rename_i h'; simp [h']
    · rename_i h'; simp [h']

/-- **The pushes' fraction at the cells `v`**, D8t-style (`reduce`'s accumulation over the groups, with `at_t`'s group
fractions): every group's formula on the cells relative to its role, plus `v_0`. -/
def pushesAtCells (spec : VerifierSpec) (at_ : AtT) (v : Array E) : E × E :=
  let acc := (spec.groups.zip at_.groups).zipIdx.foldl (fun acc ((g, (numerator, denominator)), _) ↦
    let value := g.formula.eval (fun c ↦ at! v (c ^^^ g.role)) at_.gammas + at! v 0
    addFraction acc (match numerator with | none => value | some n => n * value) denominator) none
  fractionOf (kappaShare spec (at! at_.zt 0) acc)

/-- The sum plan's atoms at `(p, q)` (`pushes_weighted`'s `atoms`). -/
def planAtoms (plan : SumPlan) (p q : Array E) : Array E :=
  plan.pairs.foldl (fun (atoms : Array E) (a, b) ↦ atoms.push (at! atoms a + at! atoms b))
    (plan.products.foldl (fun (atoms : Array E) (a, b) ↦ atoms.push (at! p a * at! q b)) p)

/-- **The sum plan is exact on the diagonal** (`SumPlan::new`'s contract, `planDiag_of`): every planned group's atoms,
at `p = q = v`, sum to its formula. -/
def PlanDiag (spec : VerifierSpec) (gammas : ℕ → E) : Prop :=
  ∀ plan, spec.sums = some plan → ∀ v : Array E, v.size = 2 ^ spec.logRow →
    ∀ gi (g : Group) constant set, spec.groups[gi]? = some g → plan.groups.getD gi none = some (constant, set) →
      set.foldl (fun acc a ↦ acc + at! (planAtoms plan v v) a) (kE constant) =
        g.formula.eval (fun c ↦ at! v (c ^^^ g.role)) gammas

/-- Folds with steps that agree on the list's members are equal. -/
theorem foldl_congr_mem {α β : Type} (f g : β → α → β) :
    ∀ (l : List α) (init : β), (∀ x ∈ l, ∀ acc, f acc x = g acc x) → l.foldl f init = l.foldl g init
  | [], _, _ => rfl
  | x :: l, init, h => by
    rw [List.foldl_cons, List.foldl_cons, h x (List.mem_cons_self ..) init]
    exact foldl_congr_mem f g l _ fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

end Pi2.Piop

end
