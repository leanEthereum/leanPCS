module

public import Spec.Pi2.Verifier
public import Common.FieldLaws
public import Mathlib.Algebra.BigOperators.Field

/-!
# The verifier's running fractions

`crates/leanvm/rec/src/pi2/verifier.rs` adds fractions without dividing: `N ← N d + D v`, `D ← D d` (`addFraction`),
`0 / 1` if empty (`fractionOf`). With nonzero denominators the result is the sum of the terms
(`fractionOf_foldl_addFraction`); the public side `c(α) = C_n / C_d` is `Σ_J F_J / (α + ω_(τ_J))` (`publicSide_div`).
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2

/-- **A fold of `addFraction` is the sum of its terms**, from a running fraction with a nonzero denominator. -/
theorem foldl_addFraction {ι : Type} (l : List ι) (v d : ι → E) (hd : ∀ x ∈ l, d x ≠ 0) (acc : Option (E × E))
    (hacc : (fractionOf acc).2 ≠ 0) :
    (fractionOf (l.foldl (fun acc x ↦ addFraction acc (v x) (d x)) acc)).2 ≠ 0 ∧
      (fractionOf (l.foldl (fun acc x ↦ addFraction acc (v x) (d x)) acc)).1 /
          (fractionOf (l.foldl (fun acc x ↦ addFraction acc (v x) (d x)) acc)).2 =
        (fractionOf acc).1 / (fractionOf acc).2 + (l.map fun x ↦ v x / d x).sum := by
  induction l generalizing acc with
  | nil => simp [hacc]
  | cons x l ih =>
    have hx := hd x (List.mem_cons_self ..)
    have hstep : (fractionOf (addFraction acc (v x) (d x))).2 ≠ 0 ∧
        (fractionOf (addFraction acc (v x) (d x))).1 / (fractionOf (addFraction acc (v x) (d x))).2 =
          (fractionOf acc).1 / (fractionOf acc).2 + v x / d x := by
      cases acc with
      | none => simp [addFraction, fractionOf, hx]
      | some p =>
        obtain ⟨a, b⟩ := p
        simp only [fractionOf, Option.getD_some] at hacc ⊢
        refine ⟨mul_ne_zero hacc hx, ?_⟩
        simp only [addFraction, Option.getD_some]
        exact (div_add_div _ _ hacc hx).symm
    obtain ⟨h1, h2⟩ := ih (fun y hy ↦ hd y (List.mem_cons_of_mem _ hy)) _ hstep.1
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, hstep.2, List.map_cons, List.sum_cons, add_assoc]

/-- **From nothing**: the fold of `addFraction` from `none` is the sum of its terms. -/
theorem fractionOf_foldl_addFraction {ι : Type} (l : List ι) (v d : ι → E) (hd : ∀ x ∈ l, d x ≠ 0) :
    (fractionOf (l.foldl (fun acc x ↦ addFraction acc (v x) (d x)) none)).2 ≠ 0 ∧
      (fractionOf (l.foldl (fun acc x ↦ addFraction acc (v x) (d x)) none)).1 /
          (fractionOf (l.foldl (fun acc x ↦ addFraction acc (v x) (d x)) none)).2 =
        (l.map fun x ↦ v x / d x).sum := by
  have := foldl_addFraction l v d hd none (by simp [fractionOf])
  simpa [fractionOf] using this

/-- **A fold of `addFraction`'s denominator is the product of the terms'** (from `none`, `0 / 1`). -/
theorem fractionOf_foldl_den {ι : Type} (l : List ι) (v d : ι → E) (acc : Option (E × E)) :
    (fractionOf (l.foldl (fun acc x ↦ addFraction acc (v x) (d x)) acc)).2 = (fractionOf acc).2 * (l.map d).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons _ l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, ← mul_assoc]
    congr 1
    cases acc with
    | none => simp [addFraction, fractionOf]
    | some p => obtain ⟨a, b⟩ := p; simp [addFraction, fractionOf]

/-- A nonzero product: every factor nonzero. -/
theorem ne_zero_of_prod_ne_zero {l : List E} (h : l.prod ≠ 0) : ∀ x ∈ l, x ≠ 0 :=
  fun _ hx h0 ↦ h (List.prod_eq_zero (h0 ▸ hx))

/-- **The public side is the sum of its terms** (`public_side`), every `α + ω_(τ_J)` nonzero. -/
theorem publicSide_div (spec : VerifierSpec) (scalars : Array E) (alpha : E) (gammas : Nat → E)
    (hd : ∀ j ∈ spec.portTerms, alpha + kE (point j.tag) ≠ 0) :
    (publicSide spec scalars alpha gammas).2 ≠ 0 ∧
      (publicSide spec scalars alpha gammas).1 / (publicSide spec scalars alpha gammas).2 =
        (spec.portTerms.map fun j ↦ j.value.eval (at! scalars) gammas / (alpha + kE (point j.tag))).sum :=
  fractionOf_foldl_addFraction spec.portTerms _ _ hd

/-- The public side's denominator: `Π_J (α + ω_(τ_J))`. -/
theorem publicSide_den (spec : VerifierSpec) (scalars : Array E) (alpha : E) (gammas : Nat → E) :
    (publicSide spec scalars alpha gammas).2 = (spec.portTerms.map fun j ↦ alpha + kE (point j.tag)).prod := by
  have := fractionOf_foldl_den spec.portTerms (fun j ↦ j.value.eval (at! scalars) gammas)
    (fun j ↦ alpha + kE (point j.tag)) none
  unfold publicSide
  simpa [fractionOf] using this

/-- info: 'Pi2.Piop.fractionOf_foldl_addFraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.fractionOf_foldl_addFraction

end Pi2.Piop

end
