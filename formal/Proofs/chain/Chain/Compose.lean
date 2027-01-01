module

public import LeanPCS.Security.Middle

/-!
# Events on one probability tree

The chain's events split on one probability tree (`splitEvent`).
-/

open LeanPCS

@[expose] public section

namespace Chain

open Security Security.Middle

private theorem sum_le {α : Type} (xs : List α) (f g h : α → Rat)
    (le : ∀ x, f x ≤ g x + h x) :
    (xs.map f).sum ≤ (xs.map g).sum + (xs.map h).sum := by
  induction xs with
  | nil =>
    change (0 : Rat) ≤ 0 + 0
    rw [Rat.zero_add]
    exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have step := Rat.le_trans (Rat.add_le_add_right.mpr (le x)) (Rat.add_le_add_left.mpr ih)
    exact Rat.le_trans step (by
      rw [show (g x + h x) + ((xs.map g).sum + (xs.map h).sum) =
        (g x + (xs.map g).sum) + (h x + (xs.map h).sum) by ac_rfl]
      exact Rat.le_refl)

/-- An event that implies one of two events is at most as likely as both together. -/
theorem splitEvent {α : Type} (coins : Rpm.Coins α) (p s t : α → Prop)
    (cases : ∀ x, p x → s x ∨ t x) :
    Rpm.Pr coins p ≤ Rpm.Pr coins s + Rpm.Pr coins t := by
  classical
  induction coins with
  | pure x =>
    simp only [Rpm.Pr]
    by_cases hp : p x <;> by_cases hs : s x <;> by_cases ht : t x <;>
      simp only [hp, hs, ht, ite_false, ite_true] <;>
      first | exact False.elim ((cases x hp).elim hs ht) | simp | decide +kernel
  | query n k ih =>
    simp only [Rpm.Pr]
    have sum := sum_le (List.finRange (n + 1)) _ _ _ ih
    simp only [List.finRange, List.map_ofFn, Function.comp_def] at sum
    simp only [Rat.div_def, ← Rat.add_mul]
    apply Rat.mul_le_mul_of_nonneg_right sum
    apply Rat.le_of_lt
    apply Rat.inv_pos.mpr
    have pos := Rat.natCast_pos.mpr (Nat.succ_pos n)
    change (0 : Rat) < ((n + 1 : Nat) : Rat) at pos
    simpa only [Rat.natCast_add, Rat.natCast_ofNat] using pos

end Chain

end
