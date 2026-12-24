module

public import Pi2.Piop.Quotient
-- `StateT.failure` is not exposed: its unfolding gives `failure_bind`.
import all Init.Control.State
import Mathlib.Tactic.LinearCombination

/-!
# π2's tails after `t`: failures, the claim on `Q` as an optional value, `σ(t)` solved

`crates/leanvm/rec/src/pi2/verifier.rs`: the channel's failures as optional values (`liftOpt`, `failure_bind`), the
claim on `Q` (`quotient_claim`) as an optional value (`quotientOpt`: `none` iff `w_m Y₁ Y₂ B C_d c_h = 0`), the
algebra of solving a check affine in `σ(t)` (`solved_eq_iff`), and `num1_eq`: with `Θ = X v_0 + Y A(v)`, the
numerator `w_m c_h C_n B + Θ` of the block fold's claim on `Q` is D8t's.
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters LeanVM.Semantics Spec.Pi2

/-! ## The channel's failures -/

/-- An optional value in the channel's monad: `none` rejects. -/
def liftOpt {m : Type → Type} [Monad m] {α : Type} : Option α → ChanM m α
  | none => failure
  | some a => pure a

/-- A failure bound to anything fails. -/
theorem failure_bind {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → ChanM m β) :
    ((failure : ChanM m α) >>= f) = failure := by
  funext s
  show (StateT.bind failure f) s = (failure : OptionT m (β × Chan))
  simp only [StateT.bind]
  show (failure : OptionT m (α × Chan)) >>= _ = (failure : OptionT m (β × Chan))
  apply OptionT.ext
  simp [OptionT.run_failure]

/-- Mapping after `liftOpt` is `liftOpt` of the mapped option. -/
theorem liftOpt_bind_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (o : Option α)
    (g : α → β) : (liftOpt o >>= fun a ↦ (pure (g a) : ChanM m β)) = liftOpt (o.map g) := by
  cases o
  · exact failure_bind _
  · exact pure_bind _ _

/-! ## The claim on `Q`, pure -/

/-- **`quotient_claim` as an optional value** (`Pi2.Piop.Quotient`): `none` iff `w_m Y₁ Y₂ B C_d c_h = 0`. -/
def quotientOpt (w : Array E) (alpha t sigmaT den cDen : E) (num1 : E → E → E → E → E) : Option Claim :=
  if quotientAll w alpha t sigmaT den cDen = 0 then none else some (quotientPure w alpha t sigmaT den cDen num1)

/-- `quotientClaim` is `quotientOpt` lifted to the channel. -/
theorem quotientClaim_liftOpt {m : Type → Type} [Monad m] [LawfulMonad m] (w : Array E)
    (alpha t sigmaT den cDen : E) (num1 : E → E → E → E → E) :
    (quotientClaim w alpha t sigmaT den cDen num1 : ChanM m Claim) =
      liftOpt (quotientOpt w alpha t sigmaT den cDen num1) := by
  rw [quotientClaim_eq]
  unfold quotientOpt
  split <;> rfl

/-- The claim on `Q` requires its denominators nonzero: `w_m`, `B`, `C_d`. -/
theorem quotientOpt_ne_zero {w : Array E} {alpha t sigmaT den cDen : E} {num1 : E → E → E → E → E}
    {c : Claim} (h : quotientOpt w alpha t sigmaT den cDen num1 = some c) :
    at! w (w.size - 1) ≠ 0 ∧ den ≠ 0 ∧ cDen ≠ 0 := by
  unfold quotientOpt at h
  split at h
  · cases h
  · rename_i hall
    unfold quotientAll at hall
    refine ⟨fun h0 ↦ hall ?_, fun h0 ↦ hall ?_, fun h0 ↦ hall ?_⟩ <;> simp [h0]

/-- **The algebra of the solution** (characteristic two): with `solve = e t C B p ≠ 0`, the solved value is `σ` iff
the last round's check holds at `σ`. -/
theorem solved_eq_iff {F : Type} [Field F] [CharP F 2] (e t cD B p Y A last sigma : F)
    (hs : e * t * cD * B * p ≠ 0) :
    t + (last + e * Y * A) * (e * t * cD * B * p)⁻¹ = sigma ↔ last = e * (t * cD * B * (sigma + t) * p + Y * A) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have key : (last + e * Y * A) * (e * t * cD * B * p)⁻¹ = sigma + t ↔
      last + e * Y * A = (sigma + t) * (e * t * cD * B * p) := mul_inv_eq_iff_eq_mul₀ hs
  constructor
  · intro h
    have h' := key.mp (by linear_combination h - t * h2)
    linear_combination h' - (e * Y * A) * h2
  · intro h
    have h' := key.mpr (by linear_combination h + (e * Y * A) * h2)
    linear_combination h' + t * h2

/-- `w_m ≠ 0` forces `t ≠ 0`: `w_m(0) = S^m(0) = 0`. -/
theorem t_ne_zero_of_digits {t : E} {mm : ℕ} (h : at! (digits t mm) ((digits t mm).size - 1) ≠ 0) : t ≠ 0 := by
  rintro rfl
  apply h
  rw [digits_size, Nat.add_sub_cancel, at!, digits_getD _ _ le_rfl, QuotientSecurity.sq_iterate_zero]

/-- **`Θ = X v_0 + Y A` gives D8t's numerator**: `w_m c_h C_n B + Θ = w_m c_h C_n B + t C_d (B (v_0 a_S + v_0 a_T) +
w_m A a_T)` with `a_S = α + σ`, `a_T = α + t`, `X = t C_d B (σ + t)`, `Y = t C_d w_m (α + t)`. -/
theorem num1_eq {F : Type} [Field F] [CharP F 2] (z cH cNum den cDen t alpha sigma v0 A : F) :
    z * cH * cNum * den + (t * cDen * den * (sigma + t) * v0 + t * cDen * z * (alpha + t) * A) =
      z * cH * cNum * den + t * cDen * (den * (v0 * (alpha + sigma) + v0 * (alpha + t)) + z * A * (alpha + t)) := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  linear_combination (-(t * cDen * den * v0 * alpha)) * h2

/-- info: 'Pi2.Piop.solved_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.solved_eq_iff

/-- info: 'Pi2.Piop.num1_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.num1_eq

/-- info: 'Pi2.Piop.quotientClaim_liftOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.quotientClaim_liftOpt

end Pi2.Piop

end
