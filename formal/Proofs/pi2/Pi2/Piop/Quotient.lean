module

public import Pi2.Piop.Layout
public import Pi2.Piop.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The claim on `Q` as the verifier computes it

`crates/leanvm/rec/src/pi2/verifier.rs`'s `quotient_claim`: from `w_m = Z_V(t)`, `α + t`, `α + σ(t)`, `c_h`, the
pushes' denominator `B` and the public side's `C_d`, one inversion of `w_m Y₁ Y₂ B C_d c_h` (`quotientAll`, required
nonzero) gives the claim's point `(u, z₀, z₁, y₀, y₁)` and value (`quotientPure`; `quotientClaim_eq`: the channel's
`quotientClaim` fails iff that product is zero, and returns `quotientPure` otherwise).

`Q`'s slots are `H` at `(0, 0)`, `q`'s digits `A₀`, `A₁` at `(1, 0)`, `(0, 1)` and `G` at `(1, 1)` (`docs/recursion.md`
§6); the claim's value read through the slots at `(z₀, z₁)` (`SlotsValue`: `scale · (t/w_m) · ((1 + z₀)(1 + z₁) H +
z₀ (1 + z₁) A₀ + (1 + z₀) z₁ A₁ + z₀ z₁ G)`, the table's reading of the point, which the soundness proof gets from
`Q`'s layout) **is the claim on `Q` of the layout lemma** (`qClaim_of_value`): `QClaim` with `A = A₀ + w_m A₁`, given the
public side `c(α) = C_n / C_d` and the pushes `p(t) = v_0 + w_m A/B`, the identity's numerator `num₁` being
`w_m c_h C_n B + t C_d (B v_0 (α + σ(t)) + B v_0 (α + t) + w_m A (α + t))` (D8t's; the block fold's `w_m c_h C_n B + Θ` is
the same once `Θ = X v_0 + Y A`).
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2

/-! ## The pure arithmetic of `quotient_claim` -/

/-- The product `quotient_claim` inverts, `w_m Y₁ Y₂ B C_d c_h` (required nonzero). -/
def quotientAll (w : Array E) (alpha t sigmaT den cDen : E) : E :=
  let z := at! w (w.size - 1)
  let cH := (alpha + t) * (alpha + sigmaT)
  let tz := t * z
  let y1 := cH + tz
  let y2 := cH + tz * z
  z * y1 * y2 * den * cDen * cH

/-- **The claim `quotient_claim` returns** when the product is nonzero (its code without the check). -/
def quotientPure (w : Array E) (alpha t sigmaT den cDen : E) (num1 : E → E → E → E → E) : Claim :=
  let mm := w.size - 1
  let z := at! w mm
  let aT := alpha + t
  let aS := alpha + sigmaT
  let cH := aT * aS
  let tz := t * z
  let y1 := cH + tz
  let y2 := cH + tz * z
  let n1 := num1 z aT aS cH
  let p1 := z * y1
  let p2 := p1 * y2
  let p3 := p2 * den
  let p4 := p3 * cDen
  let all := p4 * cH
  let invAll := all⁻¹
  let invP4 := invAll * cH
  let invP3 := invP4 * cDen
  let invP2 := invP3 * den
  let invY2 := invP2 * p1
  let invP1 := invP2 * y2
  let invY1 := invP1 * z
  let invZ := invP1 * y1
  let wInvs := ((List.range mm).reverse.foldl (fun (acc : List E) l ↦ (1 + at! w l) * acc.headD 0 :: acc) [invZ])
  let ((ey0, ey1), scale) := extension
  let z0 := tz * invY1
  let z1 := tz * z * invY2
  let value := scale * t * cH * n1 * invP4
  let u := (List.range mm).map fun l ↦ 1 + wInvs.getD l 0 + wInvs.getD (l + 1) 0
  let (_, qv, _) := stackVars mm
  (padded (u ++ [z0, z1, ey0, ey1]) qv, value)

/-- **`quotient_claim` is its pure arithmetic behind one check.** -/
theorem quotientClaim_eq {m : Type → Type} [Monad m] [LawfulMonad m] (w : Array E) (alpha t sigmaT den cDen : E)
    (num1 : E → E → E → E → E) :
    (quotientClaim w alpha t sigmaT den cDen num1 : ChanM m Claim) =
      if quotientAll w alpha t sigmaT den cDen = 0 then failure
      else pure (quotientPure w alpha t sigmaT den cDen num1) := by
  unfold quotientClaim requireNonzero quotientAll quotientPure
  generalize extension = x
  obtain ⟨⟨a, b⟩, c⟩ := x
  generalize stackVars (w.size - 1) = sv
  obtain ⟨_, qv, _⟩ := sv
  dsimp only
  split <;> simp

/-- The scale of the extension's coordinates, `((1 + y)(1 + y²))⁻¹`. -/
def extScale : E := extension.2

/-- `t`'s top digit, `w_m = Z_V(t)`, as `quotient_claim` reads it. -/
def topDigit (w : Array E) : E := at! w (w.size - 1)

section Algebra

variable {w : Array E} {alpha t sigmaT den cDen : E} {num1 : E → E → E → E → E}

/-- **The claim's value in closed form**, the product nonzero: `scale · t · c_h · num₁ / (z Y₁ Y₂ B C_d)`, `z = w_m`,
`c_h = (α + t)(α + σ)`, `Y₁ = c_h + t z`, `Y₂ = c_h + t z²`. -/
theorem quotientPure_value (hall : quotientAll w alpha t sigmaT den cDen ≠ 0) :
    (quotientPure w alpha t sigmaT den cDen num1).2 =
      extScale * t * ((alpha + t) * (alpha + sigmaT)) *
          num1 (topDigit w) (alpha + t) (alpha + sigmaT) ((alpha + t) * (alpha + sigmaT)) /
        (topDigit w * ((alpha + t) * (alpha + sigmaT) + t * topDigit w) *
          ((alpha + t) * (alpha + sigmaT) + t * topDigit w * topDigit w) * den * cDen) := by
  unfold quotientAll at hall
  unfold quotientPure extScale topDigit
  generalize extension = x
  obtain ⟨⟨a, b⟩, c⟩ := x
  generalize stackVars (w.size - 1) = sv
  obtain ⟨_, qv, _⟩ := sv
  simp only at hall ⊢
  have hcH : (alpha + t) * (alpha + sigmaT) ≠ 0 := right_ne_zero_of_mul hall
  field_simp

end Algebra

/-! ## The claim on `Q` from the slots -/

/-- **The value of the claim on `Q` read through the slots** at `(z₀, z₁)`: `scale · (t/w_m) · ((1 + z₀)(1 + z₁) H +
z₀ (1 + z₁) A₀ + (1 + z₀) z₁ A₁ + z₀ z₁ G)`, the slots' values at `t`. -/
def SlotsValue (scale t Zt z0 z1 Ht A0t A1t Gt : E) : E :=
  scale * (t / Zt) * ((1 + z0) * (1 + z1) * Ht + z0 * (1 + z1) * A0t + (1 + z0) * z1 * A1t + z0 * z1 * Gt)

/-- **The verifier's value on `Q` read through the slots is the layout lemma's claim**: the value
`scale · t · c_h · num₁ / (Z Y₁ Y₂ B C_d)` equals the slots' reading at `(z₀, z₁)` iff `QClaim` holds, with
`c(α) = C_n / C_d`, `p = v_0 + Z · A/B` and D8t's `num₁` (every factor of the inversion nonzero). -/
theorem value_eq_slots_iff_qClaim {scale Zt t α σ' cNum cDen num den v0 Ht A0t A1t Gt : E} (hscale : scale ≠ 0)
    (ht : t ≠ 0) (hZ : Zt ≠ 0) (hden : den ≠ 0) (hcd : cDen ≠ 0)
    (hy1 : (α + t) * (α + σ') + t * Zt ≠ 0) (hy2 : (α + t) * (α + σ') + t * Zt * Zt ≠ 0) :
    scale * t * ((α + t) * (α + σ')) *
        (Zt * ((α + t) * (α + σ')) * cNum * den +
          t * cDen * (den * (v0 * (α + σ') + v0 * (α + t)) + Zt * num * (α + t))) /
        (Zt * ((α + t) * (α + σ') + t * Zt) * ((α + t) * (α + σ') + t * Zt * Zt) * den * cDen) =
      SlotsValue scale t Zt (t * Zt / ((α + t) * (α + σ') + t * Zt))
        (t * Zt * Zt / ((α + t) * (α + σ') + t * Zt * Zt)) Ht A0t A1t Gt ↔
    QClaim Zt t α σ' (cNum / cDen) v0 (v0 + Zt * (num / den)) Ht (A0t + Zt * A1t) Gt := by
  unfold SlotsValue QClaim
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  set cH := (α + t) * (α + σ') with hcH
  set y1 := cH + t * Zt with hy1d
  set y2 := cH + t * Zt * Zt with hy2d
  have e1 : 1 + t * Zt / y1 = cH / y1 := by
    rw [eq_div_iff hy1, add_mul, div_mul_cancel₀ _ hy1, one_mul, hy1d]
    linear_combination (t * Zt) * h2
  have e2 : 1 + t * Zt * Zt / y2 = cH / y2 := by
    rw [eq_div_iff hy2, add_mul, div_mul_cancel₀ _ hy2, one_mul, hy2d]
    linear_combination (t * Zt * Zt) * h2
  have hK : scale * t / (Zt * y1 * y2) ≠ 0 :=
    div_ne_zero (mul_ne_zero hscale ht) (mul_ne_zero (mul_ne_zero hZ hy1) hy2)
  have k1 : scale * t * cH * (Zt * cH * cNum * den +
        t * cDen * (den * (v0 * (α + σ') + v0 * (α + t)) + Zt * num * (α + t))) / (Zt * y1 * y2 * den * cDen) =
      scale * t / (Zt * y1 * y2) * (cH * (Zt * cH * cNum * den +
        t * cDen * (den * (v0 * (α + σ') + v0 * (α + t)) + Zt * num * (α + t))) / (den * cDen)) := by
    field_simp
  have k2 : scale * (t / Zt) * (cH / y1 * (cH / y2) * Ht + t * Zt / y1 * (cH / y2) * A0t +
        cH / y1 * (t * Zt * Zt / y2) * A1t + t * Zt / y1 * (t * Zt * Zt / y2) * Gt) =
      scale * t / (Zt * y1 * y2) * (cH ^ 2 * Ht + t * Zt * cH * (A0t + Zt * A1t) + t ^ 2 * Zt ^ 3 * Gt) := by
    field_simp
    ring
  rw [e1, e2, k1, k2, mul_right_inj' hK]
  constructor
  · intro h
    rw [← h]
    field_simp
    ring
  · intro h
    rw [h]
    field_simp
    ring

/-- **The verifier's claim on `Q` is the layout lemma's**: from the value `scale · t · c_h · num₁ / (Z Y₁ Y₂ B C_d)`
read through the slots, with `c(α) = C_n / C_d`, `p = v_0 + Z · A/B` and D8t's `num₁`. -/
theorem qClaim_of_value {scale Zt t α σ' cNum cDen num den v0 Ht A0t A1t Gt : E} (hscale : scale ≠ 0) (ht : t ≠ 0)
    (hZ : Zt ≠ 0) (hden : den ≠ 0) (hcd : cDen ≠ 0)
    (hy1 : (α + t) * (α + σ') + t * Zt ≠ 0) (hy2 : (α + t) * (α + σ') + t * Zt * Zt ≠ 0)
    (hval : scale * t * ((α + t) * (α + σ')) *
        (Zt * ((α + t) * (α + σ')) * cNum * den +
          t * cDen * (den * (v0 * (α + σ') + v0 * (α + t)) + Zt * num * (α + t))) /
        (Zt * ((α + t) * (α + σ') + t * Zt) * ((α + t) * (α + σ') + t * Zt * Zt) * den * cDen) =
      SlotsValue scale t Zt (t * Zt / ((α + t) * (α + σ') + t * Zt))
        (t * Zt * Zt / ((α + t) * (α + σ') + t * Zt * Zt)) Ht A0t A1t Gt) :
    QClaim Zt t α σ' (cNum / cDen) v0 (v0 + Zt * (num / den)) Ht (A0t + Zt * A1t) Gt :=
  (value_eq_slots_iff_qClaim hscale ht hZ hden hcd hy1 hy2).mp hval

/-- **The claim on `Q` gives the verifier's value read through the slots** (the converse of `qClaim_of_value`). -/
theorem value_of_qClaim {scale Zt t α σ' cNum cDen num den v0 Ht A0t A1t Gt : E} (hscale : scale ≠ 0) (ht : t ≠ 0)
    (hZ : Zt ≠ 0) (hden : den ≠ 0) (hcd : cDen ≠ 0)
    (hy1 : (α + t) * (α + σ') + t * Zt ≠ 0) (hy2 : (α + t) * (α + σ') + t * Zt * Zt ≠ 0)
    (hq : QClaim Zt t α σ' (cNum / cDen) v0 (v0 + Zt * (num / den)) Ht (A0t + Zt * A1t) Gt) :
    scale * t * ((α + t) * (α + σ')) *
        (Zt * ((α + t) * (α + σ')) * cNum * den +
          t * cDen * (den * (v0 * (α + σ') + v0 * (α + t)) + Zt * num * (α + t))) /
        (Zt * ((α + t) * (α + σ') + t * Zt) * ((α + t) * (α + σ') + t * Zt * Zt) * den * cDen) =
      SlotsValue scale t Zt (t * Zt / ((α + t) * (α + σ') + t * Zt))
        (t * Zt * Zt / ((α + t) * (α + σ') + t * Zt * Zt)) Ht A0t A1t Gt :=
  (value_eq_slots_iff_qClaim hscale ht hZ hden hcd hy1 hy2).mpr hq

/-- info: 'Pi2.Piop.quotientClaim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.quotientClaim_eq

/-- info: 'Pi2.Piop.quotientPure_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.quotientPure_value

/-- info: 'Pi2.Piop.qClaim_of_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.qClaim_of_value

end Pi2.Piop

end
