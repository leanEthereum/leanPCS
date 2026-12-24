module

public import Pi2.Complete.Algebra.Slots

/-!
# The identity, honestly

`Q`'s slots are `H = x h + c Z_V` (`c = c(α)`, `h`'s top coefficient), `A = q = num / Z_V` and `G = 0`: the identity's
polynomial `I = D² H + x Z_V D A + x² Z_V³ G + x D R` is zero (`iPoly_honest`). At `t`, `I(t) = 0` is the verifier's
claim on `Q` with the true values (`qClaim_of_iPoly`, `value_of_qClaim`: the converses of `Pi2.Piop`'s soundness
steps).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Piop Pi2.Sound Membership.Completeness.Novel Base.Novel

/-- **The identity's polynomial is zero** for `H = x h + c Z`, `Z A = D h + w (α + σ) + P (α + x)`, `G = 0`. -/
theorem iPoly_honest {Z σP wP pP hP H A : E[X]} {α c : E} (hZ : X * (Z /ₘ X) = Z) (hH : H = X * hP + C c * Z)
    (hA : dPoly σP α * hP + wP * (C α + σP) + pP * (C α + X) = Z * A) :
    iPoly Z σP wP pP H A 0 α c = 0 := by
  have h2 : (2 : E[X]) = 0 := CharTwo.two_eq_zero
  unfold iPoly rPoly
  linear_combination (dPoly σP α) ^ 2 * hH + (dPoly σP α ^ 2 * C c) * hZ + (X * dPoly σP α) * hA +
    (dPoly σP α * X * Z * A + dPoly σP α ^ 2 * Z * C c) * h2

/-- **`I(t) = 0` is the claim on `Q` with the true values** (`t ≠ 0`; the converse of
`Pi2.Piop.iPoly_eval_eq_zero_of_qClaim`). -/
theorem qClaim_of_iPoly {N : Nat} {Z σP wP pP H A G : E[X]} (hZ : Vanishing N omega Z) {α c t : E} (ht : t ≠ 0)
    (hI : (iPoly Z σP wP pP H A G α c).eval t = 0) :
    QClaim (Z.eval t) t α (σP.eval t) c (wP.eval t) (pP.eval t) (H.eval t) (A.eval t) (G.eval t) := by
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  unfold iPoly rPoly dPoly at hI
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, eval_C, eval_X, hZ.divX_eval ht] at hI
  unfold QClaim
  linear_combination hI - (t * ((α + t) * (α + σP.eval t)) * (c * (Z.eval t / t) * ((α + t) * (α + σP.eval t)) +
    wP.eval t * (α + σP.eval t) + pP.eval t * (α + t))) * h2

/-- **The claim on `Q` gives the verifier's value read through the slots** (the converse of
`Pi2.Piop.qClaim_of_value`). -/
theorem value_of_qClaim {scale Zt t α σ' cNum cDen num den v0 Ht A0t A1t Gt : E} (hscale : scale ≠ 0) (ht : t ≠ 0)
    (hZ : Zt ≠ 0) (hden : den ≠ 0) (hcd : cDen ≠ 0)
    (hy1 : (α + t) * (α + σ') + t * Zt ≠ 0) (hy2 : (α + t) * (α + σ') + t * Zt * Zt ≠ 0)
    (hq : QClaim Zt t α σ' (cNum / cDen) v0 (v0 + Zt * (num / den)) Ht (A0t + Zt * A1t) Gt) :
    scale * t * ((α + t) * (α + σ')) *
        (Zt * ((α + t) * (α + σ')) * cNum * den +
          t * cDen * (den * (v0 * (α + σ') + v0 * (α + t)) + Zt * num * (α + t))) /
        (Zt * ((α + t) * (α + σ') + t * Zt) * ((α + t) * (α + σ') + t * Zt * Zt) * den * cDen) =
      SlotsValue scale t Zt (t * Zt / ((α + t) * (α + σ') + t * Zt))
        (t * Zt * Zt / ((α + t) * (α + σ') + t * Zt * Zt)) Ht A0t A1t Gt := by
  unfold SlotsValue
  unfold QClaim at hq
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
  rw [e1, e2]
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
  rw [k1, k2, hq]
  refine congrArg (scale * t / (Zt * y1 * y2) * ·) ?_
  field_simp
  ring

local notation "sq" => QuotientSecurity.sq

/-- **D8t, conversely: the identity at `t` gives the verifier's claim on `Q`** (the converse of
`Pi2.Piop.d8t_identity`). If the check passed, the cells are `w(t + ω_x)`, `σ(t)` is the setup's and `I(t) = 0`, the
claim's value is that of `Q`'s slots at `t` (`SlotsValue`). -/
theorem d8t_value {c : Circuit} (S : Shape c) (hrow : c.logRow < 5) (head : Head) (a : Array E) (sigmaT rho : E)
    (wP σP H A0 A1 G : E[X]) (hall : valuesAll (VerifierSpec.of c) head a sigmaT ≠ 0)
    (hcells : ∀ x < 2 ^ c.logRow, at! (valuesCells (VerifierSpec.of c) head a) x = wP.eval (head.t + omega x))
    (hσ : sigmaT = σP.eval head.t)
    (hI : (iPoly (QuotientSecurity.digitPoly c.logN) σP wP (pushPoly c wP (gammasOf (VerifierSpec.of c) head.gamma)) H
      (A0 + QuotientSecurity.digitPoly c.logN * A1) G head.alpha
      (cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubOf (VerifierSpec.of c) head.scalars.toArray (gammasOf (VerifierSpec.of c) head.gamma)) head.alpha)).eval
      head.t = 0) :
    (valuesReduced (VerifierSpec.of c) head a sigmaT rho).quotient.2 =
      SlotsValue extScale head.t (sq^[c.logN] head.t)
        (head.t * sq^[c.logN] head.t /
          ((head.alpha + head.t) * (head.alpha + sigmaT) + head.t * sq^[c.logN] head.t))
        (head.t * sq^[c.logN] head.t * sq^[c.logN] head.t /
          ((head.alpha + head.t) * (head.alpha + sigmaT) + head.t * sq^[c.logN] head.t * sq^[c.logN] head.t))
        (H.eval head.t) (A0.eval head.t) (A1.eval head.t) (G.eval head.t) := by
  set t := head.t
  set α := head.alpha
  set gammas := gammasOf (VerifierSpec.of c) head.gamma
  set cells := valuesCells (VerifierSpec.of c) head a
  set fr := valuesFraction (VerifierSpec.of c) t gammas cells
  set ps := publicSide (VerifierSpec.of c) head.scalars.toArray α gammas
  set w := digits t c.logN
  have hz : topDigit w = sq^[c.logN] t := topDigit_digits t c.logN
  set Zt := sq^[c.logN] t
  have hall' : quotientAll w α t sigmaT fr.2 ps.2 ≠ 0 := hall
  have hall2 := hall'
  unfold quotientAll at hall2
  simp only at hall2
  rw [show at! w (w.size - 1) = Zt from hz] at hall2
  have hcd : ps.2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hall2)
  have hden : fr.2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hall2))
  have hy2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hall2)))
  have hy1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul hall2))))
  have hZ := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul hall2))))
  have ht : t ≠ 0 := fun h0 ↦ hZ (by simp only [Zt, h0]; exact QuotientSecurity.sq_iterate_zero _)
  have hv0 : at! cells 0 = wP.eval t := by
    rw [hcells 0 (Nat.two_pow_pos _), omega_zero, add_zero]
  have hval := quotientPure_value (num1 := valuesNum1 (VerifierSpec.of c) head a) hall'
  rw [hz] at hval
  have hq : (valuesReduced (VerifierSpec.of c) head a sigmaT rho).quotient =
      quotientPure w α t sigmaT fr.2 ps.2 (valuesNum1 (VerifierSpec.of c) head a) := rfl
  have hn1 : valuesNum1 (VerifierSpec.of c) head a Zt (α + t) (α + sigmaT) ((α + t) * (α + sigmaT)) =
      Zt * ((α + t) * (α + sigmaT)) * ps.1 * fr.2 +
        t * ps.2 * (fr.2 * (at! cells 0 * (α + sigmaT) + at! cells 0 * (α + t)) + Zt * fr.1 * (α + t)) := rfl
  rw [hq, hval, hn1]
  refine value_of_qClaim extScale_ne_zero ht hZ hden hcd hy1 hy2 ?_
  rw [publicSide_cOf _ _ _ _ hcd, hv0, ← pushPoly_eval_values S hrow wP gammas t cells hcells hden]
  have hc := qClaim_of_iPoly (vanishing_omega S) ht hI
  rw [QuotientSecurity.digitPoly_eval, Polynomial.eval_add, Polynomial.eval_mul, QuotientSecurity.digitPoly_eval,
    ← hσ] at hc
  exact hc

end Pi2.Complete.Alg

end
