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

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Piop Pi2.Sound Membership.Completeness.Novel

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

end Pi2.Complete.Alg

end
