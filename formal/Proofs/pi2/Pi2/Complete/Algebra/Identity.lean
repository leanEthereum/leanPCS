module

public import Pi2.Complete.Algebra.Slots

/-!
# The identity, honestly

`Q`'s slots are `H = x h + c Z_V` (`c = c(α)`, `h`'s top coefficient), `A = q = num / Z_V` and `G = 0`: the identity's
polynomial `I = D² H + x Z_V D A + x² Z_V³ G + x D R` is zero (`iPoly_honest`). At `t`, `I(t) = 0` is the verifier's
claim on `Q` with the true values (`qClaim_of_iPoly`, `Pi2.Piop.d8t_slots_iff`: the converses of `Pi2.Piop`'s soundness
steps).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Piop Pi2.Sound Base.Novel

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
  obtain ⟨ht, hiff⟩ := d8t_slots_iff S hrow head a sigmaT rho wP (H.eval head.t) (A0.eval head.t) (A1.eval head.t)
    (G.eval head.t) hall hcells
  refine hiff.mpr ?_
  have hc := qClaim_of_iPoly (vanishing_omega S) ht hI
  rw [QuotientSecurity.digitPoly_eval, Polynomial.eval_add, Polynomial.eval_mul, QuotientSecurity.digitPoly_eval,
    ← hσ] at hc
  exact hc

end Pi2.Complete.Alg

end
