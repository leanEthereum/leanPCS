module

public import Pi2.Complete.Algebra.BlockStream
public import Pi2.Complete.Algebra.Identity
public import Pi2.Sound.S32
import Mathlib.Tactic.LinearCombination

/-!
# π2's algebra on the block fold: the claims

* `block_value`: conversely to `Pi2.Piop.block_identity`, with `Θ = X v₀ + Y A(v)` at the true cells, `σ` the setup's
  value at `t` and `I(t) = 0`, the tail's claim on `Q` is the slots' value at `t`;
* `blockTail_check_honest`: on the honest coefficients (the true cubic's) and half row (the line), the tail's check
  holds at the true `σ(t)`, so the deployed tail solves `σ(t)` back (`blockTail_honest`).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier Spec Spec.Pi2 Pi2.Piop Pi2.Sound

local notation "sq" => QuotientSecurity.sq

/-- **The block fold, conversely: the identity at `t` gives the tail's claim on `Q`** (the converse of
`Pi2.Piop.block_identity`). -/
theorem block_value {c : Circuit} (S : Shape c) (hrel : 5 ≤ c.logRow) (head : Head) (x : E) (b : Array E)
    (rho theta sigma : E) (red : Reduced) (wP σP H A0 A1 G : E[X]) (v : Array E)
    (hfin : blockFinish (VerifierSpec.of c) head theta (BlockTail.of (VerifierSpec.of c) head x b) x b rho sigma =
      some red)
    (hcells : ∀ y < 2 ^ c.logRow, at! v y = wP.eval (head.t + omega y))
    (hden : (BlockTail.of (VerifierSpec.of c) head x b).den =
      (pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) head.scalars.toArray head.alpha head.gamma head.t)
        v).2)
    (hΘ : theta = (BlockTail.of (VerifierSpec.of c) head x b).xCoefficient head.t sigma * at! v 0 +
      (BlockTail.of (VerifierSpec.of c) head x b).yCoefficient *
        (pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) head.scalars.toArray head.alpha head.gamma head.t)
          v).1)
    (hσ : sigma = σP.eval head.t)
    (hI : (iPoly (QuotientSecurity.digitPoly c.logN) σP wP (pushPoly c wP (gammasOf (VerifierSpec.of c) head.gamma)) H
      (A0 + QuotientSecurity.digitPoly c.logN * A1) G head.alpha
      (cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubOf (VerifierSpec.of c) head.scalars.toArray (gammasOf (VerifierSpec.of c) head.gamma)) head.alpha)).eval
      head.t = 0) :
    red.quotient.2 =
      SlotsValue extScale head.t (sq^[c.logN] head.t)
        (head.t * sq^[c.logN] head.t /
          ((head.alpha + head.t) * (head.alpha + sigma) + head.t * sq^[c.logN] head.t))
        (head.t * sq^[c.logN] head.t * sq^[c.logN] head.t /
          ((head.alpha + head.t) * (head.alpha + sigma) + head.t * sq^[c.logN] head.t * sq^[c.logN] head.t))
        (H.eval head.t) (A0.eval head.t) (A1.eval head.t) (G.eval head.t) := by
  set tl := BlockTail.of (VerifierSpec.of c) head x b
  set t := head.t
  set α := head.alpha
  set at_ := atT (VerifierSpec.of c) head.scalars.toArray α head.gamma t
  set gammas := gammasOf (VerifierSpec.of c) head.gamma
  set pa := pushesAtCells (VerifierSpec.of c) at_ v
  set ps := publicSide (VerifierSpec.of c) head.scalars.toArray α gammas
  set w := digits t c.logN
  have hps : (at_.cNum, at_.cDen) = ps := atT_public _ _ _ _ _
  have hz : topDigit w = sq^[c.logN] t := topDigit_digits t c.logN
  set Zt := sq^[c.logN] t
  unfold blockFinish at hfin
  obtain ⟨q, hq, hred⟩ := Option.map_eq_some_iff.mp hfin
  have hrq : red.quotient = q := by rw [← hred]
  rw [hrq]
  unfold quotientOpt at hq
  split at hq
  · cases hq
  rename_i hall0
  cases hq
  have hall : quotientAll w α t sigma tl.den at_.cDen ≠ 0 := hall0
  have hall2 := hall
  unfold quotientAll at hall2
  simp only at hall2
  rw [show at! w (w.size - 1) = Zt from hz] at hall2
  have hcd : at_.cDen ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hall2)
  have htd : tl.den ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hall2))
  have hy2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hall2)))
  have hy1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul hall2))))
  have hZ := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul hall2))))
  have ht : t ≠ 0 := fun h0 ↦ hZ (by simp only [Zt, h0]; exact QuotientSecurity.sq_iterate_zero _)
  have hpd : pa.2 ≠ 0 := hden ▸ htd
  have hv0 : at! v 0 = wP.eval t := by rw [hcells 0 (Nat.two_pow_pos _), omega_zero, add_zero]
  have hval := quotientPure_value (num1 := fun z _ _ cH ↦ z * cH * tl.at_.cNum * tl.den + theta) hall
  rw [hz] at hval
  change (quotientPure w α t sigma tl.den at_.cDen _).2 = _
  rw [hval]
  have hzm : at_.w.back! = Zt := by
    show (digits t c.logN).back! = Zt
    rw [digits_back]
  have hcNum : at_.cNum = ps.1 := by rw [← hps]
  have hcDen : at_.cDen = ps.2 := by rw [← hps]
  have hn1 : Zt * ((α + t) * (α + sigma)) * tl.at_.cNum * tl.den + theta =
      Zt * ((α + t) * (α + sigma)) * ps.1 * pa.2 +
        t * ps.2 * (pa.2 * (at! v 0 * (α + sigma) + at! v 0 * (α + t)) + Zt * pa.1 * (α + t)) := by
    have hY : tl.yCoefficient = t * at_.cDen * at_.w.back! * (α + t) := rfl
    rw [show tl.at_.cNum = at_.cNum from rfl, hΘ, hden, hcNum, hY]
    unfold BlockTail.xCoefficient
    rw [show tl.at_.cDen = at_.cDen from rfl, hcDen, hden, hzm]
    exact num1_eq _ _ _ _ _ _ _ _ _ _
  rw [hn1, hcDen, hden]
  refine value_of_qClaim extScale_ne_zero ht hZ hpd (hcDen ▸ hcd) hy1 hy2 ?_
  rw [publicSide_cOf _ _ _ _ (hcDen ▸ hcd), hv0,
    ← pushPoly_eval_rows S hrel wP head.scalars.toArray α head.gamma t v hcells hpd]
  have hc := qClaim_of_iPoly (vanishing_omega S) ht hI
  rw [QuotientSecurity.digitPoly_eval, Polynomial.eval_add, Polynomial.eval_mul, QuotientSecurity.digitPoly_eval,
    ← hσ] at hc
  exact hc

end Pi2.Complete.Alg

/-- info: 'Pi2.Complete.Alg.block_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.Alg.block_value

end
