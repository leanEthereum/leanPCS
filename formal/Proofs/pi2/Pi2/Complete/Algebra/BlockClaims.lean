module

public import Pi2.Complete.Algebra.BlockStream
public import Pi2.Complete.Algebra.Identity
public import Pi2.Sound.S32
public import Pi2.Complete.Algebra.Honest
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

/-- `BlockTail.of` reads only the head's scalars and challenges. -/
theorem blockTail_of_head (spec : VerifierSpec) (head : Head) (x : E) (b : Array E) :
    BlockTail.of spec head x b = BlockTail.of spec (tailHeadOf head.scalars head.alpha head.gamma head.t) x b := rfl

set_option maxHeartbeats 800000 in
/-- **The block tail's claims hold on the honest words**: on the true cubic's coefficients and the half row on the
line of the true fold values at `w_(r−1) + μ`, a reduction of the deployed tail (`blockTail`) solved `σ(t)` back,
and its three claims are the committed words' values: the setup's, `W`'s (`block_witness_claim`), `Q`'s
(`block_value` from the honest identity `iPoly_slots_honest`). -/
theorem blockTail_claims_honest {c : Circuit} (S : Shape c) (hrel : 5 ≤ c.logRow) (hrm : c.logRow ≤ c.logN)
    (h16 : minLogStack ≤ c.logN) (hm : c.logN + 2 ≤ extBasis) (hd : (VerifierSpec.of c).blockDiagonal = true)
    (hin : ∀ g ∈ (VerifierSpec.of c).groups, ∀ x ∈ g.formula.cells, x < 2 ^ c.logRow)
    (w : Array K) (hw : w.size = 2 ^ c.logN) (head : Head) (cs : List E) (μ ρ : E) (red : Reduced)
    (hP : cubicOf cs = blockPoly (VerifierSpec.of c) (tailHeadOf head.scalars head.alpha head.gamma head.t)
      (at! (foldValues (foldInputsOf c w head.t)).toArray) (sigmaAt (foldInputsOf c w head.t)))
    (htail : blockTail (VerifierSpec.of c) head cs μ
      (bArray (at! (foldValues (foldInputsOf c w head.t)).toArray) (2 ^ (c.logRow - 1))
        (at! (digits head.t c.logN) (c.logRow - 1) + μ)) ρ = some red)
    (h1 : ∀ i < 2 ^ c.logN, head.alpha + omega i ≠ 0)
    (h2 : ∀ i < 2 ^ c.logN, head.alpha + omega (c.sigma.getD i 0) ≠ 0)
    (htop : (hCOf c w head.alpha head.gamma).getD (2 ^ c.logN - 1) 0 =
      cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubOf (VerifierSpec.of c) head.scalars.toArray (gammasOf (VerifierSpec.of c) head.gamma)) head.alpha) :
    red.setup = (padded ((digits head.t c.logN).toList.take c.logN) (stackVars c.logN).2.2,
        sigmaAt (foldInputsOf c w head.t)) ∧
      red.witness.2 = multilinearEval ((stackOf c.witnessShape.n (wWordsOf c w)).toList.map ofK) red.witness.1 ∧
      red.quotient.2 = multilinearEval
        ((stackOf (stackVars c.logN).2.1 (qWordsOf c w head.alpha head.gamma)).toList.map ofK) red.quotient.1 := by
  set spec := VerifierSpec.of c with hspec
  have hsr : spec.logRow = c.logRow := rfl
  have hsm : spec.logN = c.logN := rfl
  set x := foldInputsOf c w head.t with hx
  set a := at! (foldValues x).toArray with ha
  set σ := sigmaAt x with hσdef
  set head' := tailHeadOf head.scalars head.alpha head.gamma head.t with hhead'
  set b := bArray a (2 ^ (c.logRow - 1)) (at! (digits head.t c.logN) (c.logRow - 1) + μ) with hb
  have hr1 : 1 ≤ spec.logRow := by rw [hsr]; omega
  have hrole : ∀ g ∈ spec.groups, g.role = 0 := groupsOf_role c hrel
  have hext : c.logN ≤ extBasis := by omega
  -- the tail at the solved `σ(t)`
  obtain ⟨hread, hp0⟩ := (blockTail_eq_some_iff spec head cs μ b ρ red.setup.2 red).mp ⟨htail, rfl⟩
  unfold blockTailRead at hread
  dsimp only at hread
  split at hread
  swap
  · cases hread
  rename_i hcheck
  set tl := BlockTail.of spec head μ b with htl
  obtain ⟨hne_t, hne_d, hne_c⟩ := blockFinish_ne_zero hread (BlockTail.of_w spec head μ b)
  -- the check at the true `σ(t)` holds too: the coefficients are the true cubic's
  have htl' : tl = lineTail spec head' a μ := rfl
  have hline : lastOf cs μ = tl.xCoefficient head.t σ * tl.p0 + tl.yCoefficient * tl.num := by
    unfold lastOf
    rw [← cubicOf_eval, hP, (blockPoly_spec head' a σ hd hrole hr1).2, htl']
    rfl
  have hσeq : red.setup.2 = σ := by
    have hc : lastOf cs μ = tl.xCoefficient head.t red.setup.2 * tl.p0 + tl.yCoefficient * tl.num := hcheck
    rw [hline] at hc
    unfold BlockTail.xCoefficient at hc
    have hK : head.t * tl.at_.cDen * tl.den * tl.p0 ≠ 0 := by simp [hne_t, hne_d, hne_c, hp0]
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    have : (red.setup.2 + σ) * (head.t * tl.at_.cDen * tl.den * tl.p0) = 0 := by
      linear_combination (-1 : E) * hc + σ * (head.t * tl.at_.cDen * tl.den * tl.p0) * h2
    have := (mul_eq_zero.mp this).resolve_right hK
    exact (CharTwo.add_eq_zero.mp this)
  rw [hσeq] at hread
  obtain ⟨hq, hwit, hset⟩ := blockFinish_fields hread
  have hw' : tl.at_.w = digits head.t c.logN := rfl
  simp only [hw', hsr, hsm] at hwit hset
  rw [hw'] at hq
  refine ⟨hset, ?_, ?_⟩
  · -- `W`'s claim
    rw [hwit, witnessByValues_value]
    have hW := block_witness_claim (witnessShape_n h16) (by omega : 1 ≤ c.logRow) hrm h16
      (stackOf c.witnessShape.n (wWordsOf c w)) b ρ μ head.t
    rw [hW, foldAt_eq_mleAt, foldAt_eq_mleAt]
    refine mleAt_congr _ (fun j hj ↦ ?_) _
    rw [hb, bArray_at _ _ _ hj]
    unfold bLine
    have hpow : 2 ^ c.logRow = 2 * 2 ^ (c.logRow - 1) := by rw [← pow_succ']; congr 1; omega
    have hj2 : j + 2 ^ (c.logRow - 1) < 2 ^ c.logRow := by omega
    have hj1 : j < 2 ^ c.logRow := by omega
    rw [ha, foldValues_honest hrm h16 w head.t hj1, foldValues_honest hrm h16 w head.t hj2]
    rfl
  · -- `Q`'s claim
    obtain ⟨hall, hqe⟩ := quotientOpt_some hq
    rw [hqe]
    have h12 : 12 ≤ c.logN := by have := h16; unfold minLogStack at this; omega
    have hqn : (stackVars c.logN).2.1 = c.logN + 4 := by show max _ _ = _; unfold minLogStack; omega
    have hQ := quotient_claim_slots_of hqn (num1 := fun z _ _ cH ↦ z * cH * tl.at_.cNum * tl.den +
      thetaOf cs) h12 hall (stackOf _ (qWordsOf c w head.alpha head.gamma))
    rw [hQ]
    -- the true cells, `Θ` and the pushes' denominator
    set v : Array E := ((List.range (2 ^ c.logRow)).map fun y ↦ mleAt c.logRow a (fun l ↦ at! (digits head.t c.logN) l +
      omega (y >>> l))).toArray with hv
    have hvs : v.size = 2 ^ spec.logRow := by simp [hv]; rfl
    have hcv : ∀ y < 2 ^ spec.logRow,
        at! v y = mleAt spec.logRow a (fun l ↦ at! (digits head.t spec.logN) l + omega (y >>> l)) :=
      fun y hy ↦ by rw [hv, at!_map_range (2 ^ c.logRow) _ hy]; rfl
    have hplan : PlanDiag spec (atT spec head'.scalars.toArray head'.alpha head'.gamma head'.t).gammas :=
      planDiag_of c head.gamma hin
    have hΘ' := block_theta hd hrole hr1 head' a σ hplan v hvs hcv cs hP μ
    have hden : tl.den = (pushesAtCells spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) v).2 :=
      (blockPoly_theta hd hrole hr1 head' a σ hplan v hvs hcv μ).2 b
    have hdenv : (BlockTail.of spec head' μ v).den =
        (pushesAtCells spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) v).2 :=
      (blockPoly_theta hd hrole hr1 head' a σ hplan v hvs hcv μ).2 v
    have hΘ : thetaOf cs = tl.xCoefficient head.t σ * at! v 0 +
        tl.yCoefficient * (pushesAtCells spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) v).1 := by
      rw [hΘ']
      unfold BlockTail.xCoefficient
      rw [hden, hdenv]
      rfl
    have hcells : ∀ y < 2 ^ c.logRow, at! v y = (wPoly c.logN w).eval (head.t + omega y) := by
      intro y hy
      rw [hcv y hy, wPoly_eq_table h16 w, ← cell_eq hrm hext (tableOf (wTable c w)) head.t hy]
      refine mleAt_congr _ (fun k hk ↦ ?_) _
      rw [ha, foldValues_honest hrm h16 w head.t hk]
    have hI := iPoly_slots_honest S hrm h16 hm w hw head.scalars.toArray h1 h2 head.gamma htop
    have hval := block_value S hrel head μ b ρ (thetaOf cs) σ red (wPoly c.logN w) (sigmaPoly c) _ _ _ _ v
      (by rw [← hσeq]; exact hσeq ▸ hread) hcells hden hΘ (sigmaAt_honest c w head.t)
      (by have e := congrArg (Polynomial.eval head.t) hI; rw [Polynomial.eval_zero] at e; exact e)
    rw [hqe] at hval
    rw [hval]
    rfl

end Pi2.Complete.Alg

/-- info: 'Pi2.Complete.Alg.block_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.Alg.block_value

/-- info: 'Pi2.Complete.Alg.blockTail_claims_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.Alg.blockTail_claims_honest

end
