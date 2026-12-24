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
* `blockTail_claims_honest`: on the honest coefficients (the true cubic's) and half row (the line), a reduction of
  the deployed tail solved `σ(t)` back (`blockTail_sigma_honest`), and its three claims are the committed words'
  values (`W`'s, `block_witness_claim_honest`; `Q`'s, `block_quotient_claim_honest`).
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
  obtain ⟨ht, hZ, hpd, hcd, hy1, hy2, hq⟩ :=
    blockFinish_quotient_value head x b rho theta sigma red wP v hfin hcells hden hΘ
  rw [hq]
  refine value_of_qClaim extScale_ne_zero ht hZ hpd hcd hy1 hy2 ?_
  rw [publicSide_cOf _ _ _ _ hcd,
    ← pushPoly_eval_rows S hrel wP head.scalars.toArray head.alpha head.gamma head.t v hcells hpd]
  have hc := qClaim_of_iPoly (vanishing_omega S) ht hI
  rw [QuotientSecurity.digitPoly_eval, Polynomial.eval_add, Polynomial.eval_mul, QuotientSecurity.digitPoly_eval,
    ← hσ] at hc
  exact hc

/-- **The deployed tail solves `σ(t)` back**: on the true cubic's coefficients and the half row `b` on the line of
the true fold values at `w_(r−1) + μ`, a reduction of the deployed tail has the setup value `σ(t)` (`sigmaAt`), and is
the tail's output at that `σ(t)` (`blockFinish`). -/
theorem blockTail_sigma_honest {c : Circuit} (hrel : 5 ≤ c.logRow) (hd : (VerifierSpec.of c).blockDiagonal = true)
    (w : Array K) (head : Head) (cs : List E) (μ ρ : E) (red : Reduced) (b : Array E)
    (hb : b = bArray (at! (foldValues (foldInputsOf c w head.t)).toArray) (2 ^ (c.logRow - 1))
      (at! (digits head.t c.logN) (c.logRow - 1) + μ))
    (hP : cubicOf cs = blockPoly (VerifierSpec.of c) (tailHeadOf head.scalars head.alpha head.gamma head.t)
      (at! (foldValues (foldInputsOf c w head.t)).toArray) (sigmaAt (foldInputsOf c w head.t)))
    (htail : blockTail (VerifierSpec.of c) head cs μ b ρ = some red) :
    red.setup.2 = sigmaAt (foldInputsOf c w head.t) ∧
      blockFinish (VerifierSpec.of c) head (thetaOf cs) (BlockTail.of (VerifierSpec.of c) head μ b) μ b ρ
        (sigmaAt (foldInputsOf c w head.t)) = some red := by
  set spec := VerifierSpec.of c
  set σ := sigmaAt (foldInputsOf c w head.t)
  set head' := tailHeadOf head.scalars head.alpha head.gamma head.t
  have hr1 : 1 ≤ spec.logRow := show 1 ≤ c.logRow by omega
  have hrole : ∀ g ∈ spec.groups, g.role = 0 := groupsOf_role c hrel
  obtain ⟨hread, hp0⟩ := (blockTail_eq_some_iff spec head cs μ b ρ red.setup.2 red).mp ⟨htail, rfl⟩
  unfold blockTailRead at hread
  dsimp only at hread
  split at hread
  swap
  · cases hread
  rename_i hcheck
  set tl := BlockTail.of spec head μ b with htl
  obtain ⟨hne_t, hne_d, hne_c⟩ := blockFinish_ne_zero hread (BlockTail.of_w spec head μ b)
  -- the check holds at the true `σ(t)` too: the coefficients are the true cubic's
  have htl' : tl = lineTail spec head' (at! (foldValues (foldInputsOf c w head.t)).toArray) μ := by rw [htl, hb]; rfl
  have hline : lastOf cs μ = tl.xCoefficient head.t σ * tl.p0 + tl.yCoefficient * tl.num := by
    unfold lastOf
    rw [← cubicOf_eval, hP, (blockPoly_spec head' _ σ hd hrole hr1).2, htl']
    rfl
  have hσeq : red.setup.2 = σ := by
    have hc : lastOf cs μ = tl.xCoefficient head.t red.setup.2 * tl.p0 + tl.yCoefficient * tl.num := hcheck
    rw [hline] at hc
    unfold BlockTail.xCoefficient at hc
    have hK : head.t * tl.at_.cDen * tl.den * tl.p0 ≠ 0 := by simp [hne_t, hne_d, hne_c, hp0]
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    have : (red.setup.2 + σ) * (head.t * tl.at_.cDen * tl.den * tl.p0) = 0 := by
      linear_combination (-1 : E) * hc + σ * (head.t * tl.at_.cDen * tl.den * tl.p0) * h2
    exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hK)
  rw [hσeq] at hread
  exact ⟨hσeq, hread⟩

/-- **`W`'s claim on the honest half row is `W`'s value**: the tail's claim on `W` folds the half row `b` on the line
of the true fold values at `w_(r−1) + μ` (`block_witness_claim`), which is the committed words' multilinear value at
the claim's point. -/
theorem block_witness_claim_honest {c : Circuit} (hr1 : 1 ≤ c.logRow) (hrm : c.logRow ≤ c.logN)
    (h16 : minLogStack ≤ c.logN) (w : Array K) (t μ ρ : E) (red : Reduced) (b : Array E)
    (hb : b = bArray (at! (foldValues (foldInputsOf c w t)).toArray) (2 ^ (c.logRow - 1))
      (at! (digits t c.logN) (c.logRow - 1) + μ))
    (hwit : red.witness = witnessByValues b ρ ((digits t c.logN).set! (c.logRow - 1)
      (at! (digits t c.logN) (c.logRow - 1) + μ)) (c.logRow - 1) c.logN) :
    red.witness.2 = multilinearEval ((stackOf c.witnessShape.n (wWordsOf c w)).toList.map ofK) red.witness.1 := by
  rw [hwit, witnessByValues_value]
  have hW := block_witness_claim (witnessShape_n h16) hr1 hrm h16 (stackOf c.witnessShape.n (wWordsOf c w)) b ρ μ t
  rw [hW, foldAt_eq_mleAt, foldAt_eq_mleAt]
  refine mleAt_congr _ (fun j hj ↦ ?_) _
  rw [hb, bArray_at _ _ _ hj]
  unfold bLine
  have hpow : 2 ^ c.logRow = 2 * 2 ^ (c.logRow - 1) := by rw [← pow_succ']; congr 1; omega
  have hj2 : j + 2 ^ (c.logRow - 1) < 2 ^ c.logRow := by omega
  have hj1 : j < 2 ^ c.logRow := by omega
  rw [foldValues_honest hrm h16 w t hj1, foldValues_honest hrm h16 w t hj2]
  rfl

/-- **`Q`'s claim on the honest stream is `Q`'s value**: if the tail returns `red` at the true `σ(t)` on the true
cubic's coefficients and the line's half row, `α` off the poles and `c(α)` the honest top of `h`, the claim on `Q` is
the committed words' multilinear value at its point: the slots' value at `t` (`quotient_claim_slots_of`) by
`block_value` on the true cells (`block_theta`, `blockPoly_theta`) and the honest identity (`iPoly_slots_honest`). -/
theorem block_quotient_claim_honest {c : Circuit} (S : Shape c) (hrel : 5 ≤ c.logRow) (hrm : c.logRow ≤ c.logN)
    (h16 : minLogStack ≤ c.logN) (hm : c.logN + 2 ≤ extBasis) (hd : (VerifierSpec.of c).blockDiagonal = true)
    (hin : ∀ g ∈ (VerifierSpec.of c).groups, ∀ x ∈ g.formula.cells, x < 2 ^ c.logRow)
    (w : Array K) (hw : w.size = 2 ^ c.logN) (head : Head) (cs : List E) (μ ρ : E) (red : Reduced) (b : Array E)
    (hP : cubicOf cs = blockPoly (VerifierSpec.of c) (tailHeadOf head.scalars head.alpha head.gamma head.t)
      (at! (foldValues (foldInputsOf c w head.t)).toArray) (sigmaAt (foldInputsOf c w head.t)))
    (hread : blockFinish (VerifierSpec.of c) head (thetaOf cs) (BlockTail.of (VerifierSpec.of c) head μ b) μ b ρ
      (sigmaAt (foldInputsOf c w head.t)) = some red)
    (h1 : ∀ i < 2 ^ c.logN, head.alpha + omega i ≠ 0)
    (h2 : ∀ i < 2 ^ c.logN, head.alpha + omega (c.sigma.getD i 0) ≠ 0)
    (htop : (hCOf c w head.alpha head.gamma).getD (2 ^ c.logN - 1) 0 =
      cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubOf (VerifierSpec.of c) head.scalars.toArray (gammasOf (VerifierSpec.of c) head.gamma)) head.alpha) :
    red.quotient.2 = multilinearEval
      ((stackOf (stackVars c.logN).2.1 (qWordsOf c w head.alpha head.gamma)).toList.map ofK) red.quotient.1 := by
  set spec := VerifierSpec.of c with hspec
  set a := at! (foldValues (foldInputsOf c w head.t)).toArray with ha
  set σ := sigmaAt (foldInputsOf c w head.t)
  set head' := tailHeadOf head.scalars head.alpha head.gamma head.t
  set tl := BlockTail.of spec head μ b
  have hr1 : 1 ≤ spec.logRow := show 1 ≤ c.logRow by omega
  have hrole : ∀ g ∈ spec.groups, g.role = 0 := groupsOf_role c hrel
  have hext : c.logN ≤ extBasis := by omega
  obtain ⟨hq, -, -⟩ := blockFinish_fields hread
  rw [show tl.at_.w = digits head.t c.logN from rfl] at hq
  obtain ⟨hall, hqe⟩ := quotientOpt_some hq
  rw [hqe]
  have h12 : 12 ≤ c.logN := by have := h16; unfold minLogStack at this; omega
  have hqn : (stackVars c.logN).2.1 = c.logN + 4 := by show max _ _ = _; unfold minLogStack; omega
  rw [quotient_claim_slots_of hqn (num1 := fun z _ _ cH ↦ z * cH * tl.at_.cNum * tl.den + thetaOf cs) h12 hall
    (stackOf _ (qWordsOf c w head.alpha head.gamma))]
  -- the true cells, `Θ` and the pushes' denominator
  set v : Array E := ((List.range (2 ^ c.logRow)).map fun y ↦ mleAt c.logRow a (fun l ↦ at! (digits head.t c.logN) l +
    omega (y >>> l))).toArray with hv
  have hvs : v.size = 2 ^ spec.logRow := by simp [hv]; rfl
  have hcv : ∀ y < 2 ^ spec.logRow,
      at! v y = mleAt spec.logRow a (fun l ↦ at! (digits head.t spec.logN) l + omega (y >>> l)) :=
    fun y hy ↦ by rw [hv, at!_map_range (2 ^ c.logRow) _ hy]; rfl
  have hplan : PlanDiag spec (atT spec head'.scalars.toArray head'.alpha head'.gamma head'.t).gammas :=
    planDiag_of c head.gamma hin
  have hden : tl.den = (pushesAtCells spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) v).2 :=
    (blockPoly_theta hd hrole hr1 head' a σ hplan v hvs hcv μ).2 b
  have hdenv : (BlockTail.of spec head' μ v).den =
      (pushesAtCells spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) v).2 :=
    (blockPoly_theta hd hrole hr1 head' a σ hplan v hvs hcv μ).2 v
  have hΘ : thetaOf cs = tl.xCoefficient head.t σ * at! v 0 +
      tl.yCoefficient * (pushesAtCells spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) v).1 := by
    rw [block_theta hd hrole hr1 head' a σ hplan v hvs hcv cs hP μ]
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
    hread hcells hden hΘ (sigmaAt_honest c w head.t)
    (by have e := congrArg (Polynomial.eval head.t) hI; rw [Polynomial.eval_zero] at e; exact e)
  rw [hqe] at hval
  rw [hval]
  rfl

/-- **The block tail's claims hold on the honest words**: on the true cubic's coefficients and the half row on the
line of the true fold values at `w_(r−1) + μ`, a reduction of the deployed tail (`blockTail`) solved `σ(t)` back
(`blockTail_sigma_honest`), and its three claims are the committed words' values: the setup's, `W`'s
(`block_witness_claim_honest`), `Q`'s (`block_quotient_claim_honest`). -/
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
  obtain ⟨-, hread⟩ := blockTail_sigma_honest hrel hd w head cs μ ρ red _ rfl hP htail
  obtain ⟨-, hwit, hset⟩ := blockFinish_fields hread
  exact ⟨hset, block_witness_claim_honest (by omega) hrm h16 w head.t μ ρ red _ rfl hwit,
    block_quotient_claim_honest S hrel hrm h16 hm hd hin w hw head cs μ ρ red _ hP hread h1 h2 htop⟩

end Pi2.Complete.Alg

/-- info: 'Pi2.Complete.Alg.block_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.Alg.block_value

/-- info: 'Pi2.Complete.Alg.blockTail_claims_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.Alg.blockTail_claims_honest

end
