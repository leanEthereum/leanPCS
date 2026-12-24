module

public import Pi2.Sound.Algebra
public import Pi2.Sound.Rel
public import Pi2.Sound.Slots
public import Pi2.Piop

/-!
# π2's algebra: the bad sets and D8t's chain

An instance's polynomials (`wPolyOf`, `sigmaPolyOf`, `hPolyOf`, `aPolyOf`, `gPolyOf`: `W`'s and the setup's tables read
at `t`'s digits, `Q`'s slots), the tags `σ` sends the positions to as the setup's polynomial gives them on `V_m`
(`sigmaOf`), and what the bad sets take of an instance (`Facts`). **The bad sets** (`badSets`), each empty off `Facts`:
`α` and `γ` (`Pi2.Sound.Rel`), `t` a root of a nonzero identity polynomial (`iPolyOf`), D8t's `ρ` folding wrong fold
values to the true ones' fold; the block fold's `x` a point where a wrong cubic `P` agrees with the true one
(`Pi2.Piop.blockPoly`, at the true fold values and `σ(t)`), its `ρ` folding a wrong half row to the fold of the true
one (the line `bLine` through the true fold values at `w_(r−1) + x`); their sizes (`card_*`).

**D8t's chain** (`values_satAll`): at challenges outside the bad sets, where the reduction accepted and π2's claims
hold, π2's relation with every public term holds (`SatAll`): `ρ` makes the fold values the true ones, so the cells are
`w(t + ω_x)`; the setup's claim is `σ(t)` (`setup_claim_sigma`); `Q`'s is the slots' (`quotient_value_of`); so
`I(t) = 0` (`Pi2.Piop.d8t_identity`); `t` makes `I = 0`, which gives the state after `α, γ` (`lcAll_of_iPoly`), which
`α, γ` make the relation (`satAll_of_identity`, shared with S32's chain).
-/

@[expose] public section

namespace Pi2.Sound

open Finset Polynomial LeanVM.Parameters Spec.Pi2 Pi2.Piop LeanVM.Protocol.Verifier

local notation "sq" => QuotientSecurity.sq

/-! ## An instance's polynomials -/

variable (inst : Instance)

/-- `W`'s polynomial. -/
noncomputable def wPolyOf (W : WWords inst) : E[X] := mlePoly inst.circuit.logN (tableOf W.toList)

/-- The setup's polynomial, `σ`'s. -/
noncomputable def sigmaPolyOf : E[X] := mlePoly inst.circuit.logN (tableOf (setupWords inst.circuit).toList)

/-- `Q`'s slot `H`. -/
noncomputable def hPolyOf (Q : QWords inst) : E[X] := slotPoly inst.circuit.logN (tableOf Q.toList) 0

/-- `Q`'s `A = A₀ + Z A₁`. -/
noncomputable def aPolyOf (Q : QWords inst) : E[X] :=
  slotPoly inst.circuit.logN (tableOf Q.toList) 1 +
    QuotientSecurity.digitPoly inst.circuit.logN * slotPoly inst.circuit.logN (tableOf Q.toList) 2

/-- `Q`'s slot `G`. -/
noncomputable def gPolyOf (Q : QWords inst) : E[X] := slotPoly inst.circuit.logN (tableOf Q.toList) 3

open Classical in
/-- **The tag of position `i`**, as the setup's polynomial gives it on `V_m`: the `j < 2^36` with `σ(ω_i) = ω_j`. -/
noncomputable def sigmaOf (i : ℕ) : ℕ :=
  if h : ∃ j, j < 2 ^ extBasis ∧ (sigmaPolyOf inst).eval (omega i) = omega j then Nat.find h else 0

/-- When `σ`'s polynomial takes a point at `ω_i`, `sigmaOf` names it. -/
theorem sigmaOf_spec {i : ℕ} (h : ∃ j, j < 2 ^ extBasis ∧ (sigmaPolyOf inst).eval (omega i) = omega j) :
    sigmaOf inst i < 2 ^ extBasis ∧ (sigmaPolyOf inst).eval (omega i) = omega (sigmaOf inst i) := by
  classical
  unfold sigmaOf
  split
  · rename_i h'
    exact Nat.find_spec h'
  · contradiction

/-- **The identity's polynomial** at `α, γ` and `Q`'s slots. -/
noncomputable def iPolyOf (scalars : List E) (W : WWords inst) (α γ : E) (Q : QWords inst) : E[X] :=
  iPoly (QuotientSecurity.digitPoly inst.circuit.logN) (sigmaPolyOf inst) (wPolyOf inst W)
    (pushPoly inst.circuit (wPolyOf inst W) (gammasOf (VerifierSpec.of inst.circuit) γ)) (hPolyOf inst Q)
    (aPolyOf inst Q) (gPolyOf inst Q) α
    (cOf omega (VerifierSpec.of inst.circuit).portTerms.length (tauOf (VerifierSpec.of inst.circuit))
      (pubOf (VerifierSpec.of inst.circuit) scalars.toArray (gammasOf (VerifierSpec.of inst.circuit) γ)) α)

/-! ## The block fold's true values -/

/-- A head of the four values the block fold's tail reads: the public scalars, `α`, `γ`, `t`. -/
def tailHeadOf (scalars : List E) (α γ t : E) : Head := ⟨scalars, [], [], [], [], 0, 0, α, γ, t⟩

/-- The cells' points `y_l(c) = w_l + ω_(c >> l)`. -/
def ySum (m : ℕ) (t : E) : ℕ → ℕ → E := fun c l ↦ at! (digits t m) l + omega (c >>> l)

/-- **The true half row at `x`**: the line through `W`'s fold values at `t` (`bLine`), at `w_(r−1) + x`. -/
noncomputable def lineOf (W : WWords inst) (t x : E) : ℕ → E :=
  bLine (foldValues inst.circuit.logN inst.circuit.logRow (tableOf W.toList) t) (2 ^ (inst.circuit.logRow - 1))
    (at! (digits t inst.circuit.logN) (inst.circuit.logRow - 1) + x)

/-- **The true cubic** of the block fold (`Pi2.Piop.blockPoly`), at `W`'s fold values at `t` and the setup's
`σ(t)`. -/
noncomputable def cubicTrue (W : WWords inst) (scalars : List E) (α γ t : E) : E[X] :=
  blockPoly (VerifierSpec.of inst.circuit) (tailHeadOf scalars α γ t)
    (foldValues inst.circuit.logN inst.circuit.logRow (tableOf W.toList) t) ((sigmaPolyOf inst).eval t)

/-- **What the bad sets take of an instance**: the circuit's shape, `σ` into the tags on `V_m` (read from the setup's
polynomial), the tags below `2^36`, the sizes, the stacks' variables. -/
structure Facts : Prop where
  shape : Shape inst.circuit
  sigma : ∀ i < 2 ^ inst.circuit.logN, ∃ j, j < 2 ^ extBasis ∧ (sigmaPolyOf inst).eval (omega i) = omega j
  tags : ∀ i < 2 ^ inst.circuit.logN,
    sigmaOf inst i ∈ tags (2 ^ inst.circuit.logN) (pubJ inst.circuit) (tauAll inst.circuit)
  tauLt : ∀ j < pubJ inst.circuit, tauAll inst.circuit j < 2 ^ extBasis
  logN_ge : 16 ≤ inst.circuit.logN
  logN_le : inst.circuit.logN ≤ 24
  logRow : inst.circuit.logRow ≤ 5
  pubJ_le : pubJ inst.circuit ≤ 2 ^ 24
  maxGamma_le : inst.circuit.maxGamma ≤ 2 ^ 10
  groupsInRow : ∀ g ∈ (VerifierSpec.of inst.circuit).groups, ∀ x ∈ g.formula.cells, x < 2 ^ inst.circuit.logRow

/-! ## The bad sets -/

open Classical in
/-- **The bad sets**, each empty off `Facts`. -/
noncomputable def badSets : BadSets where
  alpha inst scalars W α := Facts inst ∧ badAlpha inst.circuit (sigmaOf inst) scalars (wPolyOf inst W) α
  gamma inst scalars W α γ := Facts inst ∧ badGamma inst.circuit (sigmaOf inst) scalars (wPolyOf inst W) α γ
  t inst scalars W α γ Q t := Facts inst ∧ iPolyOf inst scalars W α γ Q ≠ 0 ∧
    (iPolyOf inst scalars W α γ Q).eval t = 0
  rho inst _ W _ _ _ t a _ ρ := Facts inst ∧
    (∃ k < 2 ^ inst.circuit.logRow,
      at! a k ≠ foldValues inst.circuit.logN inst.circuit.logRow (tableOf W.toList) t k) ∧
    foldAt inst.circuit.logRow (at! a) ρ =
      foldAt inst.circuit.logRow (foldValues inst.circuit.logN inst.circuit.logRow (tableOf W.toList) t) ρ
  x inst scalars W α γ _ t c x := Facts inst ∧ cubicOf c ≠ cubicTrue inst W scalars α γ t ∧
    (cubicOf c).eval x = (cubicTrue inst W scalars α γ t).eval x
  rhoBlock inst _ W _ _ _ t _ x b ρ := Facts inst ∧
    (∃ j < 2 ^ (inst.circuit.logRow - 1), at! b j ≠ lineOf inst W t x j) ∧
    foldAt (inst.circuit.logRow - 1) (at! b) ρ = foldAt (inst.circuit.logRow - 1) (lineOf inst W t x) ρ

open Classical in
/-- There are at most `2^26` bad `α`. -/
theorem card_alpha (scalars : List E) (W : WWords inst) :
    (univ.filter (badSets.alpha inst scalars W)).card ≤ 2 ^ 26 := by
  by_cases hf : Facts inst
  · have hT := card_tags_le (2 ^ inst.circuit.logN) (pubJ inst.circuit) (tauAll inst.circuit)
    have hN : 2 ^ inst.circuit.logN ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hf.logN_le
    refine (card_le_card fun α hα ↦ ?_).trans ((card_badAlpha_le (sigmaOf inst) scalars (wPolyOf inst W) hf.shape
      hf.tags hf.tauLt ?_).trans ?_)
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hα).2.2⟩
    · rw [E.card]; exact lt_of_le_of_lt hf.maxGamma_le (by norm_num)
    · have := hf.pubJ_le; omega
  · rw [filter_false_of_mem fun α _ h ↦ hf h.1]; exact Nat.zero_le _

open Classical in
/-- There are at most `2^26` bad `γ`. -/
theorem card_gamma (scalars : List E) (W : WWords inst) (α : E) :
    (univ.filter (badSets.gamma inst scalars W α)).card ≤ 2 ^ 26 := by
  by_cases hf : Facts inst
  · refine (card_le_card fun γ hγ ↦ ?_).trans ((card_badGamma_le (sigmaOf inst) scalars (wPolyOf inst W) hf.shape
      hf.tags α).trans ?_)
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hγ).2.2⟩
    · exact hf.maxGamma_le.trans (by norm_num)
  · rw [filter_false_of_mem fun γ _ h ↦ hf h.1]; exact Nat.zero_le _

/-! ## Degrees -/

theorem natDegree_digitPoly_mul_lt {m : ℕ} {p : E[X]} (hp : p.natDegree < 2 ^ m) :
    (QuotientSecurity.digitPoly m * p).natDegree < 2 * 2 ^ m := by
  by_cases h0 : p = 0
  · rw [h0, mul_zero, natDegree_zero]; positivity
  refine lt_of_le_of_lt natDegree_mul_le ?_
  have := QuotientSecurity.natDegree_digitPoly_le (F := E) m
  omega

theorem natDegree_aPolyOf_lt (Q : QWords inst) : (aPolyOf inst Q).natDegree < 2 * 2 ^ inst.circuit.logN := by
  unfold aPolyOf
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (natDegree_digitPoly_mul_lt (natDegree_slotPoly_lt _ _ _)))
  have := natDegree_slotPoly_lt inst.circuit.logN (tableOf Q.toList) 1
  omega

open Classical in
/-- There are at most `2^26 + 1` bad `t`. -/
theorem card_t (scalars : List E) (W : WWords inst) (α γ : E) (Q : QWords inst) :
    (univ.filter (badSets.t inst scalars W α γ Q)).card ≤ 2 ^ 26 + 1 := by
  by_cases hf : Facts inst
  · have hN : 2 ^ inst.circuit.logN ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hf.logN_le
    by_cases hne : iPolyOf inst scalars W α γ Q = 0
    · rw [filter_false_of_mem fun t _ h ↦ h.2.1 hne]; exact Nat.zero_le _
    refine (card_le_card fun t ht ↦ ?_).trans ((card_t_le inst.circuit (wPolyOf inst W) hf.shape
      (natDegree_mlePoly_lt _ _) (natDegree_mlePoly_lt _ _) (natDegree_slotPoly_lt _ _ _) (natDegree_aPolyOf_lt inst Q)
      (natDegree_slotPoly_lt _ _ _) α γ _ hne).trans ?_)
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.2.2⟩
    · omega
  · rw [filter_false_of_mem fun t _ h ↦ hf h.1]; exact Nat.zero_le _

open Classical in
/-- There are at most `2^10` bad `ρ` in D8t. -/
theorem card_rho (scalars : List E) (W : WWords inst) (α γ : E) (Q : QWords inst) (t : E) (a : Array E) (σt : E) :
    (univ.filter (badSets.rho inst scalars W α γ Q t a σt)).card ≤ 2 ^ 10 := by
  by_cases hf : Facts inst
  · by_cases hne : ∃ k < 2 ^ inst.circuit.logRow,
        at! a k ≠ foldValues inst.circuit.logN inst.circuit.logRow (tableOf W.toList) t k
    · refine (card_le_card fun ρ hρ ↦ ?_).trans ((card_foldAt_eq_le _ hne).trans ?_)
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hρ).2.2.2⟩
      · have : 2 ^ inst.circuit.logRow ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) hf.logRow
        omega
    · rw [filter_false_of_mem fun ρ _ h ↦ hne h.2.1]; exact Nat.zero_le _
  · rw [filter_false_of_mem fun ρ _ h ↦ hf h.1]; exact Nat.zero_le _

open Classical in
/-- There are at most `2^10` bad `x`. -/
theorem card_x (scalars : List E) (W : WWords inst) (α γ : E) (Q : QWords inst) (t : E) (c : List E) :
    (univ.filter (badSets.x inst scalars W α γ Q t c)).card ≤ 2 ^ 10 := by
  by_cases hne : cubicOf c ≠ cubicTrue inst W scalars α γ t
  · refine (card_le_card fun x hx ↦ ?_).trans
      ((card_eval_eq_le (cubicOf_natDegree c) (blockPoly_natDegree _ _ _) hne).trans (by norm_num))
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2.2⟩
  · rw [filter_false_of_mem fun x _ h ↦ hne h.2.1]; exact Nat.zero_le _

open Classical in
/-- There are at most `2^10` bad `ρ` in the block fold. -/
theorem card_rhoBlock (scalars : List E) (W : WWords inst) (α γ : E) (Q : QWords inst) (t : E) (c : List E) (x : E)
    (b : Array E) : (univ.filter (badSets.rhoBlock inst scalars W α γ Q t c x b)).card ≤ 2 ^ 10 := by
  by_cases hf : Facts inst
  · by_cases hne : ∃ j < 2 ^ (inst.circuit.logRow - 1), at! b j ≠ lineOf inst W t x j
    · refine (card_le_card fun ρ hρ ↦ ?_).trans ((card_foldAt_eq_le _ hne).trans ?_)
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hρ).2.2.2⟩
      · have : 2 ^ (inst.circuit.logRow - 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by have := hf.logRow; omega)
        omega
    · rw [filter_false_of_mem fun ρ _ h ↦ hne h.2.1]; exact Nat.zero_le _
  · rw [filter_false_of_mem fun ρ _ h ↦ hf h.1]; exact Nat.zero_le _

/-! ## The claims on words of `n` variables -/

/-- `W`'s claim value is the fold at `ρ` of the true fold values at `t`. -/
theorem witness_claim_fold_of {n m r : ℕ} (hn : n = m) (hr : r ≤ m) (hm : minLogStack ≤ m) (W : Vector K (2 ^ n))
    (a : Array E) (rho t : E) :
    multilinearEval (W.toList.map ofK) (witnessByValues a rho (digits t m) r m).1 =
      foldAt r (foldValues m r (tableOf W.toList) t) rho := by
  subst hn
  exact witness_claim_fold hr hm W a rho t

/-- The setup's claim value is its table's polynomial at `t`. -/
theorem setup_claim_eval_of {n m : ℕ} (hn : n = m) (hm : minLogStack ≤ m) (S : Vector K (2 ^ n)) (t : E) :
    multilinearEval (S.toList.map ofK) (padded ((digits t m).toList.take m) (stackVars m).2.2) =
      (mlePoly m (tableOf S.toList)).eval t := by
  subst hn
  exact setup_claim_eval hm S t

/-- `Q`'s claim value is `SlotsValue` at the four slots' polynomials at `t`. -/
theorem quotient_claim_slots_of {n m : ℕ} (hn : n = m + 4) {t alpha sigmaT den cDen : E}
    {num1 : E → E → E → E → E} (hm : 12 ≤ m) (hall : quotientAll (digits t m) alpha t sigmaT den cDen ≠ 0)
    (Q : Vector K (2 ^ n)) :
    multilinearEval (Q.toList.map ofK) (quotientPure (digits t m) alpha t sigmaT den cDen num1).1 =
      SlotsValue extScale t (sq^[m] t)
        (t * sq^[m] t / ((alpha + t) * (alpha + sigmaT) + t * sq^[m] t))
        (t * sq^[m] t * sq^[m] t / ((alpha + t) * (alpha + sigmaT) + t * sq^[m] t * sq^[m] t))
        ((slotPoly m (tableOf Q.toList) 0).eval t) ((slotPoly m (tableOf Q.toList) 1).eval t)
        ((slotPoly m (tableOf Q.toList) 2).eval t) ((slotPoly m (tableOf Q.toList) 3).eval t) := by
  subst hn
  exact quotient_claim_slots hm hall Q

/-! ## The chains' common steps -/

/-- At an instance with `Facts`, `W`'s shape has `logN` variables. -/
theorem witnessVars (hf : Facts inst) : inst.circuit.witnessShape.n = inst.circuit.logN := by
  show max _ _ = _; unfold minLogStack; have := hf.logN_ge; omega

/-- At an instance with `Facts`, the setup's shape has `logN` variables. -/
theorem setupVars (hf : Facts inst) : inst.circuit.setupShape.n = inst.circuit.logN := by
  show max _ _ = _; unfold minLogStack; have := hf.logN_ge; omega

/-- At an instance with `Facts`, `Q`'s shape has `logN + 4` variables. -/
theorem quotientVars (hf : Facts inst) : (quotientShape inst.circuit).n = inst.circuit.logN + 4 := by
  show max _ _ = _; unfold minLogStack; have := hf.logN_ge; omega

/-- **The setup's claim at `t`'s digits is `σ(t)`**, where it holds: its value is the setup's polynomial at `t`. -/
theorem setup_claim_sigma (hf : Facts inst) {t sigma : E} {red : Reduced}
    (hset : red.setup = (padded ((digits t inst.circuit.logN).toList.take inst.circuit.logN)
      (stackVars inst.circuit.logN).2.2, sigma))
    (hS : Holds (setupWords inst.circuit) red.setup) : sigma = (sigmaPolyOf inst).eval t := by
  rw [sigmaPolyOf, ← setup_claim_eval_of (setupVars inst hf) hf.logN_ge (setupWords inst.circuit) t]
  unfold Holds at hS
  rw [hset] at hS
  exact hS.symm

/-- **`Q`'s claim value**, where its claim (`quotientPure` at `t`'s digits, its denominator nonzero) holds, is
`SlotsValue` at `Q`'s four slot polynomials at `t`. -/
theorem quotient_value_of (hf : Facts inst) (Q : QWords inst) {t alpha sigmaT den cDen : E}
    {num1 : E → E → E → E → E} (hall : quotientAll (digits t inst.circuit.logN) alpha t sigmaT den cDen ≠ 0)
    {q : Spec.Pi2.Claim} (hq : q = quotientPure (digits t inst.circuit.logN) alpha t sigmaT den cDen num1)
    (hQ : Holds Q q) :
    q.2 = SlotsValue extScale t (sq^[inst.circuit.logN] t)
      (t * sq^[inst.circuit.logN] t / ((alpha + t) * (alpha + sigmaT) + t * sq^[inst.circuit.logN] t))
      (t * sq^[inst.circuit.logN] t * sq^[inst.circuit.logN] t /
        ((alpha + t) * (alpha + sigmaT) + t * sq^[inst.circuit.logN] t * sq^[inst.circuit.logN] t))
      ((hPolyOf inst Q).eval t) ((slotPoly inst.circuit.logN (tableOf Q.toList) 1).eval t)
      ((slotPoly inst.circuit.logN (tableOf Q.toList) 2).eval t) ((gPolyOf inst Q).eval t) := by
  subst hq
  rw [← hQ]
  exact quotient_claim_slots_of (quotientVars inst hf) (by have := hf.logN_ge; omega) hall Q

/-- **The relation from the identity at `t`**: off the bad `α`, `γ` and `t`, `I(t) = 0` gives π2's relation with
every public term: `I = 0` (`t` not bad), so the state after `α, γ` (`lcAll_of_iPoly`), which `α, γ` not bad make the
relation (`not_lcAll_of_good`). -/
theorem satAll_of_identity (hf : Facts inst) {scalars : List E} {W : WWords inst} {Q : QWords inst} {α γ t : E}
    (h1 : ¬ badSets.alpha inst scalars W α) (h2 : ¬ badSets.gamma inst scalars W α γ)
    (h3 : ¬ badSets.t inst scalars W α γ Q t) (hI : (iPolyOf inst scalars W α γ Q).eval t = 0) :
    SatAll inst.circuit (sigmaOf inst) scalars (wPolyOf inst W) := by
  have hI0 : iPolyOf inst scalars W α γ Q = 0 := by
    by_contra hne
    exact h3 ⟨hf, hne, hI⟩
  have hσP : ∀ i < 2 ^ inst.circuit.logN, (sigmaPolyOf inst).eval (omega i) = omega (sigmaOf inst i) :=
    fun i hi ↦ (sigmaOf_spec inst (hf.sigma i hi)).2
  have hlc : LcAll inst.circuit (sigmaOf inst) scalars (wPolyOf inst W) α γ :=
    lcAll_of_iPoly inst.circuit (sigmaOf inst) scalars (wPolyOf inst W) hf.shape hf.tags hσP hI0
      (natDegree_slotPoly_lt _ _ _)
  by_contra hns
  exact not_lcAll_of_good inst.circuit (sigmaOf inst) scalars (wPolyOf inst W)
    (fun h ↦ h1 ⟨hf, h⟩) (fun h ↦ h2 ⟨hf, h⟩) hns hlc

/-! ## D8t's chain -/

/-- **D8t's chain**: off the bad sets, the reduction accepted and π2's claims holding, π2's relation holds. -/
theorem values_satAll (hf : Facts inst) (hrow : inst.circuit.logRow < 5) (head : Head) (a : Array E)
    (sigmaT rho : E) (W : WWords inst) (Q : QWords inst)
    (hall : valuesAll (VerifierSpec.of inst.circuit) head a sigmaT ≠ 0)
    (hW : Holds W (valuesReduced (VerifierSpec.of inst.circuit) head a sigmaT rho).witness)
    (hS : Holds (setupWords inst.circuit) (valuesReduced (VerifierSpec.of inst.circuit) head a sigmaT rho).setup)
    (hQ : Holds Q (valuesReduced (VerifierSpec.of inst.circuit) head a sigmaT rho).quotient)
    (h1 : ¬ badSets.alpha inst head.scalars W head.alpha)
    (h2 : ¬ badSets.gamma inst head.scalars W head.alpha head.gamma)
    (h3 : ¬ badSets.t inst head.scalars W head.alpha head.gamma Q head.t)
    (h4 : ¬ badSets.rho inst head.scalars W head.alpha head.gamma Q head.t a sigmaT rho) :
    SatAll inst.circuit (sigmaOf inst) head.scalars (wPolyOf inst W) := by
  have hm16 : minLogStack ≤ inst.circuit.logN := hf.logN_ge
  have hr : inst.circuit.logRow ≤ inst.circuit.logN := by have := hf.logRow; have := hf.logN_ge; omega
  have hext : inst.circuit.logN ≤ extBasis := hf.shape.logN_le_ext
  -- `ρ`: the fold values are the true ones
  have hfold := witness_claim_fold_of (witnessVars inst hf) hr hm16 W a rho head.t
  have hW' : foldAt inst.circuit.logRow (foldValues inst.circuit.logN inst.circuit.logRow (tableOf W.toList) head.t) rho =
      foldAt inst.circuit.logRow (at! a) rho := by
    rw [← hfold, ← witnessByValues_value a rho (digits head.t inst.circuit.logN) inst.circuit.logRow inst.circuit.logN]
    exact hW
  have ha : ∀ k < 2 ^ inst.circuit.logRow, at! a k = foldValues inst.circuit.logN inst.circuit.logRow (tableOf W.toList) head.t k := by
    by_contra hne
    push Not at hne
    exact h4 ⟨hf, hne, hW'.symm⟩
  have hcells : ∀ x < 2 ^ inst.circuit.logRow,
      at! (valuesCells (VerifierSpec.of inst.circuit) head a) x = (wPolyOf inst W).eval (head.t + omega x) :=
    fun x hx ↦ valuesCells_eq hr hext _ head a ha hx
  -- the setup's claim and `Q`'s, then `I(t) = 0`
  have hσ := setup_claim_sigma inst hf rfl hS
  have hQv := quotient_value_of inst hf Q (num1 := valuesNum1 (VerifierSpec.of inst.circuit) head a) hall rfl hQ
  exact satAll_of_identity inst hf h1 h2 h3 (d8t_identity hf.shape hrow head a sigmaT rho (wPolyOf inst W)
    (sigmaPolyOf inst) (hPolyOf inst Q) (slotPoly inst.circuit.logN (tableOf Q.toList) 1)
    (slotPoly inst.circuit.logN (tableOf Q.toList) 2) (gPolyOf inst Q) hall hcells hσ hQv)

end Pi2.Sound

/-- info: 'Pi2.Sound.values_satAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.values_satAll

end
