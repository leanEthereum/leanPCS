module

public import Pi2.Sound.Good

/-!
# S32's chain: the sumcheck, then the identity

**`sumcheck_satAll`**: at challenges outside the bad sets, where the sumcheck's reduction accepted (`sumcheckTail`)
and π2's claims hold (`W`'s two, the setup's, `Q`'s), π2's relation with every public term holds. The setup's claim
is `σ(t)`, and the deployed tail solves exactly it (`sumcheckTail_eq_some_iff`), so the last round checks at the true
`σ(t)`; `W`'s two claims are `ĝ(r_1) = g_1 e(r_1)`, `ĝ(r_2) = g_2 e(r_2)` of the true fold values, so the last round's
running sum is `F̂` at the point (`last_good`); no round's challenge being bad, round `0`'s `Θ` is `F̂`'s sum over the
cube (`init_good`), which is `X v_0 + Y A(v)` at the true cells (`Pi2.Piop.s32_theta`); so `I(t) = 0`
(`Pi2.Piop.s32_identity`), and as for D8t the relation.
-/

@[expose] public section

namespace Pi2.Sound

open Finset Polynomial LeanVM.Parameters Spec.Pi2 Pi2.Piop LeanVM.Protocol.Verifier

variable (inst : Instance)

local notation "sq" => QuotientSecurity.sq

/-! ## The rounds -/

theorem partialState_succ (vars : ℕ) (first : List E) (msgs : List (E × E)) (xs : List E) (i : ℕ) :
    partialState vars first msgs xs (i + 1) =
      roundStep vars i (partialState vars first msgs xs i) (msgOf msgs i) (xs.getD i 0) := by
  unfold partialState
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem partialState_take (vars : ℕ) (first : List E) (msgs : List (E × E)) (xs : List E) :
    ∀ i j, i ≤ j → partialState vars first (msgs.take j) (xs.take j) i = partialState vars first msgs xs i
  | 0, _, _ => rfl
  | i + 1, j, h => by
    rw [partialState_succ, partialState_succ, partialState_take vars first msgs xs i j (by omega)]
    have hm : msgOf (msgs.take j) i = msgOf msgs i := by
      unfold msgOf
      split
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
      · rfl
    have hx : (xs.take j).getD i 0 = xs.getD i 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
    rw [hm, hx]

/-- **No bad challenge, a good end**: the start is good. -/
theorem init_good (f : (ℕ → E) → E) (vars : ℕ) (first : List E) (msgs : List (E × E)) (xs : List E)
    (hx : ∀ i < vars, ¬ (¬ Good f vars i (partialState vars first msgs xs i) ∧
      Good f vars (i + 1) (roundStep vars i (partialState vars first msgs xs i) (msgOf msgs i) (xs.getD i 0))))
    (hend : Good f vars vars (partialState vars first msgs xs vars)) :
    Good f vars 0 (partialState vars first msgs xs 0) := by
  have : ∀ k ≤ vars, Good f vars (vars - k) (partialState vars first msgs xs (vars - k)) := by
    intro k hk
    induction k with
    | zero => simpa using hend
    | succ k ih =>
      have hk' := ih (by omega)
      by_contra hbad
      have i_eq : vars - (k + 1) + 1 = vars - k := by omega
      refine hx (vars - (k + 1)) (by omega) ⟨hbad, ?_⟩
      rw [← partialState_succ, i_eq]
      exact hk'
  simpa using this vars le_rfl

/-! ## The claims at a point of `r` coordinates, then `t`'s digits -/

theorem witnessPoint_gen (rho : List E) (t : E) {m r : ℕ} (hr : r ≤ m) (hm : minLogStack ≤ m)
    (hrho : rho.length = r) :
    padded (rho ++ ((digits t m).toList.drop r).take (m - r)) (stackVars m).1 =
      (List.range m).map fun l ↦ if l < r then rho.getD l 0 else sq^[l] t := by
  unfold padded stackVars
  simp only [digits_eq, max_eq_left hm, List.toList_toArray]
  rw [digits_drop_take t hr]
  have hlen : (rho ++ (List.range (m - r)).map fun l ↦ sq^[r + l] t).length = m := by simp [hrho]; omega
  rw [hlen, Nat.sub_self, List.replicate_zero, List.append_nil]
  refine List.ext_getElem (by simp [hrho]; omega) fun i h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h2
  by_cases hi : i < r
  · rw [List.getElem_append_left (by rw [hrho]; exact hi)]
    simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < rho.length by omega)]
  · rw [List.getElem_append_right (by rw [hrho]; omega)]
    simp only [List.getElem_map, List.getElem_range, hi, ite_false, hrho]
    congr 1
    omega

/-- **`W`'s claim at `ρ⃗`, then `t`'s digits**, is the true fold values' extension at `ρ⃗`. -/
theorem witness_claim_mle {n m r : ℕ} (hn : n = m) (hr : r ≤ m) (hm : minLogStack ≤ m) (W : Vector K (2 ^ n))
    (rho : List E) (hrho : rho.length = r) (t : E) :
    multilinearEval (W.toList.map ofK) (padded (rho ++ ((digits t m).toList.drop r).take (m - r)) (stackVars m).1) =
      mleAt r (foldValues m r (tableOf W.toList) t) (fun l ↦ rho.getD l 0) := by
  subst hn
  rw [witnessPoint_gen rho t hr hm hrho, multilinearEval_eq_mleAt W _ (by simp)]
  have hsplit := mleAt_split r (tableOf W.toList)
    (fun l ↦ ((List.range n).map fun l ↦ if l < r then rho.getD l 0 else sq^[l] t).getD l 0) (n - r)
  rw [show r + (n - r) = n by omega] at hsplit
  rw [hsplit]
  refine Eq.trans (mleAt_congr _ (fun k _ ↦ ?_) _) (mleAt_congr_x _ _ fun l hl ↦ ?_)
  · unfold foldValues
    refine mleAt_congr_x _ _ fun l hl ↦ ?_
    simp [List.getD_eq_getElem?_getD, show r + l < n by omega]
  · simp [List.getD_eq_getElem?_getD, show l < n by omega, hl]

theorem foldl_one_add (l : List E) :
    l.foldl (fun acc x ↦ acc * (1 + x)) 1 = ∏ i ∈ range l.length, (1 + l.getD i 0) := by
  have h : ∀ (a : E), l.foldl (fun acc x ↦ acc * (1 + x)) a = a * ∏ i ∈ range l.length, (1 + l.getD i 0) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      intro a
      rw [List.foldl_cons, ih, List.length_cons, prod_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring
  rw [h, one_mul]

/-- **A true cell**: the fold values' extension at `y(x)` is `w(t + ω_x)`. -/
theorem cell_eq {m r : ℕ} (hrow : r ≤ m) (hext : m ≤ extBasis) (A : ℕ → E) (t : E) {x : ℕ} (hx : x < 2 ^ r) :
    mleAt r (foldValues m r A t) (fun l ↦ at! (digits t m) l + omega (x >>> l)) = (mlePoly m A).eval (t + omega x) := by
  have hxe : x < 2 ^ extBasis := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (hrow.trans hext))
  have hsq : ∀ j, sq^[j] (t + omega x) = sq^[j] t + omega (x >>> j) := fun j ↦ by
    rw [QuotientSecurity.sq_iterate_add, sq_iterate_omega cantorOK j hxe]
  rw [eval_mlePoly]
  have hsplit := mleAt_split r A (fun l ↦ sq^[l] (t + omega x)) (m - r)
  rw [show r + (m - r) = m by omega] at hsplit
  rw [hsplit]
  refine Eq.trans (b := mleAt r (foldValues m r A t) fun l ↦ sq^[l] (t + omega x))
    (mleAt_congr_x _ _ fun l hl ↦ ?_) (mleAt_congr _ (fun k _ ↦ ?_) _)
  · rw [hsq, at!, digits_getD _ _ (by omega)]
  · unfold foldValues
    refine mleAt_congr_x _ _ fun l _ ↦ ?_
    have h0 : x >>> (r + l) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hsq, h0, omega_zero, add_zero]

/-! ## The tail -/

/-- **What the tail returns**: `Q`'s claim behind its check, `W`'s two claims, the setup's. -/
theorem finish_fields {spec : VerifierSpec} {head : Head} {theta : E} {tl : Tail} {g1 g2 sigma : E} {red : Reduced}
    (h : sumcheckFinish spec head theta tl g1 g2 sigma = some red) :
    quotientOpt tl.at_.w head.alpha head.t sigma tl.den tl.at_.cDen
        (fun z _ _ cH ↦ z * cH * tl.at_.cNum * tl.den + theta) = some red.quotient ∧
      red.witness = (padded (tl.r1 ++ (tl.at_.w.toList.drop spec.logRow).take (spec.logN - spec.logRow))
        (stackVars spec.logN).1, g1 * tl.e1) ∧
      red.witness2 = some (padded (tl.r2 ++ (tl.at_.w.toList.drop spec.logRow).take (spec.logN - spec.logRow))
        (stackVars spec.logN).1, g2 * tl.e2) ∧
      red.setup = (padded (tl.at_.w.toList.take spec.logN) (stackVars spec.logN).2.2, sigma) := by
  unfold sumcheckFinish at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨hq, rfl, rfl, rfl⟩

theorem quotientOpt_some {w : Array E} {alpha t sigmaT den cDen : E} {num1 : E → E → E → E → E} {q : Spec.Pi2.Claim}
    (h : quotientOpt w alpha t sigmaT den cDen num1 = some q) :
    quotientAll w alpha t sigmaT den cDen ≠ 0 ∧ q = quotientPure w alpha t sigmaT den cDen num1 := by
  unfold quotientOpt at h
  split at h
  · cases h
  · rename_i hall
    exact ⟨hall, (Option.some.inj h).symm⟩

theorem getD_take (l : List E) {r i : ℕ} (hi : i < r) : (l.take r).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]

theorem getD_drop (l : List E) (r i : ℕ) : (l.drop r).getD i 0 = l.getD (r + i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_toList (a : Array E) (i : ℕ) : a.toList.getD i 0 = a.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_toList]

/-- **S32's chain**: off the bad sets, the sumcheck's reduction accepted and π2's claims holding, π2's relation
holds. -/
theorem sumcheck_satAll (hf : Facts inst) (hrel : 5 ≤ inst.circuit.logRow) (head : Head) (first : List E)
    (msgs : List (E × E)) (xs : List E) (g1 g2 : E) (red : Reduced) (W : WWords inst) (Q : QWords inst)
    (htail : sumcheckTail (VerifierSpec.of inst.circuit) head (first.getD 1 0 + first.getD 2 0)
        (partialState (2 * inst.circuit.logRow) first msgs xs (2 * inst.circuit.logRow)).2.2
        (partialState (2 * inst.circuit.logRow) first msgs xs (2 * inst.circuit.logRow)).2.1 g1 g2 = some red)
    (hW1 : Holds W red.witness) (hW2 : ∀ c, red.witness2 = some c → Holds W c)
    (hS : Holds (setupWords inst.circuit) red.setup) (hQ : Holds Q red.quotient)
    (h1 : ¬ badSets.alpha inst head.scalars W head.alpha)
    (h2 : ¬ badSets.gamma inst head.scalars W head.alpha head.gamma)
    (h3 : ¬ badSets.t inst head.scalars W head.alpha head.gamma Q head.t)
    (hx : ∀ i < 2 * inst.circuit.logRow, ¬ badSets.x inst head.scalars W head.alpha head.gamma Q head.t i first
      (msgs.take i) (xs.take i) (xs.getD i 0)) :
    SatAll inst.circuit (sigmaOf inst) head.scalars (wPolyOf inst W) := by
  have hm16 : minLogStack ≤ inst.circuit.logN := hf.logN_ge
  have hr : inst.circuit.logRow ≤ inst.circuit.logN := by have := hf.logRow; have := hf.logN_ge; omega
  have hext : inst.circuit.logN ≤ extBasis := hf.shape.logN_le_ext
  set r := inst.circuit.logRow with hrdef
  set m := inst.circuit.logN with hmdef
  set vars := 2 * r with hvars
  set spec := VerifierSpec.of inst.circuit with hspec
  set pointX := (partialState vars first msgs xs vars).2.2 with hpX
  set last := (partialState vars first msgs xs vars).2.1 with hlast
  set theta := first.getD 1 0 + first.getD 2 0 with htheta
  have hsize : pointX.size = vars := partialState_size _ _ _ _ _
  set sigma := red.setup.2 with hsig
  -- the tail at the solved `σ(t)`
  obtain ⟨hread, -, -⟩ := (sumcheckTail_eq_some_iff spec head theta pointX last g1 g2 sigma red).mp ⟨htail, rfl⟩
  unfold sumcheckTailRead at hread
  dsimp only at hread
  split at hread
  swap
  · cases hread
  rename_i hcheck
  set tl := Tail.of spec head pointX g1 g2 with htl
  obtain ⟨hq, hwit, hwit2, hset⟩ := finish_fields hread
  simp only [show spec.logN = m from rfl, show spec.logRow = r from rfl] at hwit hwit2 hset
  have hw : tl.at_.w = digits head.t m := rfl
  -- the setup's claim: `σ(t)`
  have hσ : sigma = (sigmaPolyOf inst).eval head.t := by
    rw [sigmaPolyOf, ← setup_claim_eval_of (setupVars inst hf) hm16 (setupWords inst.circuit) head.t]
    have := hS
    unfold Holds at this
    rw [hset, hw] at this
    exact this.symm
  -- `W`'s claims: `ĝ(x_i) = g_i e(x_i)`
  set a := foldValues m r (tableOf W.toList) head.t with ha
  have hr1 : tl.r1.length = r := by
    show (pointX.toList.take r).length = r
    rw [List.length_take, Array.length_toList, hsize, hvars, Nat.min_eq_left (by omega)]
  have hr2 : tl.r2.length = r := by
    show (pointX.toList.drop r).length = r
    rw [List.length_drop, Array.length_toList, hsize, hvars]
    omega
  set x1 : ℕ → E := pointOf pointX with hx1
  set x2 : ℕ → E := fun l ↦ pointOf pointX (r + l) with hx2
  have hx1r : ∀ l < r, tl.r1.getD l 0 = x1 l := fun l hl ↦ by
    show (pointX.toList.take r).getD l 0 = _
    rw [getD_take _ hl, getD_toList]; rfl
  have hx2r : ∀ l, tl.r2.getD l 0 = x2 l := fun l ↦ by
    show (pointX.toList.drop r).getD l 0 = _
    rw [getD_drop, getD_toList]; rfl
  have he1 : tl.e1 = e0 r x1 := by
    show tl.r1.foldl (fun acc x ↦ acc * (1 + x)) 1 = _
    rw [foldl_one_add, hr1]
    exact prod_congr rfl fun l hl ↦ by rw [hx1r l (mem_range.mp hl)]
  have he2 : tl.e2 = e0 r x2 := by
    show tl.r2.foldl (fun acc x ↦ acc * (1 + x)) 1 = _
    rw [foldl_one_add, hr2]
    exact prod_congr rfl fun l _ ↦ by rw [hx2r l]
  have hg1 : mleAt r a x1 = g1 * e0 r x1 := by
    have := hW1
    unfold Holds at this
    rw [hwit, hw, witness_claim_mle (witnessVars inst hf) hr hm16 W tl.r1 hr1 head.t, he1] at this
    exact (mleAt_congr_x _ _ fun l hl ↦ (hx1r l hl).symm).trans this
  have hg2 : mleAt r a x2 = g2 * e0 r x2 := by
    have := hW2 _ hwit2
    unfold Holds at this
    rw [hw, witness_claim_mle (witnessVars inst hf) hr hm16 W tl.r2 hr2 head.t, he2] at this
    exact (mleAt_congr_x _ _ fun l _ ↦ (hx2r l).symm).trans this
  -- the last round's form, the same at every point
  set head' := tailHeadOf head.scalars head.alpha head.gamma head.t with hhead'
  obtain ⟨hB0, hD0⟩ := formOf_spec spec head' sigma
  set B := formOf spec head' sigma
  set D := denOf spec head' sigma
  have hpq : tl.p.size = 2 ^ r ∧ tl.q.size = 2 ^ r := by
    refine ⟨?_, ?_⟩
    · show (eqCells _ tl.r1 g1).size = _; rw [eqCells_size cantorOK, hr1]
    · show (eqCells _ tl.r2 g2).size = _; rw [eqCells_size cantorOK, hr2]
  set tl0 := Tail.of spec head' (pointZero r) 0 0 with htl0
  have hpq0 : tl0.p.size = 2 ^ r ∧ tl0.q.size = 2 ^ r := by
    have h0 : (pointZero r).size = 2 * r := by simp [pointZero]
    refine ⟨?_, ?_⟩
    · show (eqCells _ ((pointZero r).toList.take r) 0).size = _
      rw [eqCells_size cantorOK, List.length_take, Array.length_toList, h0, Nat.min_eq_left (by omega)]
    · show (eqCells _ ((pointZero r).toList.drop r) 0).size = _
      rw [eqCells_size cantorOK, List.length_drop, Array.length_toList, h0, show 2 * r - r = r by omega]
  have hden : tl.den = D := hD0 _ _ hpq.1 hpq.2
  have hden0 : tl0.den = D := hD0 _ _ hpq0.1 hpq0.2
  have hX : tl.xCoefficient head.t sigma = tl0.xCoefficient head.t sigma := by
    unfold Tail.xCoefficient
    rw [hden, hden0]
    rfl
  have hBt : ∀ p q : Array E, p.size = 2 ^ r → q.size = 2 ^ r →
      tl.xCoefficient head.t sigma * at! p 0 + tl.yCoefficient * (pushesBilinear spec tl.at_ p q).1 =
        B.eval (2 ^ r) (at! p) (at! q) := fun p q hp hq ↦ by
    rw [hX]
    exact hB0 p q hp hq
  have hDt : ∀ p q : Array E, p.size = 2 ^ r → q.size = 2 ^ r →
      (pushesBilinear spec tl.at_ p q).2 = D := fun p q hp hq ↦ hD0 p q hp hq
  -- the end is good
  set f := fOf inst W head.scalars head.alpha head.gamma head.t ((sigmaPolyOf inst).eval head.t) with hfdef
  have hfB : f = thetaZ B r (ySum m head.t) a := by rw [hfdef, fOf, ← hσ]
  have hend : Good f vars vars (partialState vars first msgs xs vars) := by
    rw [good_last_iff]
    show last = f x1
    rw [hfB]
    unfold thetaZ
    rw [thetaPoly_last B r _ a x1 x2 g1 g2 hg1 hg2]
    unfold Tail.check at hcheck
    rw [hcheck]
    unfold Tail.e12 Tail.p0
    rw [show tl.num = (pushesBilinear spec tl.at_ tl.p tl.q).1 from rfl, hBt _ _ hpq.1 hpq.2, he1, he2]
    refine congrArg (e0 r x1 * e0 r x2 * ·) (Biaffine.eval_congr B _ (fun c hc ↦ ?_) (fun c hc ↦ ?_))
    · show at! (eqCells _ tl.r1 g1) c = _
      rw [eqCells_eq cantorOK _ _ _ (by rw [hr1]; exact hc), hr1]
      unfold eqY ySum
      congr 1
      refine prod_congr rfl fun l hl ↦ ?_
      rw [hx1r l (mem_range.mp hl),
        show (atT spec head.scalars.toArray head.alpha head.gamma head.t).w = digits head.t m from rfl]
    · show at! (eqCells _ tl.r2 g2) c = _
      rw [eqCells_eq cantorOK _ _ _ (by rw [hr2]; exact hc), hr2]
      unfold eqY ySum
      congr 1
      refine prod_congr rfl fun l _ ↦ ?_
      rw [hx2r l, show (atT spec head.scalars.toArray head.alpha head.gamma head.t).w = digits head.t m from rfl]
  -- no bad round: `Θ` is the sum over the cube
  have hgood0 := init_good f vars first msgs xs (fun i hi hb ↦ hx i hi ⟨hf, hi, by
      rw [partialState_take _ _ _ _ i i le_rfl]; exact hb.1, by
      rw [partialState_take _ _ _ _ i i le_rfl]
      have hm : msgOf (msgs.take i) i = msgOf msgs i := by
        unfold msgOf
        split
        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
        · rfl
      rw [hm]; exact hb.2⟩) hend
  have hΘsum : theta = psum f vars (fun _ ↦ 0) := (good_init_iff f vars first).mp hgood0
  -- the true cells
  set v : Array E := ((List.range (2 ^ r)).map fun c ↦ mleAt r a (ySum m head.t c)).toArray with hv
  have hvs : v.size = 2 ^ r := by simp [hv]
  have hcv : ∀ c < 2 ^ r, at! v c = mleAt r a (fun l ↦ at! (digits head.t m) l + omega (c >>> l)) :=
    fun c hc ↦ by rw [hv, at!_map_range _ _ hc]; rfl
  have hplan : PlanDiag spec tl.at_.gammas := planDiag_of inst.circuit head.gamma hf.groupsInRow
  obtain ⟨hΘ, hden'⟩ := s32_theta spec head pointX g1 g2 sigma theta hsize B D hBt hDt hplan a v hvs hcv
    (by rw [hΘsum, hfB]; rfl)
  have hcells : ∀ x < 2 ^ r, at! v x = (wPolyOf inst W).eval (head.t + omega x) :=
    fun x hx ↦ by rw [hcv x hx]; exact cell_eq hr hext _ head.t hx
  -- `Q`'s claim
  obtain ⟨hall, hqe⟩ := quotientOpt_some hq
  have hQv : red.quotient.2 =
      SlotsValue extScale head.t (sq^[m] head.t)
        (head.t * sq^[m] head.t / ((head.alpha + head.t) * (head.alpha + sigma) + head.t * sq^[m] head.t))
        (head.t * sq^[m] head.t * sq^[m] head.t /
          ((head.alpha + head.t) * (head.alpha + sigma) + head.t * sq^[m] head.t * sq^[m] head.t))
        ((hPolyOf inst Q).eval head.t) ((slotPoly m (tableOf Q.toList) 1).eval head.t)
        ((slotPoly m (tableOf Q.toList) 2).eval head.t) ((gPolyOf inst Q).eval head.t) := by
    have := hQ
    unfold Holds at this
    rw [← this, hqe]
    rw [hw] at hall ⊢
    exact quotient_claim_slots_of (quotientVars inst hf) (by have := hf.logN_ge; omega) hall Q
  have hI := s32_identity hf.shape hrel head pointX g1 g2 theta sigma red (wPolyOf inst W) (sigmaPolyOf inst)
    (hPolyOf inst Q) (slotPoly m (tableOf Q.toList) 1) (slotPoly m (tableOf Q.toList) 2) (gPolyOf inst Q) v hread
    hcells hden' hΘ hσ hQv
  have hI0 : iPolyOf inst head.scalars W head.alpha head.gamma Q = 0 := by
    by_contra hne
    exact h3 ⟨hf, hne, hI⟩
  have hσP : ∀ i < 2 ^ m, (sigmaPolyOf inst).eval (omega i) = omega (sigmaOf inst i) :=
    fun i hi ↦ (sigmaOf_spec inst (hf.sigma i hi)).2
  have hlc : LcAll inst.circuit (sigmaOf inst) head.scalars (wPolyOf inst W) head.alpha head.gamma :=
    lcAll_of_iPoly inst.circuit (sigmaOf inst) head.scalars (wPolyOf inst W) hf.shape hf.tags hσP hI0
      (natDegree_slotPoly_lt _ _ _)
  by_contra hns
  exact not_lcAll_of_good inst.circuit (sigmaOf inst) head.scalars (wPolyOf inst W)
    (fun h ↦ h1 ⟨hf, h⟩) (fun h ↦ h2 ⟨hf, h⟩) hns hlc

end Pi2.Sound

/-- info: 'Pi2.Sound.sumcheck_satAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.sumcheck_satAll

/-- info: 'Pi2.Sound.init_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.init_good

/-- info: 'Pi2.Sound.witness_claim_mle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.witness_claim_mle

end
