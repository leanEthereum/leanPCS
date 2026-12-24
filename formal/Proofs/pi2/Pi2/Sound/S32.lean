module

public import Pi2.Sound.Good

/-!
# S32's chain: the block fold, then the identity

**`block_satAll`**: at challenges outside the bad sets, where the block fold's reduction accepted (`blockTail`) and
π2's claims hold (`W`'s, the setup's, `Q`'s), π2's relation with every public term holds. The setup's claim is
`σ(t)`, and the deployed tail solves exactly it (`blockTail_eq_some_iff`), so `P(x)` is checked at the true `σ(t)`.
`W`'s claim is the fold at `ρ` of the line through the true fold values at `w_(r−1) + x` (`block_witness_claim`), so,
`ρ` not bad, the half row `b` is that line; then the check is `P(x) = P*(x)` for the true cubic
(`Pi2.Piop.blockTail_check`), so, `x` not bad, `P = P*`, which gives `Θ = X v_0 + Y A(v)` at the true cells
(`Pi2.Piop.block_theta`); so `I(t) = 0` (`Pi2.Piop.block_identity`), and as for D8t the relation.
-/

@[expose] public section

namespace Pi2.Sound

open Finset Polynomial LeanVM.Parameters Spec.Pi2 Pi2.Piop LeanVM.Protocol.Verifier

variable (inst : Instance)

local notation "sq" => QuotientSecurity.sq

/-! ## The groups of rows of 32 -/

/-- **In rows of 32 or more every group has role `0`** (`groupsOf`). -/
theorem groupsOf_role (c : Circuit) (h : 5 ≤ c.logRow) : ∀ g ∈ groupsOf c, g.role = 0 := by
  rw [groupsOf_eq]
  suffices H : ∀ (xs : List (Pair × Nat)) (gs : Array Group), (∀ g ∈ gs.toList, g.role = 0) →
      ∀ g ∈ (xs.foldl (groupStep c) gs).toList, g.role = 0 from H _ _ (by simp)
  intro xs
  induction xs with
  | nil => exact fun _ h ↦ h
  | cons x xs ih =>
    intro gs hgs
    refine ih _ fun g hg ↦ ?_
    obtain ⟨p, index⟩ := x
    unfold groupStep at hg
    simp only [ge_iff_le, h, ↓reduceIte] at hg
    split at hg
    · rename_i i _
      rw [Array.toList_modify] at hg
      rcases mem_modify_of hg with hg' | ⟨hi, rfl⟩
      · exact hgs g hg'
      · exact hgs gs.toList[i] (List.getElem_mem hi)
    · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg' | rfl
      · exact hgs g hg'
      · rfl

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

/-- `W`'s claim's point, the rows' coordinates `ρ, …, ρ^(2^(r−1))` then the digits from `r`. -/
theorem witnessByValues_fst (a : Array E) (rho : E) (w : Array E) (r mm : ℕ) :
    (witnessByValues a rho w r mm).1 =
      padded (((List.range r).map fun l ↦ rho ^ (2 ^ l)) ++ (w.toList.drop r).take (mm - r)) (stackVars mm).1 := by
  unfold witnessByValues
  simp only [rhoSquares_eq]
  rw [rhos_toList]

theorem set_drop_take (L : List E) (v : E) : ∀ (i n : ℕ), i < L.length →
    ((L.set i v).drop i).take (n + 1) = v :: (L.drop (i + 1)).take n := by
  induction L with
  | nil => intro i n h; simp at h
  | cons a L ih =>
    intro i n h
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.set_cons_succ, List.drop_succ_cons]
      exact ih i n (by simpa using h)

/-- **The block fold's claim on `W`** at `(ρ, …, ρ^(2^(r−2)), w_(r−1) + x, w_r, …)` is the fold at `ρ` of the line
through the true fold values at `w_(r−1) + x`. -/
theorem block_witness_claim {n m r : ℕ} (hn : n = m) (hr1 : 1 ≤ r) (hr : r ≤ m) (hm : minLogStack ≤ m)
    (W : Vector K (2 ^ n)) (b : Array E) (rho x t : E) :
    multilinearEval (W.toList.map ofK)
        (witnessByValues b rho ((digits t m).set! (r - 1) (at! (digits t m) (r - 1) + x)) (r - 1) m).1 =
      foldAt (r - 1) (bLine (foldValues m r (tableOf W.toList) t) (2 ^ (r - 1)) (at! (digits t m) (r - 1) + x))
        rho := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set v := at! (digits t m) s + x with hv
  have hset : (((digits t m).set! s v).toList.drop s).take (m - s) =
      v :: ((digits t m).toList.drop (s + 1)).take (m - (s + 1)) := by
    rw [show m - s = (m - (s + 1)) + 1 by omega, Array.toList_set!,
      set_drop_take _ _ _ _ (by rw [Array.length_toList, digits_size]; omega)]
  rw [witnessByValues_fst, hset, ← List.singleton_append, ← List.append_assoc,
    witness_claim_mle hn hr hm W _ (by simp) t, mleAt_succ, foldAt_eq_mleAt]
  have hz : ∀ l < s, (((List.range s).map fun l ↦ rho ^ (2 ^ l)) ++ [v]).getD l 0 = rho ^ (2 ^ l) :=
    fun l hl ↦ by
      rw [List.getD_append _ _ _ _ (by simpa using hl)]
      simp [List.getD_eq_getElem?_getD, hl]
  have hzs : (((List.range s).map fun l ↦ rho ^ (2 ^ l)) ++ [v]).getD s 0 = v := by
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  simp only [hzs]
  rw [mleAt_congr_x s _ hz]
  refine mleAt_congr s (fun j _ ↦ ?_) _
  unfold bLine
  rw [Nat.add_comm j]
  ring

/-! ## The tail -/

/-- **What the tail returns**: `Q`'s claim behind its check, `W`'s claim, the setup's. -/
theorem blockFinish_fields {spec : VerifierSpec} {head : Head} {theta : E} {tl : BlockTail} {x : E} {b : Array E}
    {rho sigma : E} {red : Reduced} (h : blockFinish spec head theta tl x b rho sigma = some red) :
    quotientOpt tl.at_.w head.alpha head.t sigma tl.den tl.at_.cDen
        (fun z _ _ cH ↦ z * cH * tl.at_.cNum * tl.den + theta) = some red.quotient ∧
      red.witness = witnessByValues b rho (tl.at_.w.set! (spec.logRow - 1) (at! tl.at_.w (spec.logRow - 1) + x))
        (spec.logRow - 1) spec.logN ∧
      red.setup = (padded (tl.at_.w.toList.take spec.logN) (stackVars spec.logN).2.2, sigma) := by
  unfold blockFinish at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨hq, rfl, rfl⟩

/-- A claim from `quotientOpt` has nonzero `quotientAll` and is `quotientPure`. -/
theorem quotientOpt_some {w : Array E} {alpha t sigmaT den cDen : E} {num1 : E → E → E → E → E} {q : Spec.Pi2.Claim}
    (h : quotientOpt w alpha t sigmaT den cDen num1 = some q) :
    quotientAll w alpha t sigmaT den cDen ≠ 0 ∧ q = quotientPure w alpha t sigmaT den cDen num1 := by
  unfold quotientOpt at h
  split at h
  · cases h
  · rename_i hall
    exact ⟨hall, (Option.some.inj h).symm⟩

/-- **S32's chain**: off the bad sets, the block fold's reduction accepted and π2's claims holding, π2's relation
holds. -/
theorem block_satAll (hf : Facts inst) (hrel : 5 ≤ inst.circuit.logRow)
    (hd : (VerifierSpec.of inst.circuit).blockDiagonal = true) (head : Head) (c : List E) (x : E) (b : Array E)
    (rho : E) (red : Reduced) (W : WWords inst) (Q : QWords inst)
    (htail : blockTail (VerifierSpec.of inst.circuit) head c x b rho = some red)
    (hW : Holds W red.witness) (hS : Holds (setupWords inst.circuit) red.setup) (hQ : Holds Q red.quotient)
    (h1 : ¬ badSets.alpha inst head.scalars W head.alpha)
    (h2 : ¬ badSets.gamma inst head.scalars W head.alpha head.gamma)
    (h3 : ¬ badSets.t inst head.scalars W head.alpha head.gamma Q head.t)
    (h4 : ¬ badSets.x inst head.scalars W head.alpha head.gamma Q head.t c x)
    (h5 : ¬ badSets.rhoBlock inst head.scalars W head.alpha head.gamma Q head.t c x b rho) :
    SatAll inst.circuit (sigmaOf inst) head.scalars (wPolyOf inst W) := by
  have hm16 : minLogStack ≤ inst.circuit.logN := hf.logN_ge
  have hr : inst.circuit.logRow ≤ inst.circuit.logN := by have := hf.logRow; have := hf.logN_ge; omega
  have hext : inst.circuit.logN ≤ extBasis := hf.shape.logN_le_ext
  set r := inst.circuit.logRow with hrdef
  set m := inst.circuit.logN with hmdef
  set spec := VerifierSpec.of inst.circuit with hspec
  set sigma := red.setup.2 with hsig
  have hr1 : 1 ≤ spec.logRow := by show 1 ≤ r; omega
  have hrole : ∀ g ∈ spec.groups, g.role = 0 := groupsOf_role inst.circuit hrel
  -- the tail at the solved `σ(t)`
  obtain ⟨hread, -⟩ := (blockTail_eq_some_iff spec head c x b rho sigma red).mp ⟨htail, rfl⟩
  unfold blockTailRead at hread
  dsimp only at hread
  split at hread
  swap
  · cases hread
  rename_i hcheck
  set tl := BlockTail.of spec head x b with htl
  obtain ⟨hq, hwit, hset⟩ := blockFinish_fields hread
  simp only [show spec.logN = m from rfl, show spec.logRow = r from rfl] at hwit hset
  have hw : tl.at_.w = digits head.t m := rfl
  -- the setup's claim: `σ(t)`
  have hσ : sigma = (sigmaPolyOf inst).eval head.t := by
    rw [sigmaPolyOf, ← setup_claim_eval_of (setupVars inst hf) hm16 (setupWords inst.circuit) head.t]
    have := hS
    unfold Holds at this
    rw [hset, hw] at this
    exact this.symm
  -- `W`'s claim and `ρ`: the half row is the line through the true fold values
  set a := foldValues m r (tableOf W.toList) head.t with ha
  have hWv : foldAt (r - 1) (at! b) rho = foldAt (r - 1) (lineOf inst W head.t x) rho := by
    have := hW
    unfold Holds at this
    rw [hwit, witnessByValues_value, hw, block_witness_claim (witnessVars inst hf) (by omega) hr hm16 W b rho x
      head.t] at this
    exact this.symm
  have hb : ∀ j < 2 ^ (r - 1), at! b j = lineOf inst W head.t x j := by
    by_contra hne
    push Not at hne
    exact h5 ⟨hf, hne, hWv⟩
  -- `x`: `P` is the true cubic
  set head' := tailHeadOf head.scalars head.alpha head.gamma head.t with hhead'
  have hcheck' : (BlockTail.of spec head' x b).check head'.t (lastOf c x) sigma := hcheck
  have hPx := blockTail_check hd hrole hr1 head' a sigma c x b hb hcheck'
  have hP : cubicOf c = blockPoly spec head' a sigma := by
    by_contra hne
    refine h4 ⟨hf, ?_, ?_⟩
    · rw [cubicTrue, ← hσ]; exact hne
    · rw [cubicTrue, ← hσ]; exact hPx
  -- the true cells, `Θ` and the pushes' denominator
  set v : Array E := ((List.range (2 ^ r)).map fun c ↦ mleAt r a (ySum m head.t c)).toArray with hv
  have hvs : v.size = 2 ^ spec.logRow := by simp [hv]; rfl
  have hcv : ∀ y < 2 ^ spec.logRow,
      at! v y = mleAt spec.logRow a (fun l ↦ at! (digits head.t spec.logN) l + omega (y >>> l)) :=
    fun y hy ↦ by rw [hv, at!_map_range (2 ^ r) _ hy]; rfl
  have hplan : PlanDiag spec (atT spec head'.scalars.toArray head'.alpha head'.gamma head'.t).gammas :=
    planDiag_of inst.circuit head.gamma hf.groupsInRow
  have hΘ' := block_theta hd hrole hr1 head' a sigma hplan v hvs hcv c hP x
  have hden : tl.den = (pushesAtCells spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) v).2 :=
    (blockPoly_theta hd hrole hr1 head' a sigma hplan v hvs hcv x).2 b
  have hdenv : (BlockTail.of spec head' x v).den =
      (pushesAtCells spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) v).2 :=
    (blockPoly_theta hd hrole hr1 head' a sigma hplan v hvs hcv x).2 v
  have hΘ : thetaOf c = tl.xCoefficient head.t sigma * at! v 0 +
      tl.yCoefficient * (pushesAtCells spec (atT spec head.scalars.toArray head.alpha head.gamma head.t) v).1 := by
    rw [hΘ']
    unfold BlockTail.xCoefficient
    rw [hden, hdenv]
    rfl
  have hcells : ∀ y < 2 ^ r, at! v y = (wPolyOf inst W).eval (head.t + omega y) :=
    fun y hy ↦ by rw [hcv y hy]; exact cell_eq hr hext _ head.t hy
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
  have hI := block_identity hf.shape hrel head x b rho (thetaOf c) sigma red (wPolyOf inst W) (sigmaPolyOf inst)
    (hPolyOf inst Q) (slotPoly m (tableOf Q.toList) 1) (slotPoly m (tableOf Q.toList) 2) (gPolyOf inst Q) v hread
    hcells hden hΘ hσ hQv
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

/-- info: 'Pi2.Sound.block_satAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.block_satAll

/-- info: 'Pi2.Sound.block_witness_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.block_witness_claim

/-- info: 'Pi2.Sound.groupsOf_role' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.groupsOf_role

/-- info: 'Pi2.Sound.witness_claim_mle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.witness_claim_mle

end
