module

public import Pi2.Complete.Algebra.BlockClaims
public import Pi2.Complete.Algebra.BadT

/-!
# π2's algebra on the block fold: the tail accepts off the degenerate challenges

The deployed tail requires `solve = t C_d B p₀ ≠ 0` and `quotient_claim`'s product nonzero. Off `alphaBad` and `tBad`:

* `blockTail_den_ne`: **the pushes' denominator `B` is nonzero where `Z_V` is**, conversely to `Pi2.Piop.atT_group`:
  `B` is the product of the groups' entries of `at_t` (`pushesWeighted_den_ne`), each the product of its runs'
  denominators, each the product of its coset's `Ẑ_s(t + ω_base) + γ(role)` (`runDen_coset`), each a pair's
  denominator `d_p` (`blockRuns_den_ne`), nonzero off `V_m` (`pairDen_ne`);
* `blockTail_exists_honest`: on the honest coefficients and half row, with `x ≠ 1` and the first cell `u₀(x)` nonzero
  (`p₀ = (1 + x) u₀(x)`), the tail returns a reduction (its `σ(t)` solved back to the true one, where the check holds).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi2 Pi2.Piop Pi2.Sound

local notation "sq" => QuotientSecurity.sq

/-! ## The pushes' denominator -/

/-- **The runs' denominators are nonzero** when every pair's is, the pairs' denominators `D p = A + γ(role)`. -/
theorem blockRuns_den_ne {all : List (List Nat × List Nat)}
    (hall : ∀ e ∈ all, e.1 = spanPoints e.2 ∧ (spanPoints e.2).Nodup) (g : Nat → K)
    (hg0 : g 0 = 0) (hg : ∀ a b, g (a ^^^ b) = g a + g b) (A : E) (D : Nat → E) :
    ∀ (fuel : Nat) (left : List (Nat × Nat)), (∀ e ∈ left, D e.2 = A + kE (g e.1)) →
      (∀ e ∈ left, D e.2 ≠ 0) → ∀ run ∈ blockRuns all g fuel left, runDen D run ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro left _ _ run hrun; simp [blockRuns] at hrun
  | succ fuel ih =>
    intro left hD hne run hrun
    cases left with
    | nil => simp [blockRuns] at hrun
    | cons e rest =>
      rw [blockRuns_cons] at hrun
      obtain ⟨hk, hspan, -⟩ := runFind_spec hall (e :: rest) (List.mem_map_of_mem List.mem_cons_self)
      generalize (runFind all (e :: rest)).getD (e.1, []) = kb at hk hspan hrun
      obtain ⟨k, basis⟩ := kb
      simp only at hk hspan hrun
      rcases List.mem_cons.mp hrun with rfl | hrun
      · cases hf : (e :: rest).find? (fun x ↦ decide (x.1 = k)) with
        | none =>
          obtain ⟨e', he', hek⟩ := List.mem_map.mp hk
          exact absurd (decide_eq_true hek) (by simpa using List.find?_eq_none.mp hf e' he')
        | some e' =>
          have he' := List.mem_of_find?_eq_some hf
          have hek : e'.1 = k := by simpa using List.find?_some hf
          simp only [Option.map_some, Option.getD_some]
          rw [runDen_coset g hg0 hg A D k e'.2 basis (by rw [hD e' he', hek])]
          refine List.prod_ne_zero fun h0 ↦ ?_
          obtain ⟨y, hy, hy0⟩ := List.mem_map.mp h0
          obtain ⟨z, hz, hzk⟩ := List.mem_map.mp (hspan y hy)
          exact hne z hz (by rw [hD z hz, hzk]; exact hy0)
      · exact ih _ (fun e he ↦ hD e (List.mem_filter.mp he).1) (fun e he ↦ hne e (List.mem_filter.mp he).1) run hrun

theorem getD_snd_eq_accDen (x : Option (Option E × E)) : (x.getD (none, 1)).2 = accDen x := by
  cases x <;> rfl

/-- **Every group's entry of `at_t` has a nonzero denominator where `Z_V` is** (rows of 32 or more). -/
theorem atT_groups_den_ne {c : Circuit} (S : Shape c) (hrel : 5 ≤ c.logRow) (scalars : Array E) (alpha gamma : E)
    {t : E} (ht : sq^[c.logN] t ≠ 0) : ∀ e ∈ (atT (VerifierSpec.of c) scalars alpha gamma t).groups, e.2 ≠ 0 := by
  have hm := S.logN_le_ext
  intro e he
  rw [atT_groups, specOf_runs c hrel, indicatorRuns_eq, List.map_map] at he
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
  simp only [Function.comp, getD_snd_eq_accDen]
  rw [(foldl_atStep _ t _ none).1, accDen, one_mul]
  refine List.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨run, hrun, hrun0⟩ := List.mem_map.mp h0
  obtain ⟨x, hx, hrx⟩ := List.mem_flatMap.mp hrun
  have hshape : ∀ p ∈ g.pairs, p < c.pairs.size ∧
      PairShape c.logN c.logRow (c.pairs.getD p default).logRows (c.pairs.getD p default).firstRow
        (c.pairs.getD p default).role ∧ (c.pairs.getD p default).logRows ≤ (VerifierSpec.of c).maxLogRows := by
    intro p hp
    obtain ⟨hlt, -, -⟩ := groupsOf_key c hg hp
    refine ⟨hlt, S.shaped p hlt, ?_⟩
    have := logRows_le_maxLogRows c hlt
    rwa [← pairAt_eq c hlt] at this
  have hleft_mem : ∀ e, e ∈ blockLeft c g x → ∃ p ∈ g.pairs, blockKey c p = x ∧
      e = ((c.pairs.getD p default).role, p) := by
    intro e he
    rw [blockLeft, List.mem_mergeSort, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    obtain ⟨hp, hk⟩ := List.mem_filter.mp hp
    exact ⟨p, hp, by simpa [blockKey, Prod.ext_iff] using hk, rfl⟩
  obtain ⟨px, hpx, hkx⟩ : ∃ p ∈ g.pairs, blockKey c p = x := by
    rw [groupKeys, List.mem_mergeSort, List.mem_eraseDups] at hx
    exact List.mem_map.mp hx
  have hsr : x.2 ≤ c.logN - c.logRow := by
    have := (hshape px hpx).2.1.s_le
    rw [← hkx]
    show (c.pairs.getD px default).logRows ≤ _
    omega
  refine blockRuns_den_ne (subspaces_spec c.logRow) (gammaAt c x.2) (gammaAt_zero c hsr)
    (gammaAt_xor cantorOK c hsr) (zHat c.logRow x.2 (t + omega (x.1 * 2 ^ c.logRow)))
    (specDen (VerifierSpec.of c) t) _ _ ?_ ?_ run hrx hrun0
  · intro e he
    obtain ⟨p, hp, hk, rfl⟩ := hleft_mem e he
    obtain ⟨hps, hshp, hmax⟩ := hshape p hp
    rw [specDen_split cantorOK c hm t hps hshp hmax]
    have hk' : (c.pairs.getD p default).firstRow = x.1 ∧ (c.pairs.getD p default).logRows = x.2 := by
      rw [← hk]; exact ⟨rfl, rfl⟩
    rw [hk'.1, hk'.2]
  · intro e he
    obtain ⟨p, hp, -, rfl⟩ := hleft_mem e he
    exact pairDen_ne S ht (hshape p hp).1

/-- A fold each of whose steps adds a fraction of denominator `d x`: its denominator is the product. -/
theorem fractionOf_foldl_den' {ι : Type} (l : List ι) (F : Option (E × E) → ι → Option (E × E)) (d : ι → E)
    (hF : ∀ acc x, ∃ v, F acc x = addFraction acc v (d x)) (acc : Option (E × E)) :
    (fractionOf (l.foldl F acc)).2 = (fractionOf acc).2 * (l.map d).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, ← mul_assoc]
    congr 1
    obtain ⟨v, hv⟩ := hF acc x
    rw [hv]
    cases acc with
    | none => simp [addFraction, fractionOf]
    | some p => obtain ⟨a, b⟩ := p; simp [addFraction, fractionOf]

theorem mem_of_mem_zipIdx {β : Type} : ∀ (l : List β) (n : Nat) (x : β × Nat), x ∈ l.zipIdx n → x.1 ∈ l
  | [], _, _, h => by simp at h
  | y :: l, n, x, h => by
    rw [List.zipIdx_cons] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx l (n + 1) x h)

/-- **The pushes' weighted fraction has a nonzero denominator** when every group's entry of `at_t` has (`κ` empty). -/
theorem pushesWeighted_den_ne {c : Circuit} (hk : c.kappa = []) (at_ : AtT) (p q : Array E) (k : E)
    (h : ∀ e ∈ at_.groups, e.2 ≠ 0) : (pushesWeighted (VerifierSpec.of c) at_ p q k).2 ≠ 0 := by
  have hκ : (VerifierSpec.of c).kappa = [] := by
    show kappaTerms c = []
    unfold kappaTerms; rw [hk]; rfl
  unfold pushesWeighted kappaShareWeighted
  dsimp only
  rw [hκ, List.foldl_nil, fractionOf_foldl_den' _ _ (fun x ↦ x.1.2.2) ?_]
  · simp only [fractionOf, Option.getD_none, one_mul]
    refine List.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨⟨⟨g, e⟩, gi⟩, hx, hx0⟩ := List.mem_map.mp h0
    exact h e (List.of_mem_zip (mem_of_mem_zipIdx _ 0 _ hx)).2 hx0
  · rintro acc ⟨⟨g, n, d⟩, gi⟩
    exact ⟨_, rfl⟩

/-- **The block tail's pushes' denominator is nonzero where `Z_V` is.** -/
theorem blockTail_den_ne {c : Circuit} (S : Shape c) (hrel : 5 ≤ c.logRow) (head : Head) (x : E) (b : Array E)
    (ht : sq^[c.logN] head.t ≠ 0) : (BlockTail.of (VerifierSpec.of c) head x b).den ≠ 0 :=
  pushesWeighted_den_ne S.noKappa _ _ _ _ (atT_groups_den_ne S hrel _ _ _ ht)

/-! ## The tail accepts -/

/-- **The first atom** on the line: `p₀ = (1 + μ) u₀(μ)`, `u₀` the line's first cell. -/
theorem lineTail_p0 (spec : VerifierSpec) (head : Head) (a : ℕ → E) (μ : E) :
    (lineTail spec head a μ).p0 = (1 + μ) * (lineCellPoly spec head a 0).eval μ := by
  obtain ⟨hus, huv⟩ := lineTail_u spec head a μ
  rw [BlockTail.p0, show (lineTail spec head a μ).p = (blockAtoms (lineTail spec head a μ).u μ).1 from rfl,
    (blockAtoms_spec _ μ).2.2, hus, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), huv 0 (by positivity)]
  unfold halfWeight
  rw [ite_eq_left (by positivity)]

/-- **The line's first cell at `μ = 0` is `W(t)`**, on the honest fold values. -/
theorem lineCell0_eval_zero {c : Circuit} (hrm : c.logRow ≤ c.logN) (h16 : minLogStack ≤ c.logN)
    (hext : c.logN ≤ extBasis) (hr : 1 ≤ c.logRow) (w : Array K) (head : Head) :
    (lineCellPoly (VerifierSpec.of c) head (at! (foldValues (foldInputsOf c w head.t)).toArray) 0).eval 0 =
      (wPoly c.logN w).eval head.t := by
  have hpos : 0 < 2 ^ c.logRow := Nat.two_pow_pos _
  have h := foldCell_half (at! (foldValues (foldInputsOf c w head.t)).toArray) (digits head.t c.logN) hr hpos
  rw [ite_eq_left (Nat.two_pow_pos _), add_zero] at h
  have hc : mleAt c.logRow (at! (foldValues (foldInputsOf c w head.t)).toArray)
      (fun l ↦ at! (digits head.t c.logN) l + omega (0 >>> l)) = (wPoly c.logN w).eval head.t := by
    have h0 := cell_eq hrm hext (tableOf (wTable c w)) head.t hpos
    rw [omega_zero, add_zero] at h0
    rw [wPoly_eq_table h16 w, ← h0]
    refine mleAt_congr _ (fun k hk ↦ ?_) _
    rw [foldValues_honest hrm h16 w head.t hk]
  rw [← hc, h]
  unfold lineCellPoly
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero]
  rfl

/-- **Off `alphaBad` and `tBad`, `quotient_claim`'s product is nonzero** at the true `σ(t)`, for any nonzero
pushes' denominator. -/
theorem quotientAll_ne {c : Circuit} (S : Shape c) (h16 : minLogStack ≤ c.logN) (h24 : c.logN ≤ 24) {α t : E}
    (hα : α ∉ alphaBad c) (ht : t ∉ tBad c α) {den cDen : E} (hden : den ≠ 0) (hcd : cDen ≠ 0) :
    quotientAll (digits t c.logN) α t ((sigmaPoly c).eval t) den cDen ≠ 0 := by
  have hP := tPoly_eval_ne S h16 h24 hα ht
  unfold tPoly chPoly at hP
  simp only [Polynomial.eval_mul, Polynomial.eval_add, eval_C, eval_X, QuotientSecurity.digitPoly_eval] at hP
  have hZ : sq^[c.logN] t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hP))
  unfold quotientAll
  simp only
  rw [show at! (digits t c.logN) ((digits t c.logN).size - 1) = sq^[c.logN] t from topDigit_digits t c.logN]
  have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hP))
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hP)
  have h3 := right_ne_zero_of_mul hP
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hZ h1) h2) hden) hcd) h3

/-- `Z_V(t) ≠ 0` off `alphaBad` and `tBad`. -/
theorem zv_ne_of_tBad {c : Circuit} (S : Shape c) (h16 : minLogStack ≤ c.logN) (h24 : c.logN ≤ 24) {α t : E}
    (hα : α ∉ alphaBad c) (ht : t ∉ tBad c α) : sq^[c.logN] t ≠ 0 := by
  have hP := tPoly_eval_ne S h16 h24 hα ht
  unfold tPoly at hP
  simp only [Polynomial.eval_mul, QuotientSecurity.digitPoly_eval] at hP
  exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hP))

set_option maxHeartbeats 800000 in
/-- **The block tail accepts the honest coefficients and half row** off `alphaBad`, `tBad`, `μ = 1` and the root of
the line's first cell: `solve = t C_d B p₀ ≠ 0`, so `σ(t)` is solved back to the true one (where the check holds),
and `quotient_claim`'s product is nonzero there. -/
theorem blockTail_exists_honest {c : Circuit} (S : Shape c) (hrel : 5 ≤ c.logRow) (h16 : minLogStack ≤ c.logN)
    (h24 : c.logN ≤ 24) (hd : (VerifierSpec.of c).blockDiagonal = true) (w : Array K) (head : Head) (cs : List E)
    (μ ρ : E)
    (hP : cubicOf cs = blockPoly (VerifierSpec.of c) (tailHeadOf head.scalars head.alpha head.gamma head.t)
      (at! (foldValues (foldInputsOf c w head.t)).toArray) (sigmaAt (foldInputsOf c w head.t)))
    (hα : head.alpha ∉ alphaBad c) (ht : head.t ∉ tBad c head.alpha) (hμ : μ ≠ 1)
    (hu : (lineCellPoly (VerifierSpec.of c) head (at! (foldValues (foldInputsOf c w head.t)).toArray) 0).eval μ ≠ 0) :
    ∃ red, blockTail (VerifierSpec.of c) head cs μ
      (bArray (at! (foldValues (foldInputsOf c w head.t)).toArray) (2 ^ (c.logRow - 1))
        (at! (digits head.t c.logN) (c.logRow - 1) + μ)) ρ = some red := by
  set spec := VerifierSpec.of c with hspec
  have hsr : spec.logRow = c.logRow := rfl
  set x := foldInputsOf c w head.t with hx
  set a := at! (foldValues x).toArray with ha
  set σ := sigmaAt x with hσdef
  set head' := tailHeadOf head.scalars head.alpha head.gamma head.t with hhead'
  set b := bArray a (2 ^ (c.logRow - 1)) (at! (digits head.t c.logN) (c.logRow - 1) + μ) with hb
  have hr1 : 1 ≤ spec.logRow := by rw [hsr]; omega
  have hrole : ∀ g ∈ spec.groups, g.role = 0 := groupsOf_role c hrel
  set tl := BlockTail.of spec head μ b with htl
  have htl' : tl = lineTail spec head' a μ := rfl
  have hZ := zv_ne_of_tBad S h16 h24 hα ht
  -- the factors of `solve`
  have hne_t : head.t ≠ 0 := t_ne_zero_of_digits (mm := c.logN) (by
    rw [show at! (digits head.t c.logN) ((digits head.t c.logN).size - 1) = sq^[c.logN] head.t from
      topDigit_digits head.t c.logN]; exact hZ)
  have hne_d : tl.den ≠ 0 := blockTail_den_ne S hrel head μ b hZ
  have hcDen : tl.at_.cDen = (publicSide spec head.scalars.toArray head.alpha (gammasOf spec head.gamma)).2 :=
    congrArg Prod.snd (atT_public spec head.scalars.toArray head.alpha head.gamma head.t)
  have hne_c : tl.at_.cDen ≠ 0 := by rw [hcDen]; exact publicSide_den_ne hα _ _
  have hp0 : tl.p0 ≠ 0 := by
    rw [htl', lineTail_p0 spec head' a μ]
    refine mul_ne_zero (fun h0 ↦ hμ ?_) hu
    exact (CharTwo.add_eq_zero.mp h0).symm
  have hK : head.t * tl.at_.cDen * tl.den * tl.p0 ≠ 0 := by simp [hne_t, hne_d, hne_c, hp0]
  -- the check holds at the true `σ(t)`, so the solved value is it
  have hline : lastOf cs μ = tl.xCoefficient head.t σ * tl.p0 + tl.yCoefficient * tl.num := by
    unfold lastOf
    rw [← cubicOf_eval, hP, (blockPoly_spec head' a σ hd hrole hr1).2, htl']
    rfl
  have hsol : tl.solved head.t (lastOf cs μ) = σ :=
    (blockSolved_eq_iff head.t tl.at_.cDen tl.den tl.p0 tl.yCoefficient tl.num (lastOf cs μ) σ hK).mpr hline
  have hall : quotientAll tl.at_.w head.alpha head.t σ tl.den tl.at_.cDen ≠ 0 := by
    rw [hσdef, sigmaAt_honest c w head.t]
    exact quotientAll_ne S h16 h24 hα ht hne_d hne_c
  have e : blockTail spec head cs μ b ρ = blockFinish spec head (thetaOf cs) tl μ b ρ σ := by
    unfold blockTail
    dsimp only
    have hs : ¬tl.solve head.t = 0 := hK
    rw [← htl, ite_eq_right hs, hsol]
  rw [e]
  unfold blockFinish
  unfold quotientOpt
  rw [ite_eq_right hall]
  exact ⟨_, rfl⟩

end Pi2.Complete.Alg

/-- info: 'Pi2.Complete.Alg.blockTail_den_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.Alg.blockTail_den_ne

/-- info: 'Pi2.Complete.Alg.blockTail_exists_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.Alg.blockTail_exists_honest

end
