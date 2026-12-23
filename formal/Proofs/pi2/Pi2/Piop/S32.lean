module

public import Pi2.Piop.Identity
public import Pi2.Piop.Runs
public import Pi2.Piop.ThetaSpec
public import Pi2.Piop.Solve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# S32: the verifier's pushes and its claim on `Q` are the identity at `t`

`crates/leanvm/rec/src/pi2/verifier.rs`'s `reduce_sumcheck`, rows of 32 or more: the groups by formula relative to
their role (`Formula.shifted`), each group's indicators by runs (`atT`, `Pi2.Piop.Runs.atT_group`). **The pushes'
fraction at the cells is `P_v(t)`** (`pushPoly_eval_sumcheck`), and **with `Θ = X v_0 + Y A(v)` at the true cells
`v` the claim on `Q` is the identity at `t`** (`s32_identity`): `Θ` is what the sumcheck's last round binds
(`Pi2.Piop.Sumcheck.good_last_iff`, `ThetaSpec.tail_check_iff`, `Theta.psum_thetaZ`, `ThetaSpec.pushesBilinear_diag`).
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2 Polynomial

local notation "sq" => QuotientSecurity.sq

/-- A linear form relative to a role reads the cells shifted by it. -/
theorem Lin_eval_shifted (l : Lin) (r : Nat) (cell : Nat → E) (gammas : Nat → E) :
    (⟨l.terms.map fun (k, c) ↦ (k, c ^^^ r), l.constant⟩ : Lin).eval cell gammas =
      l.eval (fun c ↦ cell (c ^^^ r)) gammas := by
  unfold Lin.eval
  rw [List.foldl_map]

/-- **A formula relative to a role** (`shifted`) is the formula on the cells shifted by the role. -/
theorem Formula_eval_shifted (f : Formula) (r : Nat) (cell : Nat → E) (gammas : Nat → E) :
    (f.shifted r).eval cell gammas = f.eval (fun c ↦ cell (c ^^^ r)) gammas := by
  unfold Formula.shifted Formula.eval
  dsimp only
  rw [Lin_eval_shifted, List.foldl_map]
  apply List.foldl_ext
  rintro acc ⟨k, a, b⟩ _
  show acc + k.eval gammas * (⟨a.terms.map fun (k, c) ↦ (k, c ^^^ r), a.constant⟩ : Lin).eval cell gammas *
      (⟨b.terms.map fun (k, c) ↦ (k, c ^^^ r), b.constant⟩ : Lin).eval cell gammas = _
  rw [Lin_eval_shifted, Lin_eval_shifted]

theorem foldl_zipIdx_fst {α β : Type} (F : α → β → α) :
    ∀ (l : List β) (n : Nat) (a : α), (l.zipIdx n).foldl (fun acc p ↦ F acc p.1) a = l.foldl F a
  | [], _, _ => rfl
  | x :: l, n, a => by rw [List.zipIdx_cons, List.foldl_cons, List.foldl_cons]; exact foldl_zipIdx_fst F l _ _

/-- The group entries of `at_t` are a map of the groups (rows of 32 or more). -/
theorem atT_groups_map (c : Circuit) (hrel : 5 ≤ c.logRow) (scalars : Array E) (alpha gamma t : E) :
    ∃ G : Group → Option E × E, (atT (VerifierSpec.of c) scalars alpha gamma t).groups = (groupsOf c).map G := by
  rw [atT_groups, specOf_runs c hrel, indicatorRuns_eq, List.map_map]
  exact ⟨_, rfl⟩

/-- **S32's pushes' fraction is `P_v(t)`**: with the cells `w(t + ω_x)` and its denominator nonzero, `P_v(t) = v_0 +
w_m(t) · A/B`, `A/B` the pushes at the cells with `at_t`'s run fractions. -/
theorem pushPoly_eval_sumcheck {c : Circuit} (S : Shape c) (hrel : 5 ≤ c.logRow) (wP : E[X]) (scalars : Array E)
    (alpha gamma t : E) (v : Array E) (hcells : ∀ x < 2 ^ c.logRow, at! v x = wP.eval (t + omega x))
    (hden : (pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) scalars alpha gamma t) v).2 ≠ 0) :
    (pushPoly c wP (gammasOf (VerifierSpec.of c) gamma)).eval t = wP.eval t + sq^[c.logN] t *
      ((pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) scalars alpha gamma t) v).1 /
        (pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) scalars alpha gamma t) v).2) := by
  have hgroups : (VerifierSpec.of c).groups = groupsOf c := rfl
  obtain ⟨G, hG⟩ := atT_groups_map c hrel scalars alpha gamma t
  set gammas := gammasOf (VerifierSpec.of c) gamma
  have hv0 : at! v 0 = wP.eval t := by rw [hcells 0 (Nat.two_pow_pos _), omega_zero, add_zero]
  set value : Group → E := fun g ↦ g.formula.eval (fun x ↦ at! v (x ^^^ g.role)) gammas + at! v 0
  set V : Group → E := fun g ↦ match (G g).1 with | none => value g | some n => n * value g
  set D : Group → E := fun g ↦ (G g).2
  have hfrac : pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) scalars alpha gamma t) v =
      fractionOf ((groupsOf c).foldl (fun acc g ↦ addFraction acc (V g) (D g)) none) := by
    unfold pushesAtCells
    dsimp only
    rw [kappaShare_of_nil S.noKappa, hG, hgroups]
    exact congrArg fractionOf ((foldl_zipIdx_fst (fun acc (x : Group × (Option E × E)) ↦ addFraction acc
      (match x.2.1 with | none => value x.1 | some n => n * value x.1) x.2.2) _ 0 none).trans
      (foldl_zip_map _ G (groupsOf c) none))
  rw [hfrac] at hden ⊢
  have hD : ∀ g ∈ groupsOf c, D g ≠ 0 := by
    have := fractionOf_foldl_den (groupsOf c) V D none
    rw [this] at hden
    simp only [fractionOf, Option.getD_none, one_mul] at hden
    exact fun g hg ↦ ne_zero_of_prod_ne_zero hden _ (List.mem_map_of_mem hg)
  -- each group's runs: its pairs' denominators nonzero, its fraction the sum of `1/d_p`
  have hrun : ∀ g ∈ groupsOf c, (∀ p ∈ g.pairs, pairDen c t p ≠ 0) ∧
      (G g).1.getD 1 / (G g).2 = (g.pairs.map fun p ↦ (pairDen c t p)⁻¹).sum := by
    intro g hg
    obtain ⟨gi, hgi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hentry : (atT (VerifierSpec.of c) scalars alpha gamma t).groups.getD gi default = G (groupsOf c)[gi] := by
      rw [hG, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hgi]; rfl
    have hwf := groupsOf_wf c _ hg
    have hshape : ∀ p ∈ (groupsOf c)[gi].pairs, p < c.pairs.size ∧
        PairShape c.logN c.logRow (c.pairs.getD p default).logRows (c.pairs.getD p default).firstRow
          (c.pairs.getD p default).role ∧ (c.pairs.getD p default).logRows ≤ (VerifierSpec.of c).maxLogRows := by
      intro p hp
      obtain ⟨hlt, -, -⟩ := groupsOf_key c hg hp
      refine ⟨hlt, S.shaped p hlt, ?_⟩
      have := logRows_le_maxLogRows c hlt
      rwa [← pairAt_eq c hlt] at this
    have hdist : ∀ p ∈ (groupsOf c)[gi].pairs, ∀ q ∈ (groupsOf c)[gi].pairs, blockKey c p = blockKey c q →
        (c.pairs.getD p default).role = (c.pairs.getD q default).role → p = q := by
      intro p hp q hq hk hr
      obtain ⟨hpl, hps, -⟩ := hshape p hp
      obtain ⟨hql, -, -⟩ := hshape q hq
      simp only [blockKey, Prod.mk.injEq] at hk
      have hpos : (c.pairs.getD p default).firstRow * 2 ^ c.logRow + (c.pairs.getD p default).role < 2 ^ c.logN := by
        have h1 := hps.rows
        have h2 := hps.role
        have h3 := hps.width
        have h4 : 1 ≤ 2 ^ (c.pairs.getD p default).logRows := Nat.one_le_two_pow
        have h5 : 2 ^ c.logN = 2 ^ (c.logN - c.logRow) * 2 ^ c.logRow := by rw [← pow_add]; congr 1; omega
        rw [h5]
        nlinarith
      refine S.onePair _ hpos p hpl q hql ⟨0, Nat.two_pow_pos _, by simp [pairAt]⟩ ⟨0, Nat.two_pow_pos _, ?_⟩
      simp only [pairAt, Nat.add_zero]
      rw [← hk.1, ← hr]
    have hden' : ((atT (VerifierSpec.of c) scalars alpha gamma t).groups.getD gi default).2 ≠ 0 := by
      rw [hentry]; exact hD _ hg
    obtain ⟨h1, h2⟩ := atT_group cantorOK c S.logN_le_ext hrel scalars alpha gamma t hgi hshape hdist hwf.1 hwf.2 hden'
    rw [hentry] at h2
    exact ⟨h1, h2⟩
  obtain ⟨-, hsum⟩ := fractionOf_foldl_addFraction (groupsOf c) V D hD
  rw [hsum]
  have hpd : ∀ i < c.pairs.size, pairDen c t i ≠ 0 := by
    intro i hi
    obtain ⟨g, hg, hig⟩ : ∃ g ∈ groupsOf c, i ∈ g.pairs := by
      by_contra hall
      push Not at hall
      have hone := sum_groupsOf c (fun x ↦ if x = i then (1 : E) else 0)
      rw [← finset_sum_range_eq, Finset.sum_ite_eq' (Finset.range c.pairs.size) i (fun _ ↦ (1 : E)),
        ite_eq_left (Finset.mem_range.mpr hi)] at hone
      have h0 : gsum (groupsOf c) (fun x ↦ if x = i then (1 : E) else 0) = 0 := by
        unfold gsum
        refine List.sum_eq_zero fun y hy ↦ ?_
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
        refine List.sum_eq_zero fun z hz ↦ ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        rw [ite_eq_right (fun (hxi : x = i) ↦ hall g hg (hxi ▸ hx))]
      rw [h0] at hone
      exact zero_ne_one hone
    exact (hrun g hg).1 i hig
  have hval : ∀ g ∈ groupsOf c, ∀ i ∈ g.pairs, value g = (exprPoly c wP gammas i).eval t + wP.eval t := by
    intro g hg i hi
    obtain ⟨hlt, hkey, -⟩ := groupsOf_key c hg hi
    have hk : (g.role, g.formula) = (0, (formulaAt c i).shifted c.pairs[i].role) := by
      rw [hkey]; unfold pairKey formulaAt; rw [pairAt_eq c hlt]; simp only [ge_iff_le]; rw [ite_eq_left hrel]
    simp only [Prod.mk.injEq] at hk
    simp only [value]
    rw [hv0, eval_exprPoly, hk.1, hk.2, pairAt_eq c hlt, Formula_eval_shifted]
    refine congrArg (· + wP.eval t) (Formula_eval_congr _ (fun x hx ↦ ?_) gammas)
    have hx' := S.inRow i hlt x hx
    have hrole := (S.shaped i hlt).role
    rw [pairAt_eq c hlt] at hrole
    simp only [Nat.xor_zero]
    exact hcells _ (Nat.xor_lt_two_pow hx' hrole)
  have hgsum : ((groupsOf c).map fun g ↦ V g / D g).sum =
      gsum (groupsOf c) (fun i ↦ ((exprPoly c wP gammas i).eval t + wP.eval t) / pairDen c t i) := by
    unfold gsum
    refine congrArg List.sum (List.map_congr_left fun g hg ↦ ?_)
    have hVD : V g / D g = value g * ((G g).1.getD 1 / (G g).2) := by
      simp only [V, D]
      cases (G g).1 with
      | none => simp only [Option.getD_none]; ring
      | some n => simp only [Option.getD_some]; ring
    rw [hVD, (hrun g hg).2, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    rw [hval g hg i hi, div_eq_mul_inv]
  rw [hgsum, sum_groupsOf, ← finset_sum_range_eq, pushPoly_eval_t c cantorOK S.logN_le_ext S.shaped wP gammas t hpd,
    Finset.mul_sum]
  refine congrArg (wP.eval t + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

/-- info: 'Pi2.Piop.pushPoly_eval_sumcheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.pushPoly_eval_sumcheck

/-- `at_t`'s public side is `public_side`'s. -/
theorem atT_public (spec : VerifierSpec) (scalars : Array E) (alpha gamma t : E) :
    ((atT spec scalars alpha gamma t).cNum, (atT spec scalars alpha gamma t).cDen) =
      publicSide spec scalars alpha (gammasOf spec gamma) := by
  unfold atT gammasOf
  dsimp only

theorem digits_back (t : E) (m : Nat) : (digits t m).back! = sq^[m] t := by
  rw [digits_eq, Array.back!, getElem!_pos _ _ (by simp)]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, List.size_toArray, List.length_map,
    List.length_range, Nat.add_sub_cancel]

/-- **S32: the verifier's claim on `Q`, with `Θ` the true form, is the identity at `t`.** If the tail returns `red`
at `σ(t) = σ` (`sumcheckFinish`, which the deployed tail reaches iff the last round checks: `sumcheckTail_eq_some_iff`),
`Θ = X v_0 + Y A(v)` for the cells `v = w(t + ω_x)` (what the sumcheck binds), `σ` is the setup's and `Q`'s claim reads
its slots at `t`, then `I(t) = 0`. -/
theorem s32_identity {c : Circuit} (S : Shape c) (hrel : 5 ≤ c.logRow) (head : Head) (pointX : Array E)
    (g1 g2 theta sigma : E) (red : Reduced) (wP σP H A0 A1 G : E[X]) (v : Array E)
    (hfin : sumcheckFinish (VerifierSpec.of c) head theta (Tail.of (VerifierSpec.of c) head pointX g1 g2) g1 g2 sigma =
      some red)
    (hcells : ∀ x < 2 ^ c.logRow, at! v x = wP.eval (head.t + omega x))
    (hden : (Tail.of (VerifierSpec.of c) head pointX g1 g2).den =
      (pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) head.scalars.toArray head.alpha head.gamma head.t)
        v).2)
    (hΘ : theta = (Tail.of (VerifierSpec.of c) head pointX g1 g2).xCoefficient head.t sigma * at! v 0 +
      (Tail.of (VerifierSpec.of c) head pointX g1 g2).yCoefficient *
        (pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) head.scalars.toArray head.alpha head.gamma head.t)
          v).1)
    (hσ : sigma = σP.eval head.t)
    (hQ : red.quotient.2 =
      SlotsValue extScale head.t (sq^[c.logN] head.t)
        (head.t * sq^[c.logN] head.t /
          ((head.alpha + head.t) * (head.alpha + sigma) + head.t * sq^[c.logN] head.t))
        (head.t * sq^[c.logN] head.t * sq^[c.logN] head.t /
          ((head.alpha + head.t) * (head.alpha + sigma) + head.t * sq^[c.logN] head.t * sq^[c.logN] head.t))
        (H.eval head.t) (A0.eval head.t) (A1.eval head.t) (G.eval head.t)) :
    (iPoly (QuotientSecurity.digitPoly c.logN) σP wP (pushPoly c wP (gammasOf (VerifierSpec.of c) head.gamma)) H
      (A0 + QuotientSecurity.digitPoly c.logN * A1) G head.alpha
      (cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubOf (VerifierSpec.of c) head.scalars.toArray (gammasOf (VerifierSpec.of c) head.gamma)) head.alpha)).eval
      head.t = 0 := by
  set tl := Tail.of (VerifierSpec.of c) head pointX g1 g2
  set t := head.t
  set α := head.alpha
  set at_ := atT (VerifierSpec.of c) head.scalars.toArray α head.gamma t
  set gammas := gammasOf (VerifierSpec.of c) head.gamma
  set pa := pushesAtCells (VerifierSpec.of c) at_ v
  set ps := publicSide (VerifierSpec.of c) head.scalars.toArray α gammas
  set w := digits t c.logN
  have hw : tl.at_.w = w := rfl
  have hat : tl.at_ = at_ := rfl
  have hps : (at_.cNum, at_.cDen) = ps := atT_public _ _ _ _ _
  have hz : topDigit w = sq^[c.logN] t := topDigit_digits t c.logN
  set Zt := sq^[c.logN] t
  unfold sumcheckFinish at hfin
  obtain ⟨q, hq, hred⟩ := Option.map_eq_some_iff.mp hfin
  have hrq : red.quotient = q := by rw [← hred]
  rw [hrq] at hQ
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
  change (quotientPure w α t sigma tl.den at_.cDen _).2 = _ at hQ
  rw [hval] at hQ
  have hzm : tl.zm = Zt := by
    show (digits t c.logN).back! = Zt
    rw [digits_back]
  have hcNum : at_.cNum = ps.1 := by rw [← hps]
  have hcDen : at_.cDen = ps.2 := by rw [← hps]
  have hn1 : Zt * ((α + t) * (α + sigma)) * tl.at_.cNum * tl.den + theta = Zt * ((α + t) * (α + sigma)) * ps.1 * pa.2 +
        t * ps.2 * (pa.2 * (at! v 0 * (α + sigma) + at! v 0 * (α + t)) + Zt * pa.1 * (α + t)) := by
    have hY : tl.yCoefficient = t * at_.cDen * tl.zm * (α + t) := rfl
    rw [show tl.at_.cNum = at_.cNum from rfl, hΘ, hden, hcNum, hY]
    unfold Tail.xCoefficient
    rw [show tl.at_.cDen = at_.cDen from rfl, hcDen, hden, hzm]
    exact num1_eq _ _ _ _ _ _ _ _ _ _
  rw [hn1, hcDen, hden] at hQ
  have hclaim := qClaim_of_value extScale_ne_zero ht hZ hpd (hcDen ▸ hcd) hy1 hy2 hQ
  rw [publicSide_cOf _ _ _ _ (hcDen ▸ hcd), hv0,
    ← pushPoly_eval_sumcheck S hrel wP head.scalars.toArray α head.gamma t v hcells hpd] at hclaim
  refine iPoly_eval_eq_zero_of_qClaim (vanishing_omega S) ht ?_
  rw [QuotientSecurity.digitPoly_eval, eval_add, eval_mul, QuotientSecurity.digitPoly_eval, ← hσ]
  exact hclaim

/-- info: 'Pi2.Piop.s32_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.s32_identity

/-! ## What the sumcheck binds -/

/-- **The last round's form**: `X p̂_0 + Y A(p̂, q̂)` is biaffine in the cells, and `B` is independent of them
(`pushesBilinear_biaffine`). -/
theorem tail_form (spec : VerifierSpec) (head : Head) (pointX : Array E) (g1 g2 sigma : E) :
    ∃ (B : Biaffine E) (D : E),
      (∀ p q : Array E, p.size = 2 ^ spec.logRow → q.size = 2 ^ spec.logRow →
        (Tail.of spec head pointX g1 g2).xCoefficient head.t sigma * at! p 0 +
          (Tail.of spec head pointX g1 g2).yCoefficient *
            (pushesBilinear spec (Tail.of spec head pointX g1 g2).at_ p q).1 =
          B.eval (2 ^ spec.logRow) (at! p) (at! q)) ∧
      ∀ p q : Array E, p.size = 2 ^ spec.logRow → q.size = 2 ^ spec.logRow →
        (pushesBilinear spec (Tail.of spec head pointX g1 g2).at_ p q).2 = D := by
  obtain ⟨D, N, hN, hpb⟩ := pushesBilinear_biaffine spec (Tail.of spec head pointX g1 g2).at_
  obtain ⟨B, hB⟩ := (((isAffOn_at (2 ^ spec.logRow) 0).left.const_mul
    ((Tail.of spec head pointX g1 g2).xCoefficient head.t sigma)).add
      (hN.const_mul (Tail.of spec head pointX g1 g2).yCoefficient))
  refine ⟨B, D, fun p q hp hq ↦ ?_, fun p q hp hq ↦ by rw [hpb p q hp hq]⟩
  rw [hpb p q hp hq]
  exact hB p q hp hq

/-- **What the sumcheck binds is `Θ = X v_0 + Y A(v)` at the true cells**: if `Θ` is the sum over the cube of
`F̂ = thetaZ B` (the state before round `0` good, `good_init_iff`), `B` the last round's form (`tail_form`), the fold
values `a` (`ĝ` on the cube) giving the cells `v_c = ĝ(y(c))` and the sum plan exact (`PlanDiag`), then `Θ =
X v_0 + Y A(v)` and the tail's `B` is the pushes' denominator at `v`: the hypotheses `hΘ`, `hden` of `s32_identity`. -/
theorem s32_theta (spec : VerifierSpec) (head : Head) (pointX : Array E) (g1 g2 sigma theta : E)
    (hsize : pointX.size = 2 * spec.logRow) (B : Biaffine E) (D : E)
    (hB : ∀ p q : Array E, p.size = 2 ^ spec.logRow → q.size = 2 ^ spec.logRow →
      (Tail.of spec head pointX g1 g2).xCoefficient head.t sigma * at! p 0 +
        (Tail.of spec head pointX g1 g2).yCoefficient *
          (pushesBilinear spec (Tail.of spec head pointX g1 g2).at_ p q).1 =
        B.eval (2 ^ spec.logRow) (at! p) (at! q))
    (hD : ∀ p q : Array E, p.size = 2 ^ spec.logRow → q.size = 2 ^ spec.logRow →
      (pushesBilinear spec (Tail.of spec head pointX g1 g2).at_ p q).2 = D)
    (hplan : PlanDiag spec (Tail.of spec head pointX g1 g2).at_.gammas)
    (a : ℕ → E) (v : Array E) (hv : v.size = 2 ^ spec.logRow)
    (hcells : ∀ c < 2 ^ spec.logRow,
      at! v c = mleAt spec.logRow a (fun l ↦ at! (digits head.t spec.logN) l + omega (c >>> l)))
    (hΘ : theta = psum (thetaZ B spec.logRow (fun c l ↦ at! (digits head.t spec.logN) l + omega (c >>> l)) a)
      (2 * spec.logRow) (fun _ ↦ 0)) :
    theta = (Tail.of spec head pointX g1 g2).xCoefficient head.t sigma * at! v 0 +
        (Tail.of spec head pointX g1 g2).yCoefficient *
          (pushesAtCells spec (Tail.of spec head pointX g1 g2).at_ v).1 ∧
      (Tail.of spec head pointX g1 g2).den = (pushesAtCells spec (Tail.of spec head pointX g1 g2).at_ v).2 := by
  have hdiag := pushesBilinear_diag spec (Tail.of spec head pointX g1 g2).at_ hplan v hv
  have hlen1 : ((pointX.toList.take spec.logRow)).length = spec.logRow := by simp [hsize]; omega
  have hlen2 : ((pointX.toList.drop spec.logRow)).length = spec.logRow := by simp [hsize]; omega
  refine ⟨?_, ?_⟩
  · rw [hΘ, psum_thetaZ, ← hdiag]
    rw [hB v v hv hv]
    exact Biaffine.eval_congr B _ (fun c hc ↦ (hcells c hc).symm) (fun c hc ↦ (hcells c hc).symm)
  · rw [← hdiag, hD v v hv hv]
    have hp : (Tail.of spec head pointX g1 g2).p.size = 2 ^ spec.logRow := by
      show (eqCells _ (pointX.toList.take spec.logRow) g1).size = _
      rw [eqCells_size cantorOK, hlen1]
    have hq : (Tail.of spec head pointX g1 g2).q.size = 2 ^ spec.logRow := by
      show (eqCells _ (pointX.toList.drop spec.logRow) g2).size = _
      rw [eqCells_size cantorOK, hlen2]
    exact hD _ _ hp hq

/-- info: 'Pi2.Piop.s32_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.s32_theta

end Pi2.Piop

end
