module

public import Pi2.Piop.Setting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# D8t: the verifier's pushes and its claim on `Q` are the identity at `t`

`crates/leanvm/rec/src/pi2/verifier.rs`'s `reduce`, D8t (rows below 32, groups by (role, formula)). A group's
indicators summed, `(n, d) ← (1, d_(p_0))`, then `(n x + d, d x)`, is `Σ_p 1/d_p` (`groupFold_spec`); with the groups
partitioning the pairs (`Pi2.Piop.Groups`) **the pushes' fraction is `P_v(t)`**: `P_v(t) = v_0 + w_m(t) · A/B` when the
cells are `w(t + ω_x)` (`pushPoly_eval_values`), its denominator `B` nonzero giving every `d_p ≠ 0`.
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2 Polynomial

local notation "sq" => QuotientSecurity.sq

/-! ## A group's indicators -/

/-- One step of a group's indicator sum (`reduce`'s `(n x + d, d x)`). -/
def gstep (nd : E × E) (x : E) : E × E := (nd.1 * x + nd.2, nd.2 * x)

/-- A group's indicator sum from its denominators (`reduce`). -/
def gfold (dens : List E) : E × E := (dens.drop 1).foldl gstep ((1 : E), dens.headD 0)

theorem groupFold_den : ∀ (l : List E) (n d : E),
    (l.foldl gstep (n, d)).2 = d * l.prod
  | [], _, _ => by simp
  | x :: l, n, d => by rw [List.foldl_cons, gstep, groupFold_den l, List.prod_cons, mul_assoc]

theorem groupFold_div : ∀ (l : List E) (n d : E), d ≠ 0 → (∀ x ∈ l, x ≠ 0) →
    (l.foldl gstep (n, d)).1 / (l.foldl gstep (n, d)).2 =
      n / d + (l.map fun x ↦ 1 / x).sum
  | [], _, _, _, _ => by simp
  | x :: l, n, d, hd, hx => by
    have hx0 := hx x (List.mem_cons_self ..)
    rw [List.foldl_cons, gstep, groupFold_div l _ _ (mul_ne_zero hd hx0) (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)),
      List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    field_simp

/-- **A group's fraction** in `reduce`: nonzero denominator iff the pairs are some and their `d_p` nonzero; then
`n / d = Σ_p 1/d_p`. -/
theorem groupFold_spec (dens : List E) (hd : (gfold dens).2 ≠ 0) :
    (∀ x ∈ dens, x ≠ 0) ∧ (gfold dens).1 / (gfold dens).2 = (dens.map fun x ↦ 1 / x).sum := by
  unfold gfold at hd ⊢
  cases dens with
  | nil => simp at hd
  | cons d0 l =>
    simp only [List.drop_one, List.tail_cons, List.headD_cons] at hd ⊢
    rw [groupFold_den] at hd
    have h0 : d0 ≠ 0 := left_ne_zero_of_mul hd
    have hl := ne_zero_of_prod_ne_zero (right_ne_zero_of_mul hd)
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h0
      · exact hl x hx
    · rw [groupFold_div l 1 d0 h0 hl, List.map_cons, List.sum_cons]

/-! ## The pushes' fraction -/

theorem finset_sum_range_eq (n : Nat) (f : Nat → E) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  show (Multiset.map f (Multiset.range n)).sum = _
  rw [Multiset.range, Multiset.map_coe, Multiset.sum_coe]

/-- A group's denominator list in `reduce`. -/
def groupDens (c : Circuit) (t : E) (g : Group) : List E := g.pairs.map (pairDen c t)

/-- A group's value at the cells in `reduce`: its formula on the cells shifted by its role, plus `v_0`. -/
def groupValue (gammas : Nat → E) (cells : Array E) (g : Group) : E :=
  g.formula.eval (fun x ↦ at! cells (x ^^^ g.role)) gammas + at! cells 0

theorem foldl_zip_map {α : Type} (F : α → Group × (E × E) → α) (gf : Group → E × E) :
    ∀ (l : List Group) (a : α), (l.zip (l.map gf)).foldl F a = l.foldl (fun acc g ↦ F acc (g, gf g)) a
  | [], _ => rfl
  | g :: l, a => by simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]; exact foldl_zip_map F gf l _

/-- **D8t's pushes' fraction is `P_v(t)`**: with the cells `w(t + ω_x)` and its denominator nonzero, `P_v(t) = v_0 +
w_m(t) · A/B`. -/
theorem pushPoly_eval_values {c : Circuit} (S : Shape c) (hrow : c.logRow < 5) (wP : E[X]) (gammas : Nat → E) (t : E)
    (cells : Array E) (hcells : ∀ x < 2 ^ c.logRow, at! cells x = wP.eval (t + omega x))
    (hden : (valuesFraction (VerifierSpec.of c) t gammas cells).2 ≠ 0) :
    (pushPoly c wP gammas).eval t = wP.eval t + sq^[c.logN] t *
      ((valuesFraction (VerifierSpec.of c) t gammas cells).1 / (valuesFraction (VerifierSpec.of c) t gammas cells).2) := by
  have hgroups : (VerifierSpec.of c).groups = groupsOf c := rfl
  have hv0 : at! cells 0 = wP.eval t := by
    rw [hcells 0 (Nat.two_pow_pos _), omega_zero, add_zero]
  -- the fraction as a fold over the groups
  have hfrac : valuesFraction (VerifierSpec.of c) t gammas cells = fractionOf ((VerifierSpec.of c).groups.foldl (fun acc g ↦ addFraction acc
      (if g.pairs.length = 1 then groupValue gammas cells g else (gfold (groupDens c t g)).1 * groupValue gammas cells g)
      (gfold (groupDens c t g)).2) none) := by
    unfold valuesFraction
    dsimp only
    rw [kappaShare_of_nil S.noKappa, foldl_zip_map]
    rfl
  rw [hfrac] at hden ⊢
  set D : Group → E := fun g ↦ (gfold (groupDens c t g)).2
  set N : Group → E := fun g ↦ (gfold (groupDens c t g)).1
  set V : Group → E := fun g ↦
    if g.pairs.length = 1 then groupValue gammas cells g else N g * groupValue gammas cells g
  have hD : ∀ g ∈ (VerifierSpec.of c).groups, D g ≠ 0 := by
    have := fractionOf_foldl_den (VerifierSpec.of c).groups V D none
    rw [this] at hden
    simp only [fractionOf, Option.getD_none, one_mul] at hden
    exact fun g hg ↦ ne_zero_of_prod_ne_zero hden _ (List.mem_map_of_mem hg)
  have hG : ∀ g ∈ (VerifierSpec.of c).groups, (∀ x ∈ groupDens c t g, x ≠ 0) ∧ N g / D g = ((groupDens c t g).map fun x ↦ 1 / x).sum :=
    fun g hg ↦ groupFold_spec _ (hD g hg)
  obtain ⟨-, hsum⟩ := fractionOf_foldl_addFraction (VerifierSpec.of c).groups V D hD
  rw [hsum]
  -- every pair is in a group, so its denominator is nonzero
  have hpd : ∀ i < c.pairs.size, pairDen c t i ≠ 0 := by
    intro i hi
    obtain ⟨g, hg, hig⟩ : ∃ g ∈ (VerifierSpec.of c).groups, i ∈ g.pairs := by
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
        rw [ite_eq_right (fun (hxi : x = i) ↦ hall g (hgroups ▸ hg) (hxi ▸ hx))]
      rw [h0] at hone
      exact zero_ne_one hone
    exact (hG g hg).1 _ (List.mem_map_of_mem hig)
  -- a pair's group value is its formula's
  have hval : ∀ g ∈ (VerifierSpec.of c).groups, ∀ i ∈ g.pairs,
      groupValue gammas cells g = (exprPoly c wP gammas i).eval t + wP.eval t := by
    intro g hg i hi
    obtain ⟨hlt, hkey, -⟩ := groupsOf_key c (hgroups ▸ hg) hi
    have hk : (g.role, g.formula) = (c.pairs[i].role, formulaAt c i) := by
      rw [hkey]; unfold pairKey formulaAt; rw [pairAt_eq c hlt]; simp only [ge_iff_le]; rw [ite_eq_right (by omega)]
    simp only [Prod.mk.injEq] at hk
    unfold groupValue
    rw [hv0, eval_exprPoly, hk.1, hk.2, pairAt_eq c hlt]
    refine congrArg (· + wP.eval t) (Formula_eval_congr _ (fun x hx ↦ ?_) gammas)
    have hx' := S.inRow i hlt x hx
    have hrole := (S.shaped i hlt).role
    rw [pairAt_eq c hlt] at hrole
    exact hcells _ (Nat.xor_lt_two_pow hx' hrole)
  have hgsum : ((VerifierSpec.of c).groups.map fun g ↦ V g / D g).sum =
      gsum (groupsOf c) (fun i ↦ ((exprPoly c wP gammas i).eval t + wP.eval t) / pairDen c t i) := by
    unfold gsum
    rw [← hgroups]
    refine congrArg List.sum (List.map_congr_left fun g hg ↦ ?_)
    have hVN : V g = N g * groupValue gammas cells g := by
      simp only [V]
      split
      · rename_i hlen
        obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hlen
        have : N g = 1 := by simp [N, gfold, groupDens, hi]
        rw [this, one_mul]
      · rfl
    rw [hVN, mul_comm, mul_div_assoc, (hG g hg).2, ← List.sum_map_mul_left, groupDens, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
    simp only [Function.comp, hval g hg i hi]
    ring
  rw [hgsum, sum_groupsOf, ← finset_sum_range_eq, pushPoly_eval_t c S.cantor S.logN_le_ext S.shaped wP gammas t hpd,
    Finset.mul_sum]
  refine congrArg (wP.eval t + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  ring

/-- info: 'Pi2.Piop.pushPoly_eval_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.pushPoly_eval_values

end Pi2.Piop

end
