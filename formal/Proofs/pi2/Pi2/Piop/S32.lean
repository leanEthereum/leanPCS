module

public import Pi2.Piop.Identity
public import Pi2.Piop.Runs
public import Pi2.Piop.Cells
import Mathlib.Tactic.Ring

/-!
# Rows of 32: the verifier's pushes at the cells are `P_v(t)`

`crates/leanvm/rec/src/pi2/verifier.rs`, rows of 32 or more: the groups by formula relative to their role
(`Formula.shifted`), each group's indicators by runs (`atT`, `Pi2.Piop.Runs.atT_group`). **The pushes' fraction at the
cells is `P_v(t)`** (`pushPoly_eval_rows`), which the block fold's identity at `t` takes (`Pi2.Piop.block_identity`).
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

/-- The pairs of a group of `groupsOf c` are the circuit's, of the shape `PairShape`, within `maxLogRows`. -/
theorem groupsOf_pairs_shaped {c : Circuit} (S : Shape c) {g : Group} (hg : g ∈ groupsOf c) {p : Nat}
    (hp : p ∈ g.pairs) : p < c.pairs.size ∧
      PairShape c.logN c.logRow (c.pairs.getD p default).logRows (c.pairs.getD p default).firstRow
        (c.pairs.getD p default).role ∧ (c.pairs.getD p default).logRows ≤ (VerifierSpec.of c).maxLogRows := by
  obtain ⟨hlt, -, -⟩ := groupsOf_key c hg hp
  refine ⟨hlt, S.shaped p hlt, ?_⟩
  have := logRows_le_maxLogRows c hlt
  rwa [← pairAt_eq c hlt] at this

/-- **A group's pairs are told apart by block and role**: two pairs of a group of `groupsOf c` with the same block key
and the same role are equal (`Shape.onePair`: one pair at a position). -/
theorem groupsOf_pairs_inj {c : Circuit} (S : Shape c) {g : Group} (hg : g ∈ groupsOf c) :
    ∀ p ∈ g.pairs, ∀ q ∈ g.pairs, blockKey c p = blockKey c q →
      (c.pairs.getD p default).role = (c.pairs.getD q default).role → p = q := by
  intro p hp q hq hk hr
  obtain ⟨hpl, hps, -⟩ := groupsOf_pairs_shaped S hg hp
  obtain ⟨hql, -, -⟩ := groupsOf_pairs_shaped S hg hq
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

/-- **A group's entry of `at_t`** (rows of 32 or more, `at_t`'s groups the map `G` of `groupsOf c`): if a group's
denominator is nonzero, so is every pair's `d_p`, and its fraction is `Σ_(p ∈ g) 1/d_p` (`atT_group`). -/
theorem groupsOf_atT_entry {c : Circuit} (S : Shape c) (hrel : 5 ≤ c.logRow) (scalars : Array E) (alpha gamma t : E)
    {G : Group → Option E × E} (hG : (atT (VerifierSpec.of c) scalars alpha gamma t).groups = (groupsOf c).map G)
    {g : Group} (hg : g ∈ groupsOf c) (hD : (G g).2 ≠ 0) :
    (∀ p ∈ g.pairs, pairDen c t p ≠ 0) ∧
      (G g).1.getD 1 / (G g).2 = (g.pairs.map fun p ↦ (pairDen c t p)⁻¹).sum := by
  obtain ⟨gi, hgi, rfl⟩ := List.mem_iff_getElem.mp hg
  have hentry : (atT (VerifierSpec.of c) scalars alpha gamma t).groups.getD gi default = G (groupsOf c)[gi] := by
    rw [hG, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hgi]; rfl
  have hwf := groupsOf_wf c _ hg
  have hden : ((atT (VerifierSpec.of c) scalars alpha gamma t).groups.getD gi default).2 ≠ 0 := by
    rw [hentry]; exact hD
  obtain ⟨h1, h2⟩ := atT_group cantorOK c S.logN_le_ext hrel scalars alpha gamma t hgi
    (fun p hp ↦ groupsOf_pairs_shaped S hg hp) (groupsOf_pairs_inj S hg) hwf.1 hwf.2 hden
  rw [hentry] at h2
  exact ⟨h1, h2⟩

/-- **Every pair of the circuit is in a group** of `groupsOf c` (the groups' sum of the pair's indicator is one). -/
theorem exists_group_of_pair (c : Circuit) {i : Nat} (hi : i < c.pairs.size) : ∃ g ∈ groupsOf c, i ∈ g.pairs := by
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

/-- **A group's value at the cells** (rows of 32 or more): with the cells `w(t + ω_x)`, a group of `groupsOf c`'s
formula at the cells shifted by its role, plus the cell `0`, is `e_i(t) + w(t)` for each of its pairs `i`. -/
theorem groupsOf_value {c : Circuit} (S : Shape c) (hrel : 5 ≤ c.logRow) (wP : E[X]) (gammas : Nat → E) (t : E)
    (v : Array E) (hcells : ∀ x < 2 ^ c.logRow, at! v x = wP.eval (t + omega x)) {g : Group} (hg : g ∈ groupsOf c)
    {i : Nat} (hi : i ∈ g.pairs) :
    g.formula.eval (fun x ↦ at! v (x ^^^ g.role)) gammas + at! v 0 = (exprPoly c wP gammas i).eval t + wP.eval t := by
  have hv0 : at! v 0 = wP.eval t := by rw [hcells 0 (Nat.two_pow_pos _), omega_zero, add_zero]
  obtain ⟨hlt, hkey, -⟩ := groupsOf_key c hg hi
  have hk : (g.role, g.formula) = (0, (formulaAt c i).shifted c.pairs[i].role) := by
    rw [hkey]; unfold pairKey formulaAt; rw [pairAt_eq c hlt]; simp only [ge_iff_le]; rw [ite_eq_left hrel]
  simp only [Prod.mk.injEq] at hk
  rw [hv0, eval_exprPoly, hk.1, hk.2, pairAt_eq c hlt, Formula_eval_shifted]
  refine congrArg (· + wP.eval t) (Formula_eval_congr _ (fun x hx ↦ ?_) gammas)
  have hx' := S.inRow i hlt x hx
  have hrole := (S.shaped i hlt).role
  rw [pairAt_eq c hlt] at hrole
  simp only [Nat.xor_zero]
  exact hcells _ (Nat.xor_lt_two_pow hx' hrole)

/-- **S32's pushes' fraction is `P_v(t)`**: with the cells `w(t + ω_x)` and its denominator nonzero, `P_v(t) = v_0 +
w_m(t) · A/B`, `A/B` the pushes at the cells with `at_t`'s run fractions. -/
theorem pushPoly_eval_rows {c : Circuit} (S : Shape c) (hrel : 5 ≤ c.logRow) (wP : E[X]) (scalars : Array E)
    (alpha gamma t : E) (v : Array E) (hcells : ∀ x < 2 ^ c.logRow, at! v x = wP.eval (t + omega x))
    (hden : (pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) scalars alpha gamma t) v).2 ≠ 0) :
    (pushPoly c wP (gammasOf (VerifierSpec.of c) gamma)).eval t = wP.eval t + sq^[c.logN] t *
      ((pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) scalars alpha gamma t) v).1 /
        (pushesAtCells (VerifierSpec.of c) (atT (VerifierSpec.of c) scalars alpha gamma t) v).2) := by
  have hgroups : (VerifierSpec.of c).groups = groupsOf c := rfl
  obtain ⟨G, hG⟩ := atT_groups_map c hrel scalars alpha gamma t
  set gammas := gammasOf (VerifierSpec.of c) gamma
  set value : Group → E := fun g ↦ g.formula.eval (fun x ↦ at! v (x ^^^ g.role)) gammas + at! v 0
  set V : Group → E := fun g ↦ match (G g).1 with | none => value g | some n => n * value g
  set D : Group → E := fun g ↦ (G g).2
  -- the pushes' fraction folds the groups' fractions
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
      (G g).1.getD 1 / (G g).2 = (g.pairs.map fun p ↦ (pairDen c t p)⁻¹).sum :=
    fun g hg ↦ groupsOf_atT_entry S hrel scalars alpha gamma t hG hg (hD g hg)
  obtain ⟨-, hsum⟩ := fractionOf_foldl_addFraction (groupsOf c) V D hD
  rw [hsum]
  have hpd : ∀ i < c.pairs.size, pairDen c t i ≠ 0 := fun i hi ↦ by
    obtain ⟨g, hg, hig⟩ := exists_group_of_pair c hi
    exact (hrun g hg).1 i hig
  have hval : ∀ g ∈ groupsOf c, ∀ i ∈ g.pairs, value g = (exprPoly c wP gammas i).eval t + wP.eval t :=
    fun g hg i hi ↦ groupsOf_value S hrel wP gammas t v hcells hg hi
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

/-- info: 'Pi2.Piop.pushPoly_eval_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.pushPoly_eval_rows

/-- `at_t`'s public side is `public_side`'s. -/
theorem atT_public (spec : VerifierSpec) (scalars : Array E) (alpha gamma t : E) :
    ((atT spec scalars alpha gamma t).cNum, (atT spec scalars alpha gamma t).cDen) =
      publicSide spec scalars alpha (gammasOf spec gamma) := by
  unfold atT gammasOf
  dsimp only

/-- The last digit of `t` is `S^m(t)`. -/
theorem digits_back (t : E) (m : Nat) : (digits t m).back! = sq^[m] t := by
  rw [digits_eq, Array.back!, getElem!_pos _ _ (by simp)]
  simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, List.size_toArray, List.length_map,
    List.length_range, Nat.add_sub_cancel]

end Pi2.Piop

end
