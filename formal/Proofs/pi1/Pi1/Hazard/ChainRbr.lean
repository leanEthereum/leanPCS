-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.ChainProg
public import Pi1.Sound.Chain.Sound
public import Pi1.Ids.Functionals.ZbNe
public import Pi1.Ids.Checks.Shapes

/-!
# The merge hazard as a chain lost at the start and won at the end

The prefix's chain (`hazardSpec`): π1-rec4's rounds up to the values at `t` laid out as π1's, **no commitment** (no
words are read: the lists are `1`), any label. Its round-by-round state (`hazardR`, statements `Unit`): the opened
transcript has reached `C2`'s round and that round's first challenge `t` is a root of
`Z_bad = (y_0 + X)(y_0 + p_0)` at Flock's point `p` of the rounds before it (`HitOp`). The state is monotone, so the
only round that can turn it is `C2`'s, whose wide draw's first challenge is read off the rate's bytes `8 … 32`: at most
`deg Z_bad · 2^896 ≤ 2^17 · 2^896` rate answers (**`counts_le`**; `Z_bad ≠ 0` and of degree at most `2 · 2^κ` at the
reference shapes, `zBad_ne_zero`, `natDegree_zBad_le`).
-/

@[expose] public section

namespace Pi1.Hazard

open Spec Spec.Pi1 Spec.Field LeanPcs.Semantics Pi1.Rounds Pi1.Sound.Code Pi1.Sound.Link Pi1.Sound.Rate LeanPcs.Field
  Pi1.Sound.Chain Polynomial

/-! ## `Z_bad` at the reference shapes -/

/-- **`Z_bad ≠ 0`** at the reference shapes, at every `p_0` (`Pi1.Ids.zb_ne_zero`'s argument). -/
theorem zBad_ne_zero {shape : Shape} (hs : shape ∈ Security.Pi1.shapes) (p0 : E) : Pi1.Ids.zBad shape p0 ≠ 0 := by
  obtain ⟨h2, hne⟩ := Pi1.Ids.cf_ne_of_shape hs
  have hc : ofK ((((coordinateFunctionals (shape.heights.getD KeccakVm.opSha3 0)).getD 0 #[]).getD 1
      0)) ≠ 0 := by
    intro h
    exact hne (ofK_injective (h.trans (map_zero (algebraMap K E)).symm))
  unfold Pi1.Ids.zBad
  refine mul_ne_zero (fun h ↦ hc ?_) (fun h ↦ hc ?_)
  · have := congrArg (·.coeff 2) h
    simp only [coeff_add, coeff_X, coeff_zero, Pi1.Ids.yP_coeff_two _ _ h2] at this
    simpa using this
  · have := congrArg (·.coeff 2) h
    simp only [coeff_add, coeff_C, coeff_zero, Pi1.Ids.yP_coeff_two _ _ h2] at this
    simpa using this

/-- At the reference shapes `kappa` is at most `15`. -/
theorem kappa_le {shape : Shape} (hs : shape ∈ Security.Pi1.shapes) : kappa shape ≤ 15 := by
  rcases Pi1.shape_cases hs with rfl | rfl
  · rw [Pi1.Ids.kappa_reference]
  · rw [Pi1.Ids.kappa_bench8]; omega

/-- **`Z_bad` has degree at most `2^17`** at the reference shapes. -/
theorem natDegree_zBad_le {shape : Shape} (hs : shape ∈ Security.Pi1.shapes) (p0 : E) :
    (Pi1.Ids.zBad shape p0).natDegree ≤ 2 ^ 17 := by
  unfold Pi1.Ids.zBad
  set r := shape.heights.getD KeccakVm.opSha3 0
  have hr : r ≤ 15 := kappa_le hs
  have hy := Pi1.Ids.natDegree_yP_le (coordinateFunctionals r) 0
  rw [Pi1.size_coordinateFunctionals] at hy
  have h1 : (1 : ℕ) ≤ 2 ^ r := Nat.one_le_two_pow
  have h15 : 2 ^ r ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) hr
  refine (natDegree_mul_le).trans ?_
  have e1 : (Pi1.Ids.yP (coordinateFunctionals r) 0 + X).natDegree ≤ 2 ^ r :=
    (natDegree_add_le _ _).trans (max_le hy (natDegree_X_le.trans h1))
  have e2 : (Pi1.Ids.yP (coordinateFunctionals r) 0 + C p0).natDegree ≤ 2 ^ r :=
    (natDegree_add_le _ _).trans (max_le hy (by rw [natDegree_C]; exact Nat.zero_le _))
  omega

/-! ## The chain and its state -/

/-- **The prefix's chain**: π1-rec4's rounds up to the values at `t`, laid out as π1's, no commitment, any label. -/
def hazardSpec (shape : Shape) : ChainSpec Unit :=
  specOf (preRounds shape) (layout shape) (fun _ ↦ none) (fun _ ↦ some ())

/-- An opened transcript's rounds, their words dropped. -/
def doneOfOp (q : Op Words) : Done := q.map fun x ↦ ((none, x.1.2), x.2)

/-- An opened transcript's round `j`'s challenges (none past its end). -/
def chalsAt (q : Op Words) (j : ℕ) : List E := ((q[j]?).map (·.2)).getD []

/-- **The merge hazard on an opened transcript**: it has reached `C2`'s round, whose first challenge is a root of
`Z_bad` at Flock's point of the rounds before it. -/
def HitOp (shape : Shape) (q : Op Words) : Prop :=
  c2Round shape < q.length ∧ (Pi1.Ids.zBad shape
    ((flockPointE (kappa shape) (doneOfOp (q.take (c2Round shape)))).getD 0 0)).eval
        ((chalsAt q (c2Round shape))[0]!) = 0

/-- **The merge hazard's round-by-round state**: `HitOp` before and after a round's challenges. -/
def hazardR (shape : Shape) : RbrPiop (hazardSpec shape).rounds Unit Words where
  pre _ p _ := HitOp shape p
  post _ p m c := HitOp shape (p ++ [(m, c)])
  pre_post _ _ _ _ _ h := h
  err _ := ⊤
  sound _ _ _ _ _ _ := le_top

/-- The hazard chain's rounds are `preRounds`. -/
theorem hazardSpec_rounds (shape : Shape) : (hazardSpec shape).rounds = preRounds shape := rfl

/-- **The lists are `1`**: no round has a commitment. -/
theorem listBound (shape : Shape) : ListBound (hazardSpec shape) fun _ ↦ 1 :=
  ⟨fun _ ↦ le_rfl, fun k chunk sh cm h ↦ by simp [hazardSpec, specOf] at h⟩

theorem hitOp_append {shape : Shape} {p : Op Words} (hp : c2Round shape < p.length) (x : Op Words) :
    HitOp shape (p ++ x) ↔ HitOp shape p := by
  unfold HitOp chalsAt
  rw [List.take_append_of_le_length hp.le, List.getElem?_append_left hp, List.length_append]
  exact ⟨fun h ↦ ⟨hp, h.2⟩, fun h ↦ ⟨by omega, h.2⟩⟩

theorem hitOp_snoc {shape : Shape} {p : Op Words} (hp : p.length = c2Round shape) (m : Option Words × List E)
    (c : List E) (h : HitOp shape (p ++ [(m, c)])) :
    (Pi1.Ids.zBad shape ((flockPointE (kappa shape) (doneOfOp p)).getD 0 0)).eval (getElem! c 0) = 0 := by
  obtain ⟨-, h⟩ := h
  rwa [List.take_append_of_le_length hp.ge, List.take_of_length_le hp.le, chalsAt, List.getElem?_append_right hp.le,
    hp, Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at h

theorem not_hitOp {shape : Shape} {p : Op Words} (hp : p.length ≤ c2Round shape) : ¬ HitOp shape p :=
  fun ⟨h, _⟩ ↦ by omega

theorem chalsOf_zero {n : ℕ} (hn : 1 ≤ n) (a : RateAns) : (chalsOf n a)[0]! = chalAtRate a 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [chalsOf, List.range_succ_eq_map]

/-- **A polynomial's roots among one challenge**: at most its degree. -/
theorem card_roots_le (Z : Polynomial E) (hZ : Z ≠ 0)
    {d : DecidablePred fun v : Fin 1 → E ↦ Z.eval ((List.ofFn v)[0]!) = 0} :
    (@Finset.filter _ (fun v : Fin 1 → E ↦ Z.eval ((List.ofFn v)[0]!) = 0) d Finset.univ).card ≤ Z.natDegree := by
  refine le_trans ?_ ((Multiset.toFinset_card_le _).trans (card_roots' Z))
  refine Finset.card_le_card_of_injOn (fun v : Fin 1 → E ↦ v 0) (fun v hv ↦ ?_)
    (fun v _ w _ h ↦ _root_.funext fun i ↦ ?_)
  · have := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hZ).mpr (by simpa using this)))
  · rw [Subsingleton.elim i 0]
    exact h

/-- **The rate answers turning the state**: none outside `C2`'s round, at most `2^17 · 2^896` in it. -/
def counts (shape : Shape) (j : ℕ) : ℕ := if j = c2Round shape then 2 ^ 17 * 2 ^ 896 else 0

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- At each round at most `counts shape j` rate answers turn the merge hazard's state true. -/
theorem counts_le {shape : Shape} (hs : shape ∈ Security.Pi1.shapes) :
    ∀ j < (hazardSpec shape).rounds.length, ∀ s p mm, p.length = j →
      {a : RateAns | ¬ (hazardR shape).pre s p mm ∧
        (hazardR shape).post s p mm ((hazardSpec shape).chals j a)}.ncard ≤ counts shape j := by
  intro j _ s p mm hp
  have hempty : ∀ (S : Set RateAns), S = ∅ → S.ncard ≤ counts shape j := fun S h ↦ by
    rw [h, Set.ncard_empty]; exact Nat.zero_le _
  rcases lt_trichotomy j (c2Round shape) with hlt | rfl | hgt
  · refine hempty _ (Set.eq_empty_iff_forall_notMem.mpr fun a ⟨_, h⟩ ↦ not_hitOp ?_ h)
    simp [hp]; omega
  · set Z := Pi1.Ids.zBad shape ((flockPointE (kappa shape) (doneOfOp p)).getD 0 0)
    have hsub : {a : RateAns | ¬ (hazardR shape).pre s p mm ∧
        (hazardR shape).post s p mm ((hazardSpec shape).chals (c2Round shape) a)} ⊆
        {a | (fun v : List E ↦ Z.eval (v[0]!) = 0) (chalsOf 1 a)} := by
      rintro a ⟨-, h⟩
      have h' := hitOp_snoc hp _ _ h
      have hc : (hazardSpec shape).chals (c2Round shape) a = chalsOf 5 a := by
        show drawChals ((layout shape).draw (c2Round shape)) a = _
        rw [(layout_c2 shape).2.2]
        rfl
      rw [hc, chalsOf_zero (by norm_num)] at h'
      show Z.eval ((chalsOf 1 a)[0]!) = 0
      rwa [chalsOf_zero le_rfl]
    have hZ := zBad_ne_zero hs ((flockPointE (kappa shape) (doneOfOp p)).getD 0 0)
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((ncard_chals_le (count := 1) (by norm_num)
      (fun v : List E ↦ Z.eval (v[0]!) = 0) (card_roots_le Z hZ)).trans ?_)
    simp only [counts, ↓reduceIte]
    exact Nat.mul_le_mul (natDegree_zBad_le hs _) (le_of_eq (by norm_num))
  · refine hempty _ (Set.eq_empty_iff_forall_notMem.mpr fun a ⟨h1, h2⟩ ↦ h1 ?_)
    exact (hitOp_append (by omega) _).mp h2

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- **The chain's sum over rounds**: `2^17 · 2^896`. -/
theorem chainSum_le (shape : Shape) :
    chainSum (fun _ ↦ 1) (counts shape) (hazardSpec shape).rounds.length ≤ 2 ^ 17 * 2 ^ 896 := by
  rw [hazardSpec_rounds, length_preRounds]
  unfold chainSum counts
  simp only [List.map_const', List.length_range, List.prod_replicate, one_pow, one_mul]
  rw [Finset.sum_ite_eq' (Finset.range _) (c2Round shape)]
  simp

/-! ## A traced prefix -/

theorem doneOfOp_openedOf (ws : List (Option Words)) (done : Done) :
    doneOfOp (openedOf ws done) = clearRoots done := by
  refine List.ext_getElem (by simp [doneOfOp, openedOf, clearRoots]) fun k h1 h2 ↦ ?_
  simp [doneOfOp, openedOf, clearRoots]

/-- **The hazard read off a transcript is `HitOp` of its opened transcript.** -/
theorem hitOp_of_done (shape : Shape) (done : Done) (hl : done.length = c2Round shape + 2)
    (h : (Pi1.Ids.zBad shape ((hazardOut shape done).2.getD 0 0)).eval (hazardOut shape done).1 = 0) :
    HitOp shape (openedOf [] done) := by
  have hlt : c2Round shape < (openedOf [] done).length := by simp [openedOf, hl]
  refine ⟨hlt, ?_⟩
  have h1 : doneOfOp ((openedOf [] done).take (c2Round shape)) = clearRoots (done.take (c2Round shape)) := by
    unfold doneOfOp clearRoots
    rw [List.map_take, List.map_take]
    congr 1
    exact doneOfOp_openedOf [] done
  have h2 : chalsAt (openedOf [] done) (c2Round shape) = (roundAt done (c2Round shape)).2 := by
    have hlt' : c2Round shape < done.length := by omega
    simp [chalsAt, roundAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt', openedOf]
  rw [h1, h2]
  exact h

/-- **A transcript with the hazard is lost at the start and won at the end.** -/
theorem lostWon_of_hitOp {shape : Shape} : ∀ q : Op Words, HitOp shape q → (hazardR shape).LostWon () q
  | [], h => absurd h.1 (by simp)
  | (m, c) :: rest, h => by
    refine ⟨not_hitOp (by simp), ((m, c) :: rest).dropLast, (((m, c) :: rest).getLast (by simp)).1,
      (((m, c) :: rest).getLast (by simp)).2, (List.dropLast_append_getLast (by simp)).symm, ?_⟩
    show HitOp shape (_ ++ [(_, _)])
    rw [Prod.mk.eta, List.dropLast_append_getLast]
    exact h

end Pi1.Hazard

end
