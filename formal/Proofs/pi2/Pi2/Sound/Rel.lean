module

public import Pi2.Sound.Bad
public import Pi2.Piop.Relation
public import Pi2.Piop.Gamma

/-!
# π2's copy argument with every public term

The verifier's public side (`VerifierSpec.of`'s `portTerms`) leaves out the terms whose value is zero: the zero and
padding ports, whose pushes go to their outside tags `N + J` with nothing to meet them there. `Pi2.Piop.Relation`'s
system (tags: the positions and the kept terms' tags) misses those tags. Here every public term is kept (`tauAll`,
`pubAll`, zero for the dropped ones): the public side is the same (`cOf_all`), every push goes to a tag
(from the circuit's validity), and `Balanced` on it (`SatAll`) asks besides that every zero port's
push is zero.

* `lcAll_of_iPoly`: `I = 0` gives the state after `α, γ` (`LcAll`) of this system;
* `badAlpha`, `badGamma` (`card_badAlpha_le`, `card_badGamma_le`): unless `SatAll` holds, `α` reaches the state at
  every `γ` for at most `2|T| − 1` values and then `γ` for at most `maxGamma` (`Pi2.Sound.Bad`'s rounds, the residues
  as polynomials in `γ`, `residueAllG`); off both, the state fails (`not_lcAll_of_good`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi2.Sound

open Finset Polynomial LeanVM.Parameters Spec.Pi2 Pi2.Piop

variable (c : Circuit) (sigma : Nat → Nat) (scalars : List E) (wP : E[X])

/-- The public terms' count. -/
def pubJ : Nat := c.publicTerms.length

/-- Public term `j`'s tag. -/
def tauAll (j : Nat) : Nat := (c.publicTerms.getD j default).tag

/-- Public term `j`'s value at `γ` (the verifier's powers). -/
def pubAll (γ : E) (j : Nat) : E :=
  (c.publicTerms.getD j default).value.eval (at! scalars.toArray) (gammasOf (VerifierSpec.of c) γ)

/-- Public term `j`'s value as a polynomial in `γ`. -/
noncomputable def pubAllG (j : Nat) : E[X] := linG (c.publicTerms.getD j default).value (at! scalars.toArray)

/-- **The relation with every public term**: the copy balanced at every `γ`. -/
def SatAll : Prop :=
  ∀ γ : E, Balanced (2 ^ c.logN) sigma (pubJ c) (tauAll c) (fun i ↦ wP.eval (omega i)) (pushesAt c wP γ)
    (pubAll c scalars γ)

/-- **The state after `α, γ`** of the system with every public term. -/
def LcAll (α γ : E) : Prop :=
  LCOK omega (2 ^ c.logN) sigma (pubJ c) (tauAll c) (fun i ↦ wP.eval (omega i)) (pushesAt c wP γ)
    (pubAll c scalars γ) α

/-! ## The public side -/

/-- A sum of `f` over a list's indices is the sum of the mapped list. -/
theorem sum_range_getD {α : Type} (l : List α) (d : α) (f : α → E) :
    ∑ j ∈ range l.length, f (l.getD j d) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]

/-- Filtering out entries with value `0` keeps the sum. -/
theorem sum_map_filter {α : Type} (p : α → Bool) (g : α → E) :
    ∀ l : List α, (∀ x ∈ l, p x = false → g x = 0) → ((l.filter p).map g).sum = (l.map g).sum
  | [], _ => rfl
  | x :: l, h => by
    have ih := sum_map_filter p g l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    by_cases hx : p x = true
    · simp [hx, ih]
    · simp [hx, ih, h x List.mem_cons_self (by simpa using hx)]

theorem Lin.eval_of_isZero {l : Lin} (h : l.isZero = true) (cell gammas : Nat → E) : l.eval cell gammas = 0 := by
  unfold Lin.isZero at h
  unfold Lin.eval
  rcases l with ⟨terms, constant⟩
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨rfl, h⟩ := h
  rcases constant with _ | k
  · rfl
  · simp only [beq_iff_eq] at h
    simp [Coeff.eval, h]

/-- **The public side is the same with every term**: the terms left out are zero. -/
theorem cOf_all (γ α : E) :
    cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubOf (VerifierSpec.of c) scalars.toArray (gammasOf (VerifierSpec.of c) γ)) α =
      cOf omega (pubJ c) (tauAll c) (pubAll c scalars γ) α := by
  have hpt : (VerifierSpec.of c).portTerms =
      (c.publicTerms.filter fun t ↦ !t.value.isZero).map fun t ↦ (⟨t.tag, t.value⟩ : PortTerm) := rfl
  unfold cOf tauOf pubOf pubJ tauAll pubAll
  rw [sum_range_getD _ _ (fun t : PortTerm ↦ t.value.eval (at! scalars.toArray)
      (gammasOf (VerifierSpec.of c) γ) / (α + omega t.tag)),
    sum_range_getD _ _ (fun t : PublicTerm ↦ t.value.eval (at! scalars.toArray) (gammasOf (VerifierSpec.of c) γ) /
      (α + omega t.tag)), hpt, List.map_map]
  refine sum_map_filter _ _ _ fun t _ ht ↦ ?_
  simp only [Function.comp_apply]
  rw [Lin.eval_of_isZero (by simpa using ht), zero_div]

/-! ## The residues as polynomials in `γ` -/

/-- Every public term's value takes at most the circuit's powers of `γ`. -/
theorem pubAllMaxGamma_le (j : Nat) : (c.publicTerms.getD j default).value.maxGamma ≤ c.maxGamma := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : c.publicTerms[j]? with
  | none =>
    simp only [Option.getD_none]
    calc (default : PublicTerm).value.maxGamma = 0 := rfl
      _ ≤ _ := Nat.zero_le _
  | some pt =>
    simp only [Option.getD_some]
    exact mem_le_foldl_max _ 0 _ (List.mem_append_right _ (List.mem_map.mpr ⟨pt, List.mem_of_getElem? hj, rfl⟩))

theorem eval_pubAllG (γ : E) (j : Nat) : (pubAllG c scalars j).eval γ = pubAll c scalars γ j := by
  unfold pubAllG pubAll
  rw [eval_linG]
  exact Lin_eval_gammas_congr _ _ (fun k hk ↦ (gammasOf_eq c γ (hk.trans (pubAllMaxGamma_le c j))).symm)

/-- **The residue at tag `k` as a polynomial in `γ`.** -/
noncomputable def residueAllG (k : Nat) : E[X] :=
  C (if k < 2 ^ c.logN then wP.eval (omega k) else 0) +
    ∑ i ∈ Finset.range (2 ^ c.logN), (if sigma i = k then pushG c wP i else 0) +
    ∑ j ∈ Finset.range (pubJ c), (if tauAll c j = k then pubAllG c scalars j else 0)

theorem natDegree_residueAllG_le (k : Nat) : (residueAllG c sigma scalars wP k).natDegree ≤ c.maxGamma := by
  unfold residueAllG
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (by rw [natDegree_C]; exact Nat.zero_le _)
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_))
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_)
  · split
    · exact natDegree_pushG_le c wP i
    · simp
  · split
    · exact (natDegree_linG_le _ _).trans (pubAllMaxGamma_le c j)
    · simp

theorem eval_residueAllG (S : Shape c) (γ : E) (k : Nat) :
    (residueAllG c sigma scalars wP k).eval γ = residue (2 ^ c.logN) sigma (pubJ c) (tauAll c)
      (fun i ↦ wP.eval (omega i)) (pushesAt c wP γ) (pubAll c scalars γ) k := by
  unfold residueAllG residue
  rw [eval_add, eval_add, eval_C, eval_finsetSum, eval_finsetSum]
  have h1 : ∀ i ∈ Finset.range (2 ^ c.logN), (if sigma i = k then pushG c wP i else 0).eval γ =
      if sigma i = k then pushesAt c wP γ i else 0 := fun i hi ↦ by
    split
    · exact eval_pushG c wP S γ (Finset.mem_range.mp hi)
    · exact eval_zero
  have h2 : ∀ j ∈ Finset.range (pubJ c), (if tauAll c j = k then pubAllG c scalars j else 0).eval γ =
      if tauAll c j = k then pubAll c scalars γ j else 0 := fun j _ ↦ by
    split
    · exact eval_pubAllG c scalars γ j
    · exact eval_zero
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]

/-! ## The layout lemma, with every public term -/

/-- **`I = 0` gives the state after `α, γ`** of the system with every public term. -/
theorem lcAll_of_iPoly (S : Shape c)
    (hσ : ∀ i < 2 ^ c.logN, sigma i ∈ tags (2 ^ c.logN) (pubJ c) (tauAll c))
    {σP : E[X]} (hσP : ∀ i < 2 ^ c.logN, σP.eval (omega i) = omega (sigma i)) {H A G : E[X]} {α γ : E}
    (hI : iPoly (QuotientSecurity.digitPoly c.logN) σP wP (pushPoly c wP (gammasOf (VerifierSpec.of c) γ)) H A G α
      (cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubOf (VerifierSpec.of c) scalars.toArray (gammasOf (VerifierSpec.of c) γ)) α) = 0)
    (hH : H.natDegree < 2 ^ c.logN) :
    LcAll c sigma scalars wP α γ := by
  rw [cOf_all] at hI
  exact lcOK_of_iPoly (vanishing_omega S) hσ hσP _ hI hH

/-! ## The bad sets -/

/-- **`α` bad**: the relation fails, and `α` reaches the state at every `γ`. -/
def badAlpha (α : E) : Prop := ¬ SatAll c sigma scalars wP ∧ ∀ γ, LcAll c sigma scalars wP α γ

/-- **`γ` bad**: the relation fails, `α` is not bad, and `(α, γ)` reaches the state. -/
def badGamma (α γ : E) : Prop :=
  ¬ SatAll c sigma scalars wP ∧ ¬ (∀ γ', LcAll c sigma scalars wP α γ') ∧ LcAll c sigma scalars wP α γ

/-- **Off both bad sets, the state after `α, γ` fails** unless the relation holds. -/
theorem not_lcAll_of_good {α γ : E} (h1 : ¬ badAlpha c sigma scalars wP α)
    (h2 : ¬ badGamma c sigma scalars wP α γ) (hns : ¬ SatAll c sigma scalars wP) :
    ¬ LcAll c sigma scalars wP α γ := fun h ↦ h2 ⟨hns, fun hall ↦ h1 ⟨hns, hall⟩, h⟩

variable {c}

/-- The tags have distinct points: below `2^36`. -/
theorem omega_injOn_tagsAll (S : Shape c) (htags : ∀ j < pubJ c, tauAll c j < 2 ^ extBasis) :
    Set.InjOn omega (tags (2 ^ c.logN) (pubJ c) (tauAll c) : Set ℕ) := by
  intro a ha b hb hab
  have hlt : ∀ x ∈ tags (2 ^ c.logN) (pubJ c) (tauAll c), x < 2 ^ extBasis := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact lt_of_lt_of_le (mem_range.mp h) (Nat.pow_le_pow_right (by norm_num) S.logN_le_ext)
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      exact htags j (mem_range.mp hj)
  exact omega_injOn cantorOK (hlt a ha) (hlt b hb) hab

open Classical in
/-- **At most `2|T| − 1` bad `α`.** -/
theorem card_badAlpha_le (S : Shape c)
    (hσ : ∀ i < 2 ^ c.logN, sigma i ∈ tags (2 ^ c.logN) (pubJ c) (tauAll c))
    (htags : ∀ j < pubJ c, tauAll c j < 2 ^ extBasis) (hd : c.maxGamma < Fintype.card E) :
    (univ.filter (badAlpha c sigma scalars wP)).card ≤ 2 * (tags (2 ^ c.logN) (pubJ c) (tauAll c)).card - 1 := by
  by_cases hs : SatAll c sigma scalars wP
  · rw [filter_false_of_mem fun α _ h ↦ h.1 hs]
    exact Nat.zero_le _
  have hne : ∃ k ∈ tags (2 ^ c.logN) (pubJ c) (tauAll c), residueAllG c sigma scalars wP k ≠ 0 := by
    unfold SatAll at hs
    push Not at hs
    obtain ⟨γ, hγ⟩ := hs
    unfold Pi2.Piop.Balanced at hγ
    push Not at hγ
    obtain ⟨k, hk, hr⟩ := hγ
    refine ⟨k, hk, fun h0 ↦ hr ?_⟩
    rw [← eval_residueAllG c sigma scalars wP S γ k, h0, eval_zero]
  refine (card_le_card fun α hα ↦ ?_).trans
    (card_lcOK_all_le (fun i ↦ wP.eval (omega i)) (pushesAt c wP) (pubAll c scalars)
      (residueAllG c sigma scalars wP) c.maxGamma hσ (omega_injOn_tagsAll S htags)
      (fun k _ γ ↦ eval_residueAllG c sigma scalars wP S γ k)
      (fun k _ ↦ natDegree_residueAllG_le c sigma scalars wP k) hd hne)
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hα).2.2⟩

open Classical in
/-- **At most `maxGamma` bad `γ`** at each `α`. -/
theorem card_badGamma_le (S : Shape c)
    (hσ : ∀ i < 2 ^ c.logN, sigma i ∈ tags (2 ^ c.logN) (pubJ c) (tauAll c)) (α : E) :
    (univ.filter (badGamma c sigma scalars wP α)).card ≤ c.maxGamma := by
  by_cases hα : ∀ γ', LcAll c sigma scalars wP α γ'
  · rw [filter_false_of_mem fun γ _ h ↦ h.2.1 hα]
    exact Nat.zero_le _
  refine (card_le_card fun γ hγ ↦ ?_).trans
    (card_lcOK_gamma_le (fun i ↦ wP.eval (omega i)) (pushesAt c wP) (pubAll c scalars)
      (residueAllG c sigma scalars wP) c.maxGamma hσ (fun k _ γ ↦ eval_residueAllG c sigma scalars wP S γ k)
      (fun k _ ↦ natDegree_residueAllG_le c sigma scalars wP k) hα)
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hγ).2.2.2⟩

end Pi2.Sound

/-- info: 'Pi2.Sound.cOf_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.cOf_all

/-- info: 'Pi2.Sound.lcAll_of_iPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.lcAll_of_iPoly

/-- info: 'Pi2.Sound.card_badAlpha_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.card_badAlpha_le

/-- info: 'Pi2.Sound.card_badGamma_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.card_badGamma_le

end
