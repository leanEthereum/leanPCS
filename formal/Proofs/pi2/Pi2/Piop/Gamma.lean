module

public import Pi2.Piop.Relation

/-!
# The balancing values of `γ`

The copy's residues are polynomials in `γ` of degree at most the circuit's highest power of `γ` (`Circuit.maxGamma`,
one in the deployed circuits): a push is a formula of its row, a public value a linear form of the public scalars, each
coefficient an `E` constant times a power of `γ` (`Pi2.Piop.FormulaPoly`), and the verifier's powers `at! (powers γ
(M + 1))` are `γ^k` up to `M`. So **if the relation fails, at most `maxGamma` values of `γ` balance the copy**
(`card_balanced_circuit_le`): the `D` of the round of `α, γ`.
-/

@[expose] public section

namespace Pi2.Piop

open LeanVM.Parameters Spec.Pi2 Polynomial

/-! ## Only the powers a formula takes -/

theorem coeff_eval_congr (c : Coeff) {g₁ g₂ : Nat → E} (h : g₁ c.gamma = g₂ c.gamma) : c.eval g₁ = c.eval g₂ := by
  unfold Coeff.eval; rw [h]

theorem Lin_eval_gammas_congr (l : Lin) (cell : Nat → E) {g₁ g₂ : Nat → E} (h : ∀ k ≤ l.maxGamma, g₁ k = g₂ k) :
    l.eval cell g₁ = l.eval cell g₂ := by
  have hterm : ∀ p ∈ l.terms, p.1.gamma ≤ l.maxGamma := fun p hp ↦
    mem_le_foldl_max _ 0 _ (List.mem_append_left _ (List.mem_map_of_mem hp))
  have hconst : ∀ c, l.constant = some c → c.gamma ≤ l.maxGamma := fun c hc ↦
    mem_le_foldl_max _ 0 _ (List.mem_append_right _ (by simp [hc]))
  have hstep : ∀ (k : E), l.terms.foldl (fun acc (c, i) ↦ acc + c.eval g₁ * cell i) k =
      l.terms.foldl (fun acc (c, i) ↦ acc + c.eval g₂ * cell i) k := by
    intro k
    apply List.foldl_ext
    rintro acc ⟨c, i⟩ hp
    show acc + c.eval g₁ * cell i = acc + c.eval g₂ * cell i
    rw [coeff_eval_congr c (h _ (hterm _ hp))]
  unfold Lin.eval
  cases hc : l.constant with
  | none => exact hstep 0
  | some c =>
    dsimp only
    rw [coeff_eval_congr c (h _ (hconst c hc))]
    exact hstep _

theorem Formula_eval_gammas_congr (f : Formula) (cell : Nat → E) {g₁ g₂ : Nat → E}
    (h : ∀ k ≤ formulaMaxGamma f, g₁ k = g₂ k) : f.eval cell g₁ = f.eval cell g₂ := by
  have hlin : f.lin.maxGamma ≤ formulaMaxGamma f :=
    mem_le_foldl_max _ 0 _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hprod : ∀ p ∈ f.products, p.1.gamma + p.2.1.maxGamma + p.2.2.maxGamma ≤ formulaMaxGamma f := fun p hp ↦
    mem_le_foldl_max _ 0 _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  unfold Formula.eval
  rw [Lin_eval_gammas_congr f.lin cell (fun k hk ↦ h k (hk.trans hlin))]
  apply List.foldl_ext
  rintro acc ⟨c, a, b⟩ hp
  have hp' := hprod _ hp
  show acc + c.eval g₁ * a.eval cell g₁ * b.eval cell g₁ = acc + c.eval g₂ * a.eval cell g₂ * b.eval cell g₂
  dsimp only at hp'
  rw [coeff_eval_congr c (h _ (by omega)), Lin_eval_gammas_congr a cell (fun k hk ↦ h k (by omega)),
    Lin_eval_gammas_congr b cell (fun k hk ↦ h k (by omega))]

/-- The verifier's powers of `γ` are `γ^k` up to the circuit's highest. -/
theorem gammasOf_eq (c : Circuit) (γ : E) {k : Nat} (hk : k ≤ c.maxGamma) :
    gammasOf (VerifierSpec.of c) γ k = γ ^ k :=
  at_powers γ (show k < (VerifierSpec.of c).maxGamma + 1 from Nat.lt_succ_of_le hk)

/-- Every formula of a pair takes at most the circuit's powers of `γ`. -/
theorem formulaMaxGamma_le (c : Circuit) (i : Nat) : formulaMaxGamma (formulaAt c i) ≤ c.maxGamma := by
  unfold formulaAt
  rw [Array.getD_eq_getD_getElem?]
  cases hf : c.formulas[(pairAt c i).formula]? with
  | none =>
    simp only [Option.getD_none]
    calc formulaMaxGamma default = 0 := rfl
      _ ≤ _ := Nat.zero_le _
  | some f =>
    simp only [Option.getD_some]
    refine mem_le_foldl_max _ 0 _ (List.mem_append_left _ (List.mem_map.mpr ⟨f, ?_, rfl⟩))
    exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf)

/-- Every public term's value takes at most the circuit's powers of `γ`. -/
theorem pubMaxGamma_le (c : Circuit) (j : Nat) :
    ((VerifierSpec.of c).portTerms.getD j default).value.maxGamma ≤ c.maxGamma := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : (VerifierSpec.of c).portTerms[j]? with
  | none =>
    simp only [Option.getD_none]
    calc (default : PortTerm).value.maxGamma = 0 := rfl
      _ ≤ _ := Nat.zero_le _
  | some pt =>
    simp only [Option.getD_some]
    have hmem : pt ∈ (VerifierSpec.of c).portTerms := List.mem_of_getElem? hj
    have : (VerifierSpec.of c).portTerms =
        (c.publicTerms.filter fun t ↦ !t.value.isZero).map fun t ↦ (⟨t.tag, t.value⟩ : PortTerm) := rfl
    rw [this] at hmem
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
    exact mem_le_foldl_max _ 0 _ (List.mem_append_right _
      (List.mem_map.mpr ⟨t, (List.mem_filter.mp ht).1, rfl⟩))

/-! ## The residues as polynomials in `γ` -/

section Residues

variable (c : Circuit) (sigma : Nat → Nat) (scalars : Array E) (wP : E[X])

/-- Pair `i`'s cells at position `j`: `w(ω_(j ⊕ x ⊕ role))`. -/
noncomputable def cellsAt (i j : Nat) (x : Nat) : E := wP.eval (omega (j ^^^ (x ^^^ (pairAt c i).role)))

/-- **Position `j`'s push as a polynomial in `γ`.** -/
noncomputable def pushG (j : Nat) : E[X] :=
  C (wP.eval (omega j)) + ∑ i ∈ Finset.range c.pairs.size,
    if InPairAt c i j then formulaG (formulaAt c i) (cellsAt c wP i j) + C (wP.eval (omega j)) else 0

/-- **Public term `j`'s value as a polynomial in `γ`.** -/
noncomputable def pubG (j : Nat) : E[X] :=
  linG ((VerifierSpec.of c).portTerms.getD j default).value (at! scalars)

/-- **The residue at tag `k` as a polynomial in `γ`.** -/
noncomputable def residueG (k : Nat) : E[X] :=
  C (if k < 2 ^ c.logN then wP.eval (omega k) else 0) +
    ∑ i ∈ Finset.range (2 ^ c.logN), (if sigma i = k then pushG c wP i else 0) +
    ∑ j ∈ Finset.range (VerifierSpec.of c).portTerms.length,
      (if tauOf (VerifierSpec.of c) j = k then pubG c scalars j else 0)

theorem natDegree_pushG_le (j : Nat) : (pushG c wP j).natDegree ≤ c.maxGamma := by
  unfold pushG
  refine natDegree_add_le_of_degree_le (by rw [natDegree_C]; exact Nat.zero_le _)
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_)
  split
  · exact natDegree_add_le_of_degree_le ((natDegree_formulaG_le _ _).trans (formulaMaxGamma_le c i))
      (by rw [natDegree_C]; exact Nat.zero_le _)
  · simp

theorem natDegree_residueG_le (k : Nat) : (residueG c sigma scalars wP k).natDegree ≤ c.maxGamma := by
  unfold residueG
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (by rw [natDegree_C]; exact Nat.zero_le _)
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_))
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_)
  · split
    · exact natDegree_pushG_le c wP i
    · simp
  · split
    · exact (natDegree_linG_le _ _).trans (pubMaxGamma_le c j)
    · simp

theorem eval_pushG (S : Shape c) (γ : E) {j : Nat} (hj : j < 2 ^ c.logN) :
    (pushG c wP j).eval γ = pushesAt c wP γ j := by
  unfold pushG
  rw [eval_add, eval_C, eval_finsetSum]
  by_cases hex : ∃ i < c.pairs.size, InPairAt c i j
  · obtain ⟨i, hi, hin⟩ := hex
    rw [Finset.sum_eq_single i, ite_eq_left hin, eval_add, eval_C, eval_formulaG, pushesAt_inPair c wP S γ hi hj hin]
    · rw [Formula_eval_gammas_congr _ _ (fun k hk ↦ gammasOf_eq c γ (hk.trans (formulaMaxGamma_le c i)))]
      have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
      unfold cellsAt
      linear_combination (wP.eval (omega j)) * h2
    · intro i' hi' hne
      rw [ite_eq_right (fun h' ↦ hne (S.onePair j hj i' (Finset.mem_range.mp hi') i hi h' hin)), eval_zero]
    · intro hn; exact absurd (Finset.mem_range.mpr hi) hn
  · push Not at hex
    rw [Finset.sum_eq_zero (fun i hi ↦ by rw [ite_eq_right (hex i (Finset.mem_range.mp hi)), eval_zero]), add_zero,
      pushesAt_free c wP S γ hj hex]

theorem eval_pubG (γ : E) (j : Nat) : (pubG c scalars j).eval γ = pubAt c scalars γ j := by
  unfold pubG pubAt pubOf
  rw [eval_linG]
  exact Lin_eval_gammas_congr _ _ (fun k hk ↦ (gammasOf_eq c γ (hk.trans (pubMaxGamma_le c j))).symm)

theorem eval_residueG (S : Shape c) (γ : E) (k : Nat) :
    (residueG c sigma scalars wP k).eval γ = residue (2 ^ c.logN) sigma (VerifierSpec.of c).portTerms.length
      (tauOf (VerifierSpec.of c)) (fun i ↦ wP.eval (omega i)) (pushesAt c wP γ) (pubAt c scalars γ) k := by
  unfold residueG residue
  rw [eval_add, eval_add, eval_C, eval_finsetSum, eval_finsetSum]
  have h1 : ∀ i ∈ Finset.range (2 ^ c.logN), (if sigma i = k then pushG c wP i else 0).eval γ =
      if sigma i = k then pushesAt c wP γ i else 0 := fun i hi ↦ by
    split
    · exact eval_pushG c wP S γ (Finset.mem_range.mp hi)
    · exact eval_zero
  have h2 : ∀ j ∈ Finset.range (VerifierSpec.of c).portTerms.length,
      (if tauOf (VerifierSpec.of c) j = k then pubG c scalars j else 0).eval γ =
        if tauOf (VerifierSpec.of c) j = k then pubAt c scalars γ j else 0 := fun j _ ↦ by
    split
    · exact eval_pubG c scalars γ j
    · exact eval_zero
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]

end Residues

open Classical in
/-- **If the relation fails, at most `maxGamma` values of `γ` balance the copy**: the `D` of the round of `α, γ`. -/
theorem card_balanced_circuit_le {c : Circuit} (S : Shape c) (sigma : Nat → Nat) (scalars : Array E) (wP : E[X])
    (hns : ¬ Satisfies c sigma scalars wP) :
    (Finset.univ.filter fun γ ↦ Balanced (2 ^ c.logN) sigma (VerifierSpec.of c).portTerms.length
      (tauOf (VerifierSpec.of c)) (fun i ↦ wP.eval (omega i)) (pushesAt c wP γ) (pubAt c scalars γ)).card ≤
      c.maxGamma := by
  unfold Satisfies at hns
  push Not at hns
  exact card_balanced_le (fun i ↦ wP.eval (omega i)) (pushesAt c wP) (pubAt c scalars) c.maxGamma
    (fun k _ ↦ ⟨residueG c sigma scalars wP k, natDegree_residueG_le c sigma scalars wP k,
      fun γ ↦ eval_residueG c sigma scalars wP S γ k⟩) hns

/-- info: 'Pi2.Piop.card_balanced_circuit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Piop.card_balanced_circuit_le

end Pi2.Piop

end
