module

public import Pi2.Piop.Relation

/-!
# The balancing values of `γ`

The copy's residues are polynomials in `γ` of degree at most the circuit's highest power of `γ` (`Circuit.maxGamma`,
one in the deployed circuits): a push is a formula of its row, a public value a linear form of the public scalars, each
coefficient an `E` constant times a power of `γ` (`Pi2.Piop.FormulaPoly`), and the verifier's powers `at! (powers γ
(M + 1))` are `γ^k` up to `M`. So **the pushes are polynomials in `γ` of degree at most `maxGamma`** (`pushG`,
`natDegree_pushG_le`, `eval_pushG`): the degree of the round of `γ` (`Pi2.Sound.Bad`).
-/

open LeanPCS

@[expose] public section

namespace Pi2.Piop

open Spec.Field Spec.Pi2 Polynomial

/-! ## Only the powers a formula takes -/

theorem coeff_eval_congr (c : Coeff) {g₁ g₂ : Nat → E} (h : g₁ c.gamma = g₂ c.gamma) : c.eval g₁ = c.eval g₂ := by
  unfold Coeff.eval; rw [h]

/-- A linear form reads `γ`'s powers only up to its `maxGamma`. -/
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

/-! ## The residues as polynomials in `γ` -/

section Residues

variable (c : Circuit) (sigma : Nat → Nat) (scalars : Array E) (wP : E[X])

/-- Pair `i`'s cells at position `j`: `w(ω_(j ⊕ x ⊕ role))`. -/
noncomputable def cellsAt (i j : Nat) (x : Nat) : E := wP.eval (omega (j ^^^ (x ^^^ (pairAt c i).role)))

/-- **Position `j`'s push as a polynomial in `γ`.** -/
noncomputable def pushG (j : Nat) : E[X] :=
  C (wP.eval (omega j)) + ∑ i ∈ Finset.range c.pairs.size,
    if InPairAt c i j then formulaG (formulaAt c i) (cellsAt c wP i j) + C (wP.eval (omega j)) else 0

/-- `pushG` has degree at most `maxGamma`. -/
theorem natDegree_pushG_le (j : Nat) : (pushG c wP j).natDegree ≤ c.maxGamma := by
  unfold pushG
  refine natDegree_add_le_of_degree_le (by rw [natDegree_C]; exact Nat.zero_le _)
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_)
  split
  · exact natDegree_add_le_of_degree_le ((natDegree_formulaG_le _ _).trans (formulaMaxGamma_le c i))
      (by rw [natDegree_C]; exact Nat.zero_le _)
  · simp

/-- `pushG` at `γ` is position `j`'s push at `γ`. -/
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

end Residues
