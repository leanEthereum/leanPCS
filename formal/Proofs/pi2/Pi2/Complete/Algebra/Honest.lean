module

public import Pi2.Complete.Algebra.Identity

/-!
# The honest identity on `Q`'s committed slots

On the honest `Q` (`Spec.Pi2.quotientWords` stacked, `qTable`), slot `0` is `x h + c(α) Z_V` (`h`'s top coefficient
is its sum over `V_m`, `c(α)` by the copy argument), slots `1, 2` are `q`'s halves and slot `3` is zero: the identity's
polynomial is zero (`iPoly_slots_honest`).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Piop Pi2.Sound Membership.Completeness.Novel

/-- `Q`'s committed words, as a list (`streamWith`'s step 4). -/
def qTable (c : Circuit) (w : Array K) (α γ : E) : List K :=
  (stackOf (stackVars c.logN).2.1 (qWordsOf c w α γ)).toList

theorem stackOf_getD (n : Nat) (words : Array K) {j : Nat} (hj : j < 2 ^ n) :
    (stackOf n words).toList.getD j 0 = words.getD j 0 := by
  simp [stackOf, List.getD_eq_getElem?_getD, hj]

theorem qTable_getD (c : Circuit) (w : Array K) (α γ : E) {j : Nat} (hj : j < 16 * 2 ^ c.logN) :
    (qTable c w α γ).getD j 0 = (quotientWords c.logN (hCOf c w α γ) (qCOf c w α γ)).getD j 0 := by
  refine stackOf_getD _ _ (lt_of_lt_of_le hj ?_)
  rw [show 16 * 2 ^ c.logN = 2 ^ (c.logN + 4) by rw [pow_add]; ring]
  exact Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)

/-- **`h`'s top coefficient is `c(α)`**: its sum over `V_m`. -/
theorem hCOf_top {c : Circuit} (S : Shape c) (w : Array K) (hw : w.size = 2 ^ c.logN) (scalars : Array E)
    (hsat : Satisfies c (fun i ↦ c.sigma.getD i 0) scalars (wPoly c.logN w))
    (hσ : ∀ i < 2 ^ c.logN, c.sigma.getD i 0 ∈ tags (2 ^ c.logN) (VerifierSpec.of c).portTerms.length
      (tauOf (VerifierSpec.of c)))
    {α : E} (hα : ∀ k ∈ tags (2 ^ c.logN) (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c)),
      α + omega k ≠ 0) (γ : E) :
    (hCOf c w α γ).getD (2 ^ c.logN - 1) 0 =
      cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c)) (pubAt c scalars γ) α := by
  rw [← sum_novE_top (vanishing_omega S), ← sum_hValues S w hw scalars hsat hσ hα γ]
  exact sum_congr rfl fun i hi ↦ hPoly_eval_omega S w α γ (mem_range.mp hi)

/-- **The identity's polynomial on the honest slots is zero.** -/
theorem iPoly_slots_honest {c : Circuit} (S : Shape c) (hrow : c.logRow < 5) (hrm : c.logRow ≤ c.logN)
    (h16 : minLogStack ≤ c.logN) (hm : c.logN + 2 ≤ extBasis) (w : Array K) (hw : w.size = 2 ^ c.logN)
    (scalars : Array E) (hsat : Satisfies c (fun i ↦ c.sigma.getD i 0) scalars (wPoly c.logN w))
    (hσ : ∀ i < 2 ^ c.logN, c.sigma.getD i 0 ∈ tags (2 ^ c.logN) (VerifierSpec.of c).portTerms.length
      (tauOf (VerifierSpec.of c)))
    {α : E} (hα : ∀ k ∈ tags (2 ^ c.logN) (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c)),
      α + omega k ≠ 0) (γ : E) :
    iPoly (QuotientSecurity.digitPoly c.logN) (sigmaPoly c) (wPoly c.logN w)
      (pushPoly c (wPoly c.logN w) (gammasOf (VerifierSpec.of c) γ))
      (slotPoly c.logN (tableOf (qTable c w α γ)) 0)
      (slotPoly c.logN (tableOf (qTable c w α γ)) 1 +
        QuotientSecurity.digitPoly c.logN * slotPoly c.logN (tableOf (qTable c w α γ)) 2)
      (slotPoly c.logN (tableOf (qTable c w α γ)) 3) α
      (cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubOf (VerifierSpec.of c) scalars (gammasOf (VerifierSpec.of c) γ)) α) = 0 := by
  set m := c.logN
  have hL := fun j (hj : j < 16 * 2 ^ m) ↦ qTable_getD c w α γ hj
  have hs : ∀ s < 4, slotPoly m (tableOf (qTable c w α γ)) s = nov 0 m (slotElem m (hCOf c w α γ) (qCOf c w α γ) s) :=
    fun s hs ↦ slotPoly_quotient m _ _ _ hL hs
  have h1 : ∀ i < 2 ^ m, α + omega i ≠ 0 := fun i hi ↦ hα i (mem_union_left _ (mem_range.mpr hi))
  have h2 : ∀ i < 2 ^ m, α + omega (c.sigma.getD i 0) ≠ 0 := fun i hi ↦ hα _ (hσ i hi)
  -- slot `0`: `x h + c Z_V`
  have hH : slotPoly m (tableOf (qTable c w α γ)) 0 = X * hPoly c w α γ +
      C (cOf omega (VerifierSpec.of c).portTerms.length (tauOf (VerifierSpec.of c))
        (pubOf (VerifierSpec.of c) scalars (gammasOf (VerifierSpec.of c) γ)) α) * QuotientSecurity.digitPoly m := by
    rw [hs 0 (by norm_num), show nov 0 m (slotElem m (hCOf c w α γ) (qCOf c w α γ) 0) =
      novE m (Membership.mulX (hCOf c w α γ)) from nov_congr 0 m fun k _ ↦ by simp [slotElem],
      novE_mulX _ (hCOf_size c w α γ), hCOf_top S w hw scalars hsat hσ hα γ]
    rfl
  -- slots `1, 2`: `q`
  have hA : slotPoly m (tableOf (qTable c w α γ)) 1 +
      QuotientSecurity.digitPoly m * slotPoly m (tableOf (qTable c w α γ)) 2 = honestQ c w α γ := by
    rw [hs 1 (by norm_num), hs 2 (by norm_num), ← novE_qCOf S hrow hrm h16 hm w hw γ h1 h2, novE, nov_split]
    congr 1
    · exact nov_congr 0 m fun k _ ↦ by simp [slotElem]
    · congr 1
      exact nov_congr 0 m fun k _ ↦ by simp [slotElem, m]
  -- slot `3`: zero
  have hG : slotPoly m (tableOf (qTable c w α γ)) 3 = 0 := by
    rw [hs 3 (by norm_num), ← nov_zero_fun (F := E) m]
    exact nov_congr 0 m fun k _ ↦ by simp [slotElem]
  rw [hG, hA]
  refine iPoly_honest (vanishing_omega S).X_mul_divX hH ?_
  rw [honestQ, ← honestNum_eq S h16 w hw γ h1 h2]
  rfl

end Pi2.Complete.Alg

/-- info: 'Pi2.Complete.Alg.iPoly_slots_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Complete.Alg.iPoly_slots_honest

end
