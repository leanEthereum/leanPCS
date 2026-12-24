-- New here: a numerator vanishing on `V_r` is a quotient times `w_r` (π1's quotients, completeness).
module

public import Pi1.Complete.Core.Rel.Quot.On

/-!
# Division by `w_r`

* `exists_nov`: a polynomial of degree below `2^k` is a novel-basis polynomial on `k` digits; `nov_coeff_zero`: its
  coefficients vanish from its degree on;
* **`div_of_vanishing`**: a numerator `N` vanishing on `V_r = {ω_j : j < 2^r}`, of degree below `count + 2^r`, is
  `Q · w_r` with `Q` of degree below `count`;
* **`piece_of_div`**: off `V_r`, `N(ω_j) / w_r(ω_j)` (`wInv`) is `Q(ω_j)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Quot

open LeanVM.Parameters Spec.Membership Spec.Pi1.Prover
open Membership.Completeness.Novel (nov nov_split nov_congr nov_zero natDegree_nov_lt digit_monic digit_natDegree)

/-! ## Polynomials in the novel basis -/

theorem digit_ne_one (k : ℕ) : (digitPoly k : E[X]) ≠ 1 := by
  intro h
  have := congrArg natDegree h
  rw [digit_natDegree, natDegree_one] at this
  exact absurd this (by positivity)

theorem ofK_zero' : ofK (0 : K) = 0 := map_zero ofKHom
theorem ofK_one' : ofK (1 : K) = 1 := map_one ofKHom
theorem ofK_mul' (a b : K) : ofK (a * b) = ofK a * ofK b := map_mul ofKHom a b
theorem ofK_add' (a b : K) : ofK (a + b) = ofK a + ofK b := map_add ofKHom a b

/-- **A polynomial of degree below `2^k` is a novel-basis polynomial** on `k` digits, its coefficients zero from
`2^k` on. -/
theorem exists_nov : ∀ (k : ℕ) (P : E[X]), P.natDegree < 2 ^ k →
    ∃ f : ℕ → E, nov 0 k f = P ∧ ∀ a, 2 ^ k ≤ a → f a = 0
  | 0, P, hP => by
    refine ⟨fun a ↦ if a = 0 then P.coeff 0 else 0, ?_, fun a ha ↦ by simp at ha; simp [show a ≠ 0 by omega]⟩
    rw [nov_zero]
    simp only [↓reduceIte]
    exact (eq_C_of_natDegree_eq_zero (by simpa using hP)).symm
  | k + 1, P, hP => by
    have hm := digit_monic (F := E) k
    have hA : (P %ₘ digitPoly k).natDegree < 2 ^ k := by
      rcases eq_or_ne (P %ₘ digitPoly k) 0 with h0 | h0
      · rw [h0, natDegree_zero]; positivity
      · rw [← digit_natDegree (F := E) k]
        exact natDegree_modByMonic_lt _ hm (digit_ne_one k)
    have hB : (P /ₘ digitPoly k).natDegree < 2 ^ k := by
      rw [natDegree_divByMonic _ hm, digit_natDegree]
      rw [pow_succ] at hP
      omega
    obtain ⟨fA, hfA, hzA⟩ := exists_nov k _ hA
    obtain ⟨fB, hfB, hzB⟩ := exists_nov k _ hB
    refine ⟨fun a ↦ if a < 2 ^ k then fA a else fB (a - 2 ^ k), ?_, fun a ha ↦ ?_⟩
    · rw [nov_split]
      have e1 : (nov 0 k fun a ↦ if a < 2 ^ k then fA a else fB (a - 2 ^ k)) = nov 0 k fA :=
        nov_congr 0 k fun a ha ↦ by simp [ha]
      have e2 : (nov 0 k fun a ↦ if 2 ^ k + a < 2 ^ k then fA (2 ^ k + a) else fB (2 ^ k + a - 2 ^ k)) =
          nov 0 k fB := nov_congr 0 k fun a _ ↦ by simp
      rw [e1, e2, hfA, hfB]
      exact modByMonic_add_div P _
    · rw [pow_succ] at ha
      simp only [show ¬ a < 2 ^ k by omega, ↓reduceIte]
      exact hzB _ (by omega)

/-- **The coefficients of a novel polynomial vanish from its degree on.** -/
theorem nov_coeff_zero : ∀ (k : ℕ) (f : ℕ → E) (c : ℕ), (nov 0 k f).natDegree < c ∨ nov 0 k f = 0 →
    ∀ a < 2 ^ k, c ≤ a → f a = 0
  | 0, f, c, h, a, ha, hca => by
    have : a = 0 := by simpa using ha
    subst this
    rcases h with h | h
    · omega
    · rw [nov_zero, C_eq_zero] at h; exact h
  | k + 1, f, c, h, a, ha, hca => by
    rw [nov_split] at h
    set A := nov 0 k f
    set B := nov 0 k (fun j ↦ f (2 ^ k + j))
    have hAdeg : A.natDegree < 2 ^ k := natDegree_nov_lt k f
    by_cases hB : B = 0
    · rw [hB, mul_zero, add_zero] at h
      by_cases halo : a < 2 ^ k
      · exact nov_coeff_zero k f c h a halo hca
      · have := nov_eq_zero k _ hB (a - 2 ^ k) (by rw [pow_succ] at ha; omega)
        rw [show 2 ^ k + (a - 2 ^ k) = a by omega] at this
        exact this
    · have hdeg : (digitPoly k * B).natDegree = 2 ^ k + B.natDegree := by
        rw [(digit_monic (F := E) k).natDegree_mul' hB, digit_natDegree]
      have hsum : (A + digitPoly k * B).natDegree = 2 ^ k + B.natDegree := by
        rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg]
      have hne : A + digitPoly k * B ≠ 0 := by
        intro h0
        have := congrArg natDegree h0
        rw [hsum, natDegree_zero] at this
        omega
      rcases h with h | h
      · rw [hsum] at h
        have halo : ¬ a < 2 ^ k := by omega
        have := nov_coeff_zero k (fun j ↦ f (2 ^ k + j)) (c - 2 ^ k)
          (Or.inl (show B.natDegree < c - 2 ^ k by omega)) (a - 2 ^ k)
          (by rw [pow_succ] at ha; omega) (by omega)
        rwa [show 2 ^ k + (a - 2 ^ k) = a by omega] at this
      · exact absurd h hne

/-! ## Division -/

theorem point_ne_zero {n : ℕ} (hn : n < 2 ^ basisSize) (h0 : n ≠ 0) : point n ≠ 0 := by
  intro h
  have := Membership.F0.point_injOn' (M := basisSize) le_rfl hn (by positivity)
    (h.trans Membership.Claims.point_zero.symm)
  exact h0 this

/-- `w_r(ω_j) = ω_(j >>> r)`. -/
theorem digit_point {r j : ℕ} (hj : j < 2 ^ basisSize) (hr : r ≤ basisSize) :
    (digitPoly r : E[X]).eval (ofK (point j)) = ofK (point (j >>> r)) := by
  rw [digitPoly_eval_ofK, iterate_pointK hj hr]

/-- **A numerator vanishing on `V_r` is `Q · w_r`**, `Q` of degree below `count` when the numerator's is below
`count + 2^r`. -/
theorem div_of_vanishing {N : E[X]} {r count : ℕ} (hr : r ≤ basisSize)
    (hvan : ∀ j < 2 ^ r, N.eval (ofK (point j)) = 0) (hdeg : N.natDegree < count + 2 ^ r) :
    ∃ Q : E[X], N = Q * digitPoly r ∧ (Q.natDegree < count ∨ Q = 0) := by
  have hm := digit_monic (F := E) r
  have hmod : N %ₘ digitPoly r = 0 := by
    have hinj : Function.Injective (fun j : Fin (2 ^ r) ↦ (ofK (point j) : E)) := fun a b hab ↦ by
      have h1 : point a = point b := ofK_injective hab
      have hle : 2 ^ r ≤ 2 ^ basisSize := Nat.pow_le_pow_right (by norm_num) hr
      exact Fin.ext (Membership.F0.point_injOn' (M := basisSize) le_rfl (by omega) (by omega) h1)
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj (fun j ↦ ?_) ?_
    · have hj := j.2
      have hle : 2 ^ r ≤ 2 ^ basisSize := Nat.pow_le_pow_right (by norm_num) hr
      have hw : (digitPoly r : E[X]).eval (ofK (point j)) = 0 := by
        rw [digit_point (by omega) hr, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hj, Membership.Claims.point_zero,
          ofK_zero']
      have := modByMonic_add_div N (digitPoly r)
      have e := congrArg (Polynomial.eval (ofK (point j))) this
      rw [eval_add, eval_mul, hw, zero_mul, add_zero, hvan j hj] at e
      exact e
    · rw [Fintype.card_fin]
      rcases eq_or_ne (N %ₘ digitPoly r) 0 with h0 | h0
      · rw [h0, natDegree_zero]; positivity
      · have := natDegree_modByMonic_lt N hm (digit_ne_one r)
        rwa [digit_natDegree] at this
  have hNQ : N = N /ₘ digitPoly r * digitPoly r := by
    have := modByMonic_add_div N (digitPoly r)
    rw [hmod, zero_add] at this
    rw [mul_comm]; exact this.symm
  refine ⟨N /ₘ digitPoly r, hNQ, ?_⟩
  rcases eq_or_ne (N /ₘ digitPoly r) 0 with h0 | h0
  · exact Or.inr h0
  · left
    have hd := congrArg natDegree hNQ
    rw [natDegree_mul h0 hm.ne_zero, digit_natDegree] at hd
    omega

/-- **Off `V_r`, the piece's value `N(ω_j) / w_r(ω_j)` is `Q(ω_j)`.** -/
theorem piece_of_div {N Q : E[X]} {r j : ℕ} (hr : r ≤ basisSize) (hj : j < 2 ^ basisSize) (hjr : 2 ^ r ≤ j)
    (hNQ : N = Q * digitPoly r) : N.eval (ofK (point j)) * wInv r j = Q.eval (ofK (point j)) := by
  have hne : point (j >>> r) ≠ 0 := by
    refine point_ne_zero (by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hj) ?_
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_pos hjr (by positivity)).ne'
  unfold wInv
  rw [hNQ, eval_mul, digit_point hj hr, pointK_eq, mul_assoc]
  have : ofK (point (j >>> r)) * ofK ((point (j >>> r))⁻¹) = (1 : E) := by
    rw [← ofK_mul', mul_inv_cancel₀ hne, ofK_one']
  show Q.eval (ofK (point j)) * (ofK (point (j >>> r)) * ofK (point (j >>> r))⁻¹) = _
  rw [this, mul_one]

end Pi1.Complete.Core.Quot

end

/-- info: 'Pi1.Complete.Core.Quot.exists_nov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.exists_nov

/-- info: 'Pi1.Complete.Core.Quot.nov_coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.nov_coeff_zero

/-- info: 'Pi1.Complete.Core.Quot.div_of_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.div_of_vanishing

/-- info: 'Pi1.Complete.Core.Quot.piece_of_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Quot.piece_of_div
