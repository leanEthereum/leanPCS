module

public import Pi2.Complete.Algebra.Honest
public import Pi2.Complete.Iface

/-!
# The degenerate `t`

D8t's one check (`valuesAll ≠ 0`) asks `Z_V(t)`, `y₁ = c_h + t Z_V(t)`, `y₂ = c_h + t Z_V(t)²`, the pushes'
denominator, the public side's and `c_h = (α + t)(α + σ(t))` nonzero. The pushes' denominator is nonzero where `Z_V`
is (`valuesFraction_den_ne`), the public side's off `alphaBad`; the others are the roots of one polynomial
`P_α = Z_V y₁ y₂ c_h` (`tPoly`), nonzero off `alphaBad`, of degree at most `5 · 2^m + 3` (`tBad`).
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset Polynomial LeanVM.Parameters Spec Spec.Pi2 Pi2.Piop Pi2.Sound Base.Novel

local notation "sq" => QuotientSecurity.sq

/-- **The pushes' denominator is nonzero where `Z_V` is.** -/
theorem valuesFraction_den_ne {c : Circuit} (S : Shape c) {t : E} (ht : sq^[c.logN] t ≠ 0) (gammas : Nat → E)
    (cells : Array E) : (valuesFraction (VerifierSpec.of c) t gammas cells).2 ≠ 0 := by
  unfold valuesFraction
  dsimp only
  rw [kappaShare_of_nil S.noKappa, foldl_zip_map]
  have h := fractionOf_foldl_den (VerifierSpec.of c).groups
    (fun g ↦ if g.pairs.length = 1 then groupValue gammas cells g
      else (gfold (groupDens c t g)).1 * groupValue gammas cells g) (fun g ↦ (gfold (groupDens c t g)).2) none
  refine (congrArg Prod.snd (rfl : _ = fractionOf ((VerifierSpec.of c).groups.foldl (fun acc g ↦ addFraction acc
      (if g.pairs.length = 1 then groupValue gammas cells g
        else (gfold (groupDens c t g)).1 * groupValue gammas cells g) (gfold (groupDens c t g)).2) none))).trans
    h ▸ ?_
  simp only [fractionOf, Option.getD_none, one_mul]
  refine List.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨g, hg, hg0⟩ := List.mem_map.mp h0
  have hwf := groupsOf_wf c g hg
  have hp : ∀ i ∈ g.pairs, pairDen c t i ≠ 0 := fun i hi ↦ pairDen_ne S ht (groupsOf_key c hg hi).1
  unfold gfold groupDens at hg0
  cases hgp : g.pairs with
  | nil => exact hwf.2 hgp
  | cons i l =>
    rw [hgp] at hg0 hp
    simp only [List.map_cons, List.drop_one, List.tail_cons, List.headD_cons] at hg0
    rw [groupFold_den] at hg0
    refine mul_ne_zero (hp i (List.mem_cons_self ..)) (List.prod_ne_zero fun h1 ↦ ?_) hg0
    obtain ⟨j, hj, hj0⟩ := List.mem_map.mp h1
    exact hp j (List.mem_cons_of_mem _ hj) hj0

/-- **The public side's denominator is nonzero off `alphaBad`.** -/
theorem publicSide_den_ne {c : Circuit} {α : E} (hα : α ∉ alphaBad c) (scalars : Array E) (gammas : Nat → E) :
    (publicSide (VerifierSpec.of c) scalars α gammas).2 ≠ 0 := by
  rw [publicSide_den]
  refine List.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨j, hj, hj0⟩ := List.mem_map.mp h0
  refine hα (mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hj, ?_⟩)))
  exact (CharTwo.add_eq_zero.mp hj0).symm

/-- `c_h`'s polynomial `(α + x)(α + σ)`. -/
noncomputable def chPoly (c : Circuit) (α : E) : E[X] := (C α + X) * (C α + sigmaPoly c)

/-- **The check's polynomial** `Z_V (c_h + x Z_V)(c_h + x Z_V²) c_h`. -/
noncomputable def tPoly (c : Circuit) (α : E) : E[X] :=
  QuotientSecurity.digitPoly c.logN * (chPoly c α + X * QuotientSecurity.digitPoly c.logN) *
    (chPoly c α + X * QuotientSecurity.digitPoly c.logN * QuotientSecurity.digitPoly c.logN) * chPoly c α

/-- **The degenerate `t`** at `α`: the roots of `tPoly` (none past `2^24` positions). -/
noncomputable def tBad (c : Circuit) (α : E) : Finset E :=
  if c.logN ≤ 24 then (tPoly c α).roots.toFinset else ∅

theorem natDegree_chPoly_le (c : Circuit) (α : E) : (chPoly c α).natDegree ≤ 2 ^ c.logN := by
  have hσ := natDegree_sigmaPoly_lt c
  have h1 : (C α + X : E[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  have h2 : (C α + sigmaPoly c).natDegree ≤ 2 ^ c.logN - 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (by omega))
  have := Nat.two_pow_pos c.logN
  exact (natDegree_mul_le).trans (by omega)

theorem natDegree_digit (m : Nat) : (QuotientSecurity.digitPoly m : E[X]).natDegree = 2 ^ m := digit_natDegree m

theorem digit_ne_zero (m : Nat) : (QuotientSecurity.digitPoly m : E[X]) ≠ 0 := (digit_monic m).ne_zero

theorem natDegree_xz (m : Nat) : (X * QuotientSecurity.digitPoly m : E[X]).natDegree = 2 ^ m + 1 := by
  rw [natDegree_mul X_ne_zero (digit_ne_zero m), natDegree_X, natDegree_digit]; ring

theorem natDegree_xzz (m : Nat) :
    (X * QuotientSecurity.digitPoly m * QuotientSecurity.digitPoly m : E[X]).natDegree = 2 ^ (m + 1) + 1 := by
  rw [natDegree_mul (mul_ne_zero X_ne_zero (digit_ne_zero m)) (digit_ne_zero m), natDegree_xz, natDegree_digit,
    pow_succ]; ring

/-- A sum whose second term has the larger degree is nonzero, of that degree. -/
theorem add_ne_zero_of_deg {p q : E[X]} (h : p.natDegree < q.natDegree) :
    p + q ≠ 0 ∧ (p + q).natDegree = q.natDegree := by
  have hd := natDegree_add_eq_right_of_natDegree_lt h
  refine ⟨fun h0 ↦ ?_, hd⟩
  rw [h0, natDegree_zero] at hd
  omega

theorem tPoly_ne_zero {c : Circuit} (S : Shape c) (h16 : minLogStack ≤ c.logN) {α : E} (hα : α ∉ alphaBad c) :
    tPoly c α ≠ 0 := by
  have h36 := S.logN_le_ext
  have hch := natDegree_chPoly_le c α
  have hpos := Nat.two_pow_pos c.logN
  have hσ0 : C α + sigmaPoly c ≠ 0 := by
    intro h0
    have := congrArg (eval (omega 0)) h0
    rw [Polynomial.eval_add, eval_C, sigmaPoly_eval_omega h16 h36 hpos, Polynomial.eval_zero] at this
    refine hα (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨0, mem_range.mpr hpos, ?_⟩)))
    exact (CharTwo.add_eq_zero.mp this).symm
  have hc : chPoly c α ≠ 0 := mul_ne_zero (X_add_C_ne_zero α |> fun h ↦ by rwa [add_comm]) hσ0
  have hy1 := (add_ne_zero_of_deg (p := chPoly c α) (q := X * QuotientSecurity.digitPoly c.logN)
    (by rw [natDegree_xz]; omega)).1
  have hy2 := (add_ne_zero_of_deg (p := chPoly c α)
    (q := X * QuotientSecurity.digitPoly c.logN * QuotientSecurity.digitPoly c.logN)
    (by rw [natDegree_xzz, pow_succ]; omega)).1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (digit_ne_zero _) hy1) hy2) hc

/-- There are at most `2^28` degenerate `t`. -/
theorem card_tBad (c : Circuit) (α : E) : (tBad c α).card ≤ 2 ^ 28 := by
  unfold tBad
  split
  · rename_i h24
    have hch := natDegree_chPoly_le c α
    have h1 : (chPoly c α + X * QuotientSecurity.digitPoly c.logN).natDegree ≤ 2 ^ c.logN + 1 :=
      (natDegree_add_le _ _).trans (max_le (by omega) (by rw [natDegree_xz]))
    have h2 : (chPoly c α + X * QuotientSecurity.digitPoly c.logN * QuotientSecurity.digitPoly c.logN).natDegree ≤
        2 ^ (c.logN + 1) + 1 :=
      (natDegree_add_le _ _).trans (max_le (by rw [pow_succ]; omega) (by rw [natDegree_xzz]))
    have hP : (tPoly c α).natDegree ≤ 2 ^ c.logN + (2 ^ c.logN + 1) + (2 ^ (c.logN + 1) + 1) + 2 ^ c.logN := by
      unfold tPoly
      refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
        (natDegree_mul_le.trans (Nat.add_le_add (natDegree_digit _).le h1)) h2)) hch)
    have hb : 2 ^ c.logN ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) h24
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hP.trans ?_))
    rw [pow_succ]
    omega
  · simp

/-- **Off `alphaBad` and `tBad`, the check's factors are nonzero.** -/
theorem tPoly_eval_ne {c : Circuit} (S : Shape c) (h16 : minLogStack ≤ c.logN) (h24 : c.logN ≤ 24) {α t : E}
    (hα : α ∉ alphaBad c) (ht : t ∉ tBad c α) : (tPoly c α).eval t ≠ 0 := by
  intro h0
  refine ht ?_
  unfold tBad
  simp only [h24, ↓reduceIte]
  rw [Multiset.mem_toFinset, mem_roots (tPoly_ne_zero S h16 hα)]
  exact h0

/-- **The honest check passes off `alphaBad` and `tBad`**: `valuesAll ≠ 0` with `σ(t)` the setup's. -/
theorem valuesAll_ne {c : Circuit} (S : Shape c) (h16 : minLogStack ≤ c.logN) (h24 : c.logN ≤ 24) (head : Head)
    (a : Array E) (hα : head.alpha ∉ alphaBad c) (ht : head.t ∉ tBad c head.alpha) :
    valuesAll (VerifierSpec.of c) head a ((sigmaPoly c).eval head.t) ≠ 0 := by
  have hP := tPoly_eval_ne S h16 h24 hα ht
  unfold tPoly chPoly at hP
  simp only [Polynomial.eval_mul, Polynomial.eval_add, eval_C, eval_X, QuotientSecurity.digitPoly_eval] at hP
  have hZ : sq^[c.logN] head.t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hP))
  have hfr := valuesFraction_den_ne S hZ (gammasOf (VerifierSpec.of c) head.gamma)
    (valuesCells (VerifierSpec.of c) head a)
  have hps := publicSide_den_ne hα head.scalars.toArray (gammasOf (VerifierSpec.of c) head.gamma)
  unfold valuesAll quotientAll
  simp only
  rw [show at! (digits head.t (VerifierSpec.of c).logN) ((digits head.t (VerifierSpec.of c).logN).size - 1) =
    sq^[c.logN] head.t from topDigit_digits head.t c.logN]
  have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hP))
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hP)
  have h3 := right_ne_zero_of_mul hP
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hZ h1) h2) hfr) hps) h3

end Pi2.Complete.Alg

/-- info: 'Pi2.Complete.Alg.valuesAll_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Complete.Alg.valuesAll_ne

end
