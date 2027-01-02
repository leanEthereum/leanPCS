-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Membership.F1.Identity
public import Membership.F1.Conic

@[expose] public section

/-!
# The three challenges, and the rounds' error

* **`α`** (`card_round1_le5`, `docs/membership.md` §3): if the cells of `W` fail the relation, at most
  `E1 = 2n + d + 4` values `α ∈ E` admit a consistent second message: the labels (`n`), the roots of
  `D_u D_v(0)` (`4`), and off them `Half.lean`'s `card_round1_half` (`n + d`) through the sum by the layout
  (`consistent_sum`) and the identity on `T'` (`identityOnT'_of`); no error and the copies give the relation
  (`sat_of_errOf`). Needs (P5z) and `Y³ ∉ K`.
* **`s`** (`card_round2_le5`, step 2): the identity has degree `≤ 4 n'` (`natDegree_identity5_le`), so if the
  second message is not consistent, at most `D2 = 4 n'` points `s` make it vanish.
* **`t, r`** (step 1): with the true values the copy claim is the identity at `s` (`copyCheck_true`); a wrong
  revealed triple `(X, C, V + Y)` passes the conic witness claim for at most two `t` (`card_conic_le`, `Conic.lean`),
  a wrong `(next_u, next_v)` the wiring claim for at most one `r` (`card_wiring_le`, by `card_affine_le_one`).
* **The states** (`card_state₂_le`, `card_state₄_le`): the first two rounds' bad challenges, `E1 ≤ 3 n + 4`
  (`E1_le`).
-/

open Finset Polynomial
open scoped ENNReal

namespace Membership.F1

open Membership.F1 (Wiring Cell Term Params label pinCount)

variable {K E : Type*} [Field K] [DecidableEq K] [CharP K 2] [Field E] [Algebra K E]
variable {P : Params K} (Y3 : E)

/-! ### The first challenge -/

omit [CharP K 2] in
/-- There are four cells a row. -/
theorem card_cells [CharP K 2] (P : Params K) : Fintype.card (Cell P.R') = 4 * P.R'.card := by
  simp [Fintype.card_prod, mul_comm]

open Classical in
/-- **The first challenge** (`docs/membership.md` §3): under (P5z) and `Y³ ∉ K`, if the cells of the first message
fail the relation, at most `E1 = 2n + d + 4` values `α` admit a consistent second message. -/
theorem card_round1_le5 [CharP E 2] [Fintype E] [DecidableEq E] (hP : P.P5z) (I : Index P)
    (stmt : Params.Stmt K) (g : Msg₁ P) (hY : Y3 ∉ Set.range (algebraMap K E))
    (hsat : ¬ P.Sat stmt (cells P g.1)) :
    (univ.filter fun α : E => ∃ R : Msg₂ P E, Consistent Y3 I stmt g.1 R.1 α).card ≤ E1 P := by
  have hbad : ¬ ((∀ c, cells P g.1 (P.wiring.σ c) = cells P g.1 c) ∧
      ∀ t, errOf P (fun y => (kapPoly P stmt g.1).eval y) (fun y => (zPoly P g.1).eval y) t = 0) :=
    fun h => hsat (sat_of_errOf P stmt g.1 h)
  have h1 := card_round1_half P hP (cells P g.1) (fun y => (kapPoly P stmt g.1).eval y)
    (fun y => (zPoly P g.1).eval y) (hz_of P g.1) (hk0_of P stmt g.1) (hk1_of P stmt g.1) hY hbad
  -- The labels.
  have hL : (univ.filter fun α : E => ∃ x, α + algebraMap K E (P.ℓ x) = 0).card ≤
      Fintype.card (Cell P.R') := by
    have hlab : (univ.filter fun α : E => ∃ x, α + algebraMap K E (P.ℓ x) = 0) ⊆
        univ.image fun x => -algebraMap K E (P.ℓ x) := fun α hα => by
      obtain ⟨x, hx⟩ := (mem_filter.mp hα).2
      exact mem_image.mpr ⟨x, mem_univ _, (eq_neg_of_add_eq_zero_left hx).symm⟩
    exact (card_le_card hlab).trans (card_image_le.trans (by simp))
  -- The roots of `D_u D_v(0)`.
  set Z0 : Finset E := univ.image (![0, (mapE I.sigmaU).eval 0, algebraMap K E (P.γ + 1), (mapE I.sigmaV).eval 0] :
    Fin 4 → E) with hZ0def
  have hZ0 : Z0.card ≤ 4 := card_image_le.trans (by simp)
  have hsub : (univ.filter fun α : E => ∃ R : Msg₂ P E, Consistent Y3 I stmt g.1 R.1 α) ⊆
      (univ.filter fun α : E => ∃ x, α + algebraMap K E (P.ℓ x) = 0) ∪ Z0 ∪
        (univ.filter fun α : E => (∀ c, α + algebraMap K E (P.ℓ c) ≠ 0) ∧
          ∃ h : K → E, IdentityOnT' P (cells P g.1) (fun y => (kapPoly P stmt g.1).eval y)
            (fun y => (zPoly P g.1).eval y) α Y3 h ∧ ∑ y ∈ P.T', h y = 0) := by
    intro α hα
    obtain ⟨R, hR⟩ := (mem_filter.mp hα).2
    by_cases hx : ∃ x, α + algebraMap K E (P.ℓ x) = 0
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hx⟩))
    by_cases h0 : (DuPoly I α * DvPoly I α).eval 0 = 0
    · refine mem_union_left _ (mem_union_right _ ?_)
      simp only [DuPoly, DvPoly, eval_mul, eval_add, eval_C, eval_X, add_zero, mul_eq_zero] at h0
      rw [hZ0def, mem_image]
      rcases h0 with (h | h) | (h | h)
      · exact ⟨0, mem_univ _, by simp [h]⟩
      · exact ⟨1, mem_univ _, by simp [CharTwo.add_eq_zero.mp h]⟩
      · exact ⟨2, mem_univ _, by simp [CharTwo.add_eq_zero.mp h]⟩
      · exact ⟨3, mem_univ _, by simp [CharTwo.add_eq_zero.mp h]⟩
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun c hc => hx ⟨c, hc⟩, ?_⟩)
      obtain ⟨hp, -, hdiv, hs⟩ := consistent_sum Y3 I stmt g.1 R.1 R.2.2.2.1 α hR h0
      exact ⟨_, identityOnT'_of Y3 I stmt g.1 R.1 α hp hdiv, hs⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ Fintype.card (Cell P.R') + 4 + (Fintype.card (Cell P.R') + dCount P.wiring.σ (own P.wiring)) :=
        Nat.add_le_add (Nat.add_le_add hL hZ0) h1
    _ = E1 P := by unfold E1; ring

/-! ### The second challenge: the identity's degree -/

omit [DecidableEq K] [CharP K 2] in
/-- `∏ (X - a i)` over `s` has degree at most `|s|`. -/
theorem natDegree_prod_sub_C_le [DecidableEq K] [CharP K 2] {ι : Type*} (s : Finset ι) (a : ι → K) :
    (∏ i ∈ s, (X - C (a i))).natDegree ≤ s.card := by
  refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
  rw [sum_congr rfl fun i _ => natDegree_X_sub_C (a i)]
  simp

omit [DecidableEq K] [CharP K 2] [Field E] [Algebra K E] in
/-- Mapping to `E` does not raise the degree. -/
theorem natDegree_mapE_le [DecidableEq K] [CharP K 2] [Field E] [Algebra K E]
    (p : K[X]) : (mapE p : E[X]).natDegree ≤ p.natDegree := natDegree_map_le

omit [DecidableEq K] [CharP K 2] in
/-- Composing with `X + 1` does not raise the degree. -/
theorem natDegree_comp_X_add_one_le [DecidableEq K] [CharP K 2]
    (p : K[X]) : (p.comp (X + 1)).natDegree ≤ p.natDegree := by
  refine natDegree_comp_le.trans ?_
  have : ((X : K[X]) + 1).natDegree ≤ 1 := by compute_degree
  calc p.natDegree * (X + 1 : K[X]).natDegree ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ this
    _ = _ := mul_one _

/-- The pin polynomial has degree at most `7`. -/
theorem natDegree_pinPoly_le (P : Params K) (stmt : Params.Stmt K) : (pinPoly P stmt).natDegree ≤ 7 := by
  by_cases h : pinPoly P stmt = 0
  · rw [h, natDegree_zero]; omega
  · have hd := Lagrange.degree_interpolate_lt (s := (univ : Finset (Fin pinCount))) (v := pinPos P) (r := stmt)
      (pinPos_injective P).injOn
    rw [card_univ, Fintype.card_fin] at hd
    have := (natDegree_lt_iff_degree_lt h).mpr hd
    have h8 : pinCount = 8 := rfl
    omega

/-- `T'` has at least `16` positions. -/
theorem sixteen_le_card_T' (P : Params K) : 16 ≤ P.T'.card := by
  rw [card_T']; have := eight_le_card_R' P; omega

/-- **The denominators' degrees**: `D_u` and `D_v` have degree at most `n'`. -/
theorem natDegree_D_le (I : Index P) (α : E) :
    (DuPoly I α).natDegree ≤ P.T'.card ∧ (DvPoly I α).natDegree ≤ P.T'.card := by
  have hsu := I.hdu
  have hsv := I.hdv
  have hX : (X : E[X]).natDegree ≤ 1 := natDegree_X_le
  have hCα := (natDegree_C (R := E) α).le
  have hCγ := (natDegree_C (R := E) (algebraMap K E (P.γ + 1))).le
  have hmU := natDegree_mapE_le (E := E) I.sigmaU
  have hmV := natDegree_mapE_le (E := E) I.sigmaV
  generalize P.T'.card = N at hsu hsv
  constructor
  · unfold DuPoly
    refine natDegree_mul_le_of_le (m := 1) (n := N - 1) ?_ ?_ |>.trans (by omega)
    · exact natDegree_add_le_of_degree_le (hCα.trans (by omega)) hX
    · exact natDegree_add_le_of_degree_le (hCα.trans (by omega)) (hmU.trans (by omega))
  · unfold DvPoly
    refine natDegree_mul_le_of_le (m := 1) (n := N - 1) ?_ ?_ |>.trans (by omega)
    · exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (hCα.trans (by omega)) hX)
        (hCγ.trans (by omega))
    · exact natDegree_add_le_of_degree_le (hCα.trans (by omega)) (hmV.trans (by omega))

/-- **The wiring factors' degrees**: `S_u` and `S_v` have degree at most `n' - 1`. -/
theorem natDegree_S_le (I : Index P) :
    (SuPoly I).natDegree ≤ P.T'.card - 1 ∧ (SvPoly I).natDegree ≤ P.T'.card - 1 := by
  have hN := sixteen_le_card_T' P
  have hsu := I.hdu
  have hsv := I.hdv
  have hXK : (X : K[X]).natDegree ≤ 1 := natDegree_X_le
  have hCγK := (natDegree_C (R := K) (P.γ + 1)).le
  generalize P.T'.card = N at hN hsu hsv
  constructor
  · unfold SuPoly
    exact natDegree_add_le_of_degree_le (hXK.trans (by omega)) (by omega)
  · unfold SvPoly
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (hXK.trans (by omega))
      (hCγK.trans (by omega))) (by omega)

/-- **`κ`'s and `z`'s degrees**: `κ = (Z'/Z_{P'}) (ũ + v)` at most `2 n' - 1`, `z = Z_{R'+1} G` at
most `3 n' - 2`. -/
theorem natDegree_kap_z_le (stmt : Params.Stmt K) (g : Msg₁ P) :
    (kapPoly P stmt g.1).natDegree ≤ 2 * P.T'.card - 1 ∧
      (zPoly P g.1).natDegree ≤ 3 * P.T'.card - 2 := by
  have hN := sixteen_le_card_T' P
  obtain ⟨g, hu, hv⟩ := g
  dsimp only
  have hR1 : (vRows1 P).natDegree ≤ P.T'.card :=
    (natDegree_prod_sub_C_le _ _).trans (by rw [card_T']; omega)
  have hcp : (cofPins P).natDegree ≤ P.T'.card :=
    (natDegree_prod_sub_C_le _ _).trans (card_le_card sdiff_subset)
  have hpin := natDegree_pinPoly_le P stmt
  have hcu := natDegree_comp_X_add_one_le g.u
  have hcv := natDegree_comp_X_add_one_le g.v
  generalize P.T'.card = N at hN hu hv hR1 hcp
  constructor
  · unfold kapPoly
    refine (natDegree_mul_le_of_le (m := N) (n := N - 1) hcp ?_).trans (by omega)
    exact natDegree_add_le_of_degree_le (by omega) (hpin.trans (by omega))
  · have hG : (gPoly g).natDegree ≤ 2 * N - 2 := by
      unfold gPoly
      refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (by omega) (hcu.trans (by omega))) (hcv.trans (by omega))) ?_
      exact (natDegree_mul_le_of_le (m := N - 1) (n := N - 1) (by omega) (hcv.trans (by omega))).trans
        (by omega)
    unfold zPoly
    exact (natDegree_mul_le_of_le hR1 hG).trans (by omega)

/-- **The rest's degree**: at most `3 n' - 1`. -/
theorem natDegree_restPoly_le (I : Index P) (stmt : Params.Stmt K) (g : Msg₁ P) (α : E) :
    (restPoly Y3 I stmt g.1 α).natDegree ≤ 3 * P.T'.card - 1 := by
  have hN := sixteen_le_card_T' P
  obtain ⟨hDu, hDv⟩ := natDegree_D_le I α
  obtain ⟨hSu, hSv⟩ := natDegree_S_le I
  obtain ⟨hkap, hz⟩ := natDegree_kap_z_le stmt g
  obtain ⟨g, hu, hv⟩ := g
  dsimp only at hkap hz ⊢
  have hcv := (natDegree_comp_X_add_one_le g.v).trans_lt hv
  have hCY := (natDegree_C (R := E) Y3).le
  generalize P.T'.card = N at hN hDu hDv hSu hSv hkap hz hu hv hcv
  have huS : (g.u * SuPoly I).natDegree ≤ 2 * N - 2 :=
    (natDegree_mul_le_of_le (m := N - 1) (n := N - 1) (by omega) hSu).trans (by omega)
  have hvS : (g.v.comp (X + 1) * SvPoly I).natDegree ≤ 2 * N - 2 :=
    (natDegree_mul_le_of_le (m := N - 1) (n := N - 1) (by omega) hSv).trans (by omega)
  unfold restPoly
  have t1 := natDegree_mul_le_of_le ((natDegree_mapE_le (E := E) _).trans huS) hDv
  have t2 := natDegree_mul_le_of_le ((natDegree_mapE_le (E := E) _).trans hvS) hDu
  have t3 := natDegree_mul_le_of_le ((natDegree_mapE_le (E := E) _).trans hkap) hDv
  have t4 := (natDegree_mapE_le (E := E) _).trans hz
  have t5 : (mapE (kapPoly P stmt g) * DvPoly I α + mapE (zPoly P g)).natDegree ≤ 3 * N - 1 :=
    natDegree_add_le_of_degree_le (t3.trans (by omega)) (t4.trans (by omega))
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (t1.trans (by omega))
    (t2.trans (by omega))) ?_
  exact (natDegree_mul_le_of_le hCY t5).trans (by omega)

/-- **The quotient's and `y h`'s degrees**: `q = A₀ + ζ A₁` and `P = B₀ + ζ B₁` at most `2 n'`. -/
theorem natDegree_q_xh_le (R : Msg₂ P E) :
    (qPoly P R.1).natDegree ≤ 2 * P.T'.card ∧ (xhPoly P R.1).natDegree ≤ 2 * P.T'.card := by
  obtain ⟨R, hA0, hA1, hB0, hB1⟩ := R
  dsimp only
  have hZ : (vT' P).natDegree ≤ P.T'.card := natDegree_prod_sub_C_le _ _
  have hzeta : (zeta P : E[X]).natDegree ≤ P.T'.card + 1 :=
    natDegree_mul_le_of_le ((natDegree_mapE_le (E := E) _).trans hZ) natDegree_X_le
  generalize P.T'.card = N at hA0 hA1 hB0 hB1 hzeta ⊢
  constructor
  · unfold qPoly
    exact natDegree_add_le_of_degree_le (by omega)
      ((natDegree_mul_le_of_le hzeta (le_refl R.A₁.natDegree)).trans (by omega))
  · unfold xhPoly
    exact natDegree_add_le_of_degree_le (by omega)
      ((natDegree_mul_le_of_le hzeta (le_refl R.B₁.natDegree)).trans (by omega))

/-- **The identity's degree**: at most `4 n'`, from its terms' (`natDegree_D_le`,
`natDegree_restPoly_le`, `natDegree_q_xh_le`). -/
theorem natDegree_identity5_le (I : Index P) (stmt : Params.Stmt K) (g : Msg₁ P) (R : Msg₂ P E) (α : E) :
    (identity Y3 I stmt g.1 R.1 α).natDegree ≤ 4 * P.T'.card := by
  have hN := sixteen_le_card_T' P
  obtain ⟨hDu, hDv⟩ := natDegree_D_le I α
  obtain ⟨hq, hP⟩ := natDegree_q_xh_le R
  have hrest := natDegree_restPoly_le Y3 I stmt g α
  have hX : (X : E[X]).natDegree ≤ 1 := natDegree_X_le
  have hZ : (vT' P).natDegree ≤ P.T'.card := natDegree_prod_sub_C_le _ _
  have hmZ := natDegree_mapE_le (E := E) (vT' P)
  unfold identity
  have t1 := natDegree_mul_le_of_le (natDegree_mul_le_of_le hX (hmZ.trans hZ)) hq
  have t2 := natDegree_mul_le_of_le (natDegree_mul_le_of_le hDu hDv) hP
  have t3 := natDegree_mul_le_of_le hX hrest
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (t1.trans (by omega))
    (t2.trans (by omega))) (t3.trans (by omega))

open Classical in
/-- **The second challenge** (`docs/membership.md` §3): if the second message is not consistent, at most
`D2 = 4 n'` points `s` make the identity vanish. -/
theorem card_round2_le5 [Fintype E] (I : Index P) (stmt : Params.Stmt K) (g : Msg₁ P) (R : Msg₂ P E) (α : E)
    (h : ¬ Consistent Y3 I stmt g.1 R.1 α) :
    (univ.filter fun s : E => ConsistentAt Y3 I stmt g.1 R.1 α s).card ≤ D2 P := by
  have h0 : identity Y3 I stmt g.1 R.1 α ≠ 0 := h
  calc (univ.filter fun s : E => ConsistentAt Y3 I stmt g.1 R.1 α s).card
      ≤ (identity Y3 I stmt g.1 R.1 α).roots.toFinset.card := card_le_card fun s hs => by
        rw [mem_filter] at hs
        rw [Multiset.mem_toFinset, mem_roots h0, IsRoot.def]
        exact hs.2
    _ ≤ Multiset.card (identity Y3 I stmt g.1 R.1 α).roots := Multiset.toFinset_card_le _
    _ ≤ (identity Y3 I stmt g.1 R.1 α).natDegree := card_roots' _
    _ ≤ D2 P := natDegree_identity5_le Y3 I stmt g R α

/-! ### The third challenge: the copy claim at the true values, the wiring claim's binding -/

omit [CharP K 2] [Field E] [Algebra K E] in
/-- With the true triple, the copy claim is the identity at `s`. -/
theorem copyCheck_true [CharP K 2] [Field E] [Algebra K E] {P : Params K} (Y3 : E)
    (I : Index P) (stmt : Params.Stmt K) (g : WMsg K) (R : TMsg E) (α s : E) :
    copyCheck Y3 P stmt R α s (trueTriple g s) ((mapE I.sigmaU).eval s) ((mapE I.sigmaV).eval s) ↔
      ConsistentAt Y3 I stmt g R α s := by
  unfold copyCheck ConsistentAt trueTriple
  simp only [identity, restPoly, DuPoly, DvPoly, SuPoly, SvPoly, kapPoly, zPoly, gPoly, mapE,
    Polynomial.map_mul, Polynomial.map_add, Polynomial.map_comp, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_C, eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  constructor <;> intro h <;> linear_combination h

/-- An affine function of one variable, not zero, has at most one root. -/
theorem card_affine_le_one [Fintype E] [DecidableEq E] (A0 A1 : E) (h : ¬ (A0 = 0 ∧ A1 = 0)) :
    (univ.filter fun c : E => A0 + c * A1 = 0).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  by_cases hA1 : A1 = 0
  · rw [hA1, mul_zero, add_zero] at ha
    exact absurd ⟨ha, hA1⟩ h
  · exact mul_right_cancel₀ hA1 (by linear_combination ha - hb)

open Classical in
/-- **The wiring claim binds `(next_u, next_v)`**: wrong values pass for at most one `r`. -/
theorem card_wiring_le [Fintype E] (a b nU nV : E) (h : ¬ (nU = a ∧ nV = b)) :
    (univ.filter fun r : E => (1 + r) * a + r * b = (1 + r) * nU + r * nV).card ≤ 1 := by
  refine (card_le_card fun r hr => ?_).trans (card_affine_le_one (a - nU) ((b - nV) + (a - nU)) ?_)
  · simp only [mem_filter, mem_univ, true_and] at hr ⊢
    linear_combination hr
  · rintro ⟨h0, h1⟩
    exact h ⟨(sub_eq_zero.mp h0).symm, (sub_eq_zero.mp (by linear_combination h1 - h0)).symm⟩

/-! ### The states, and the rounds' error -/

variable [CharP E 2] [Fintype E] [DecidableEq E]

open Classical in
/-- **The first challenge, as states.** -/
theorem card_state₂_le (hP : P.P5z) (hY : Y3 ∉ Set.range (algebraMap K E)) (I : Index P)
    (stmt : Params.Stmt K) (g : Msg₁ P) (h : ¬ State₁ stmt g) :
    (univ.filter fun α : E => State₂ Y3 I stmt g α).card ≤ E1 P := by
  refine le_trans (card_le_card fun α hα => ?_) (card_round1_le5 Y3 hP I stmt g hY h)
  rw [mem_filter] at hα ⊢
  exact ⟨hα.1, hα.2.resolve_left h⟩

open Classical in
omit [CharP E 2] [Fintype E] [DecidableEq E] in
/-- **The second challenge, as states.** -/
theorem card_state₄_le [CharP E 2] [Fintype E] [DecidableEq E]
    (I : Index P) (stmt : Params.Stmt K) (g : Msg₁ P) (α : E) (R : Msg₂ P E)
    (h : ¬ State₃ Y3 I stmt g α R) :
    (univ.filter fun s : E => State₄ Y3 I stmt g α R s).card ≤ D2 P := by
  have hc : ¬ Consistent Y3 I stmt g.1 R.1 α := fun h' => h (Or.inr h')
  refine le_trans (card_le_card fun s hs => ?_) (card_round2_le5 Y3 I stmt g R α hc)
  rw [mem_filter] at hs ⊢
  exact ⟨hs.1, hs.2.resolve_left h⟩

omit [CharP K 2] in
/-- `E1` is at most three times the number of cells plus `4`. -/
theorem E1_le [CharP K 2] (P : Params K) : E1 P ≤ 3 * Fintype.card (Cell P.R') + 4 := by
  have := dCount_le P.wiring.σ (own P.wiring)
  unfold E1
  omega

end Membership.F1

end
