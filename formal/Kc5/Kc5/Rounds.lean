-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-J3; `docs/membership/V5Z.md` §3): v5z's three challenges and the rounds'
-- error, in the style of `formal/Kc3/{RoundOne,RoundTwo,RoundThree,States}.lean`.
import Kc5.Identity
import Kc5.Conic

/-!
# The three challenges, and the rounds' error

* **`α`** (`card_round1_le5`, `V5Z.md` §3 step 4): if the cells of `W` fail the relation, at most
  `E1 = 2n + d + 4` values `α ∈ E` admit a consistent second message: the labels (`n`), the roots of
  `D_u D_v(0)` (`4`), and off them `Kc5.Half`'s `card_round1_half` (`n + d`) through the sum by the layout
  (`consistent_sum5`) and the identity on `T'` (`identityOnT'_of`); no error and the copies give the relation
  (`sat_of_errOf`). Needs (P5z) and `Y³ ∉ K`.
* **`s`** (`card_round2_le5`, step 2): the identity has degree `≤ 4 n'` (`natDegree_identity5_le`), so if the
  second message is not consistent, at most `D2 = 4 n'` points `s` make it vanish.
* **`c₀, c₂₃, r`** (`card_round3_le5`, step 1): with the true values the copy claim is the identity at `s`
  (`copyCheck_true`); a wrong `(X, C, Y, V)` passes the witness claim for at most `2|E|` pairs `(c₀, c₂₃)`
  (`card_witness_le`: the rank-one points `(1 + c₂₃, c₂₃) ⊗ (1 + c₀, c₀)` span `E⁴`, and the partial values
  determine the values), a wrong `(next_u, next_v)` the wiring claim for at most one `r` (`card_wiring_le`): at
  most `3|E|²` triples.
* **The states** (`card_state₂_le`, `card_state₄_le`, `card_state₆_le`) and **the rounds' error**
  `roundError = E1/|E|` (`round₁_le`, `round₂_le`, `round₃_le`); at the deployed size (`|R'| = 2^22`,
  `|E| = 2^192`) at most `2^-166` (`roundError_deployed`).
-/

set_option linter.unusedSectionVars false

open Finset Polynomial
open scoped ENNReal

namespace Kc5

open V5zCore.Kc5 (Wiring Cell Term Params label gate pinCount)

variable {K E : Type*} [Field K] [DecidableEq K] [Field E] [Algebra K E]
variable {P : Params K} (Y3 : E)

/-! ### The first challenge -/

theorem card_cells (P : Params K) : Fintype.card (Cell P.R') = 4 * P.R'.card := by
  simp [Fintype.card_prod, mul_comm]

open Classical in
/-- **The first challenge** (`V5Z.md` §3, step 4): under (P5z) and `Y³ ∉ K`, if the cells of the first message
fail the relation, at most `E1 = 2n + d + 4` values `α` admit a consistent second message. -/
theorem card_round1_le5 [CharP K 2] [CharP E 2] [Fintype E] [DecidableEq E] (hP : P.P5z) (I : Index P)
    (stmt : Params.Stmt K) (g : Msg₁ P) (hY : Y3 ∉ Set.range (algebraMap K E))
    (hsat : ¬ P.Sat stmt (cells P g.1)) :
    (univ.filter fun α : E => ∃ R : Msg₂ P E, Consistent5 Y3 I stmt g.1 R.1 α).card ≤ E1 P := by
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
  set Z0 : Finset E := univ.image (![0, (mapE I.sigmaU).eval 0, algebraMap K E P.γ, (mapE I.sigmaV).eval 0] :
    Fin 4 → E) with hZ0def
  have hZ0 : Z0.card ≤ 4 := card_image_le.trans (by simp)
  have hsub : (univ.filter fun α : E => ∃ R : Msg₂ P E, Consistent5 Y3 I stmt g.1 R.1 α) ⊆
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
      obtain ⟨hp, -, hdiv, hs⟩ := consistent_sum5 Y3 I stmt g.1 R.1 R.2.2.2.1 α hR h0
      exact ⟨_, identityOnT'_of Y3 I stmt g.1 R.1 α hp hdiv, hs⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ Fintype.card (Cell P.R') + 4 + (Fintype.card (Cell P.R') + dCount P.wiring.σ (own P.wiring)) :=
        Nat.add_le_add (Nat.add_le_add hL hZ0) h1
    _ = E1 P := by unfold E1; ring

/-! ### The second challenge: the identity's degree -/

theorem natDegree_prod_sub_C_le {ι : Type*} (s : Finset ι) (a : ι → K) :
    (∏ i ∈ s, (X - C (a i))).natDegree ≤ s.card := by
  refine (natDegree_prod_le _ _).trans (le_of_eq ?_)
  rw [sum_congr rfl fun i _ => natDegree_X_sub_C (a i)]
  simp

theorem natDegree_mapE_le (p : K[X]) : (mapE p : E[X]).natDegree ≤ p.natDegree := natDegree_map_le

theorem natDegree_comp_X_add_one_le (p : K[X]) : (p.comp (X + 1)).natDegree ≤ p.natDegree := by
  refine natDegree_comp_le.trans ?_
  have : ((X : K[X]) + 1).natDegree ≤ 1 := by compute_degree
  calc p.natDegree * (X + 1 : K[X]).natDegree ≤ p.natDegree * 1 := Nat.mul_le_mul_left _ this
    _ = _ := mul_one _

theorem natDegree_pinPoly_le (P : Params K) (stmt : Params.Stmt K) : (pinPoly P stmt).natDegree ≤ 10 := by
  by_cases h : pinPoly P stmt = 0
  · rw [h, natDegree_zero]; omega
  · have hd := Lagrange.degree_interpolate_lt (s := (univ : Finset (Fin pinCount))) (v := pinPos P) (r := stmt)
      (pinPos_injective P).injOn
    rw [card_univ, Fintype.card_fin] at hd
    have := (natDegree_lt_iff_degree_lt h).mpr hd
    have h11 : pinCount = 11 := rfl
    omega

set_option maxHeartbeats 1000000 in
/-- **The identity's degree**: at most `4 n'`. -/
theorem natDegree_identity5_le (I : Index P) (stmt : Params.Stmt K) (g : Msg₁ P) (R : Msg₂ P E) (α : E) :
    (identity5 Y3 I stmt g.1 R.1 α).natDegree ≤ 4 * P.T'.card := by
  have hN : 22 ≤ P.T'.card := by rw [card_T']; have := eleven_le_card_R' P; omega
  obtain ⟨g, hu, hv⟩ := g
  obtain ⟨R, hA0, hA1, hB0, hB1⟩ := R
  have hsu := I.hdu
  have hsv := I.hdv
  have hZ : (vT' P).natDegree ≤ P.T'.card := natDegree_prod_sub_C_le _ _
  have hR1 : (vRows1 P).natDegree ≤ P.T'.card :=
    (natDegree_prod_sub_C_le _ _).trans (by rw [card_T']; omega)
  have hcp : (cofPins P).natDegree ≤ P.T'.card := (natDegree_prod_sub_C_le _ _).trans (card_le_card sdiff_subset)
  have hpin := natDegree_pinPoly_le P stmt
  have hX : (X : E[X]).natDegree ≤ 1 := natDegree_X_le
  have hXK : (X : K[X]).natDegree ≤ 1 := natDegree_X_le
  have hCα := (natDegree_C (R := E) α).le
  have hCY := (natDegree_C (R := E) Y3).le
  have hCγ := (natDegree_C (R := E) (algebraMap K E P.γ)).le
  have hCγK := (natDegree_C (R := K) P.γ).le
  have hmU := natDegree_mapE_le (E := E) I.sigmaU
  have hmV := natDegree_mapE_le (E := E) I.sigmaV
  have hmZ := natDegree_mapE_le (E := E) (vT' P)
  have hcu := natDegree_comp_X_add_one_le g.u
  have hcv := natDegree_comp_X_add_one_le g.v
  generalize P.T'.card = N at hN hu hv hA0 hA1 hB0 hB1 hsu hsv hZ hR1 hcp
  have hDu : (DuPoly I α).natDegree ≤ N := by
    unfold DuPoly
    refine natDegree_mul_le_of_le (m := 1) (n := N - 1) ?_ ?_ |>.trans (by omega)
    · exact natDegree_add_le_of_degree_le (hCα.trans (by omega)) hX
    · exact natDegree_add_le_of_degree_le (hCα.trans (by omega)) (hmU.trans (by omega))
  have hDv : (DvPoly I α).natDegree ≤ N := by
    unfold DvPoly
    refine natDegree_mul_le_of_le (m := 1) (n := N - 1) ?_ ?_ |>.trans (by omega)
    · exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (hCα.trans (by omega)) hX)
        (hCγ.trans (by omega))
    · exact natDegree_add_le_of_degree_le (hCα.trans (by omega)) (hmV.trans (by omega))
  have hSu : (SuPoly I).natDegree ≤ N - 1 := by
    unfold SuPoly
    exact natDegree_add_le_of_degree_le (hXK.trans (by omega)) (by omega)
  have hSv : (SvPoly I).natDegree ≤ N - 1 := by
    unfold SvPoly
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (hXK.trans (by omega))
      (hCγK.trans (by omega))) (by omega)
  have huS : (g.u * SuPoly I).natDegree ≤ 2 * N - 2 :=
    (natDegree_mul_le_of_le (m := N - 1) (n := N - 1) (by omega) hSu).trans (by omega)
  have hvS : (g.v * SvPoly I).natDegree ≤ 2 * N - 2 :=
    (natDegree_mul_le_of_le (m := N - 1) (n := N - 1) (by omega) hSv).trans (by omega)
  have hkap : (kapPoly P stmt g).natDegree ≤ 2 * N - 1 := by
    unfold kapPoly
    refine (natDegree_mul_le_of_le (m := N) (n := N - 1) hcp ?_).trans (by omega)
    exact natDegree_add_le_of_degree_le (by omega) (hpin.trans (by omega))
  have hG : (gPoly g).natDegree ≤ 2 * N - 2 := by
    unfold gPoly
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (by omega) (hcv.trans (by omega))) (hcu.trans (by omega))) ?_
    exact (natDegree_mul_le_of_le (m := N - 1) (n := N - 1) (by omega) (hcu.trans (by omega))).trans
      (by omega)
  have hz : (zPoly P g).natDegree ≤ 3 * N - 2 := by
    unfold zPoly
    exact (natDegree_mul_le_of_le hR1 hG).trans (by omega)
  have hrest : (restPoly Y3 I stmt g α).natDegree ≤ 3 * N - 1 := by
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
  have hzeta : (zeta P : E[X]).natDegree ≤ N + 1 := natDegree_mul_le_of_le (hmZ.trans hZ) hX
  have hq : (qPoly P R).natDegree ≤ 2 * N := by
    unfold qPoly
    exact natDegree_add_le_of_degree_le (by omega)
      ((natDegree_mul_le_of_le hzeta (le_refl R.A₁.natDegree)).trans (by omega))
  have hP : (xhPoly P R).natDegree ≤ 2 * N := by
    unfold xhPoly
    exact natDegree_add_le_of_degree_le (by omega)
      ((natDegree_mul_le_of_le hzeta (le_refl R.B₁.natDegree)).trans (by omega))
  unfold identity5
  have t1 := natDegree_mul_le_of_le (natDegree_mul_le_of_le hX (hmZ.trans hZ)) hq
  have t2 := natDegree_mul_le_of_le (natDegree_mul_le_of_le hDu hDv) hP
  have t3 := natDegree_mul_le_of_le hX hrest
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (t1.trans (by omega))
    (t2.trans (by omega))) (t3.trans (by omega))

open Classical in
/-- **The second challenge** (`V5Z.md` §3, step 2): if the second message is not consistent, at most
`D2 = 4 n'` points `s` make the identity vanish. -/
theorem card_round2_le5 [Fintype E] (I : Index P) (stmt : Params.Stmt K) (g : Msg₁ P) (R : Msg₂ P E) (α : E)
    (h : ¬ Consistent5 Y3 I stmt g.1 R.1 α) :
    (univ.filter fun s : E => ConsistentAt5 Y3 I stmt g.1 R.1 α s).card ≤ D2 P := by
  have h0 : identity5 Y3 I stmt g.1 R.1 α ≠ 0 := h
  calc (univ.filter fun s : E => ConsistentAt5 Y3 I stmt g.1 R.1 α s).card
      ≤ (identity5 Y3 I stmt g.1 R.1 α).roots.toFinset.card := card_le_card fun s hs => by
        rw [mem_filter] at hs
        rw [Multiset.mem_toFinset, mem_roots h0, IsRoot.def]
        exact hs.2
    _ ≤ Multiset.card (identity5 Y3 I stmt g.1 R.1 α).roots := Multiset.toFinset_card_le _
    _ ≤ (identity5 Y3 I stmt g.1 R.1 α).natDegree := card_roots' _
    _ ≤ D2 P := natDegree_identity5_le Y3 I stmt g R α

/-! ### The third challenge: the witness and wiring claims' binding -/

/-- With the true values, the copy claim is the identity at `s`. -/
theorem copyCheck_true (I : Index P) (stmt : Params.Stmt K) (g : WMsg K) (R : TMsg E) (α s : E) :
    copyCheck Y3 P stmt R α s (trueVals g s) ((mapE I.sigmaU).eval s) ((mapE I.sigmaV).eval s) ↔
      ConsistentAt5 Y3 I stmt g R α s := by
  unfold copyCheck ConsistentAt5 trueVals
  simp only [identity5, restPoly, DuPoly, DvPoly, SuPoly, SvPoly, kapPoly, zPoly, gPoly, mapE,
    Polynomial.map_mul, Polynomial.map_add, Polynomial.map_comp, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_C, eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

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

/-- **The rank-one points span**: `a(c₀) + c₂₃ (a(c₀) + b(c₀)) = 0`, `a = A₀ + c₀ A₁`, `b = B₀ + c₀ B₁` not all
zero, at most `2|E|` pairs `(c₀, c₂₃)`. -/
theorem card_rankOne_le [Fintype E] [DecidableEq E] (A0 A1 B0 B1 : E)
    (h : ¬ (A0 = 0 ∧ A1 = 0 ∧ B0 = 0 ∧ B1 = 0)) :
    (univ.filter fun c : E × E =>
      (A0 + c.1 * A1) + c.2 * ((A0 + c.1 * A1) + (B0 + c.1 * B1)) = 0).card ≤ 2 * Fintype.card E := by
  set S0 := univ.filter fun c : E => A0 + c * A1 = 0 ∧ B0 + c * B1 = 0
  have hS0 : S0.card ≤ 1 := by
    by_cases hA : A0 = 0 ∧ A1 = 0
    · refine (card_le_card fun c hc => ?_).trans (card_affine_le_one B0 B1 fun hB => h ⟨hA.1, hA.2, hB⟩)
      simp only [S0, mem_filter, mem_univ, true_and] at hc ⊢
      exact hc.2
    · refine (card_le_card fun c hc => ?_).trans (card_affine_le_one A0 A1 hA)
      simp only [S0, mem_filter, mem_univ, true_and] at hc ⊢
      exact hc.1
  have hsub : (univ.filter fun c : E × E =>
      (A0 + c.1 * A1) + c.2 * ((A0 + c.1 * A1) + (B0 + c.1 * B1)) = 0) ⊆
      S0 ×ˢ univ ∪ univ.image fun c0 : E =>
        (c0, -(A0 + c0 * A1) / ((A0 + c0 * A1) + (B0 + c0 * B1))) := by
    rintro ⟨c0, c23⟩ hc
    simp only [mem_filter, mem_univ, true_and] at hc
    by_cases hab : (A0 + c0 * A1) + (B0 + c0 * B1) = 0
    · rw [hab, mul_zero, add_zero] at hc
      refine mem_union_left _ (mem_product.mpr ⟨?_, mem_univ _⟩)
      simp only [S0, mem_filter, mem_univ, true_and]
      exact ⟨hc, by linear_combination hab - hc⟩
    · refine mem_union_right _ (mem_image.mpr ⟨c0, mem_univ _, ?_⟩)
      refine Prod.ext rfl ?_
      simp only
      rw [div_eq_iff hab]
      linear_combination -hc
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ 1 * Fintype.card E + Fintype.card E := by
        rw [card_product, card_univ]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hS0) (card_image_le.trans (by simp))
    _ = _ := by ring

/-- `wRead` expanded: `a(c₀) + c₂₃ (a(c₀) + b(c₀))`. -/
theorem wRead_eq (c0 c23 s : E) (x : Fin 4 → E) :
    wRead c0 c23 s x =
      ((x 0 + s * (x 0 + x 1)) + c0 * ((x 0 + s * (x 0 + x 1)) + (x 0 + x 1))) +
        c23 * (((x 0 + s * (x 0 + x 1)) + c0 * ((x 0 + s * (x 0 + x 1)) + (x 0 + x 1))) +
          ((x 2 + s * (x 2 + x 3)) + c0 * ((x 2 + s * (x 2 + x 3)) + (x 2 + x 3)))) := by
  simp only [wRead, Fin.sum_univ_four, rankOne, partials, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

open Classical in
/-- **The witness claim binds `(X, C, Y, V)`**: wrong values pass for at most `2|E|` pairs `(c₀, c₂₃)`. -/
theorem card_witness_le [Fintype E] (s : E) (x y : Fin 4 → E) (hxy : x ≠ y) :
    (univ.filter fun c : E × E => wRead c.1 c.2 s x = wRead c.1 c.2 s y).card ≤ 2 * Fintype.card E := by
  set d : Fin 4 → E := x - y
  have hd : ¬ ((d 0 + s * (d 0 + d 1)) = 0 ∧ ((d 0 + s * (d 0 + d 1)) + (d 0 + d 1)) = 0 ∧
      (d 2 + s * (d 2 + d 3)) = 0 ∧ ((d 2 + s * (d 2 + d 3)) + (d 2 + d 3)) = 0) := by
    rintro ⟨h0, h1, h2, h3⟩
    have e01 : d 0 + d 1 = 0 := by linear_combination h1 - h0
    have e0 : d 0 = 0 := by linear_combination h0 - s * e01
    have e1 : d 1 = 0 := by linear_combination e01 - e0
    have e23 : d 2 + d 3 = 0 := by linear_combination h3 - h2
    have e2 : d 2 = 0 := by linear_combination h2 - s * e23
    have e3 : d 3 = 0 := by linear_combination e23 - e2
    refine hxy (funext fun i => ?_)
    have := (show d i = 0 by fin_cases i <;> assumption)
    simpa [d, sub_eq_zero] using this
  refine (card_le_card fun c hc => ?_).trans (card_rankOne_le _ _ _ _ hd)
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  rw [wRead_eq, wRead_eq] at hc
  simp only [d, Pi.sub_apply]
  linear_combination hc

open Classical in
/-- **The wiring claim binds `(next_u, next_v)`**: wrong values pass for at most one `r`. -/
theorem card_wiring_le [Fintype E] (a b nU nV : E) (h : ¬ (nU = a ∧ nV = b)) :
    (univ.filter fun r : E => (1 + r) * a + r * b = (1 + r) * nU + r * nV).card ≤ 1 := by
  refine (card_le_card fun r hr => ?_).trans (card_affine_le_one (a - nU) ((b - nV) + (a - nU)) ?_)
  · simp only [mem_filter, mem_univ, true_and] at hr ⊢
    linear_combination hr
  · rintro ⟨h0, h1⟩
    exact h ⟨(sub_eq_zero.mp h0).symm, (sub_eq_zero.mp (by linear_combination h1 - h0)).symm⟩

open Classical in
/-- **The third challenge** (`V5Z.md` §3, step 1): if the identity does not vanish at `s`, at most `3|E|²` of
the `|E|³` triples `(c₀, c₂₃, r)` make the verifier accept. -/
theorem card_round3_le5 [Fintype E] (I : Index P) (stmt : Params.Stmt K) (g : WMsg K) (R : TMsg E) (α s : E)
    (h : ¬ ConsistentAt5 Y3 I stmt g R α s) (vals : Fin 4 → E) (nU nV : E) :
    (univ.filter fun c : E × E × E => Accepts5 Y3 I stmt g R α s vals nU nV c.1 c.2.1 c.2.2).card ≤
      3 * Fintype.card E ^ 2 := by
  by_cases hv : trueVals g s = vals
  · by_cases hn : nU = (mapE I.sigmaU).eval s ∧ nV = (mapE I.sigmaV).eval s
    · -- With the true values the copy claim is the identity at `s`: nothing accepts.
      refine le_of_eq_of_le (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c _ hc => h ?_)) (Nat.zero_le _)
      rw [← hv, hn.1, hn.2] at hc
      exact (copyCheck_true Y3 I stmt g R α s).mp hc.2.2
    · -- Wrong `next`: the wiring claim.
      have hw := card_wiring_le _ _ nU nV hn
      refine (card_le_card (t := (univ ×ˢ (univ.filter fun r : E =>
        (1 + r) * (mapE I.sigmaU).eval s + r * (mapE I.sigmaV).eval s = (1 + r) * nU + r * nV)).image
          fun p : (E × E) × E => (p.1.1, p.1.2, p.2)) fun c hc => ?_).trans ?_
      · simp only [mem_filter, mem_univ, true_and] at hc
        exact mem_image.mpr ⟨((c.1, c.2.1), c.2.2), mem_product.mpr ⟨mem_univ _,
          mem_filter.mpr ⟨mem_univ _, hc.2.1⟩⟩, rfl⟩
      · refine card_image_le.trans ?_
        rw [card_product, card_univ, Fintype.card_prod]
        calc Fintype.card E * Fintype.card E * _ ≤ Fintype.card E * Fintype.card E * 1 :=
              Nat.mul_le_mul_left _ hw
          _ ≤ _ := by nlinarith
  · -- Wrong values: the witness claim.
    have hw := card_witness_le s (trueVals g s) vals hv
    refine (card_le_card (t := ((univ.filter fun c : E × E =>
      wRead c.1 c.2 s (trueVals g s) = wRead c.1 c.2 s vals) ×ˢ univ).image
        fun p : (E × E) × E => (p.1.1, p.1.2, p.2)) fun c hc => ?_).trans ?_
    · simp only [mem_filter, mem_univ, true_and] at hc
      exact mem_image.mpr ⟨((c.1, c.2.1), c.2.2), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc.1⟩,
        mem_univ _⟩, rfl⟩
    · refine card_image_le.trans ?_
      rw [card_product, card_univ]
      calc _ ≤ 2 * Fintype.card E * Fintype.card E := Nat.mul_le_mul_right _ hw
        _ ≤ _ := by nlinarith

/-! ### The states, and the rounds' error -/

variable [CharP K 2] [CharP E 2] [Fintype E] [DecidableEq E]

open Classical in
/-- **The first challenge, as states.** -/
theorem card_state₂_le (hP : P.P5z) (hY : Y3 ∉ Set.range (algebraMap K E)) (I : Index P)
    (stmt : Params.Stmt K) (g : Msg₁ P) (h : ¬ State₁ stmt g) :
    (univ.filter fun α : E => State₂ Y3 I stmt g α).card ≤ E1 P := by
  refine le_trans (card_le_card fun α hα => ?_) (card_round1_le5 Y3 hP I stmt g hY h)
  rw [mem_filter] at hα ⊢
  exact ⟨hα.1, hα.2.resolve_left h⟩

open Classical in
/-- **The second challenge, as states.** -/
theorem card_state₄_le (I : Index P) (stmt : Params.Stmt K) (g : Msg₁ P) (α : E) (R : Msg₂ P E)
    (h : ¬ State₃ Y3 I stmt g α R) :
    (univ.filter fun s : E => State₄ Y3 I stmt g α R s).card ≤ D2 P := by
  have hc : ¬ Consistent5 Y3 I stmt g.1 R.1 α := fun h' => h (Or.inr h')
  refine le_trans (card_le_card fun s hs => ?_) (card_round2_le5 Y3 I stmt g R α hc)
  rw [mem_filter] at hs ⊢
  exact ⟨hs.1, hs.2.resolve_left h⟩

open Classical in
/-- **The third challenge, as states.** -/
theorem card_state₆_le (I : Index P) (stmt : Params.Stmt K) (g : Msg₁ P) (α : E) (R : Msg₂ P E) (s : E)
    (h : ¬ State₄ Y3 I stmt g α R s) (v : (Fin 4 → E) × E × E) :
    (univ.filter fun c : E × E × E => State₆ Y3 I stmt g α R s v c).card ≤ 3 * Fintype.card E ^ 2 := by
  have hc : ¬ ConsistentAt5 Y3 I stmt g.1 R.1 α s := fun h' => h (Or.inr h')
  refine le_trans (card_le_card fun c hc' => ?_) (card_round3_le5 Y3 I stmt g.1 R.1 α s hc v.1 v.2.1 v.2.2)
  rw [mem_filter] at hc' ⊢
  exact ⟨hc'.1, hc'.2.resolve_left h⟩

variable (P)

theorem D2_le_E1 : D2 P ≤ E1 P := by
  unfold D2 E1
  rw [card_T', card_cells]
  omega

theorem E1_le : E1 P ≤ 3 * Fintype.card (Cell P.R') + 4 := by
  have := dCount_le P.wiring.σ (own P.wiring)
  unfold E1
  omega

variable (E)

/-- The first challenge's fraction is the round error. -/
theorem round₁_le : (E1 P : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) ≤ roundError P E := le_rfl

/-- The second challenge's fraction is at most the round error. -/
theorem round₂_le : (D2 P : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) ≤ roundError P E := by
  rw [roundError]
  gcongr
  exact_mod_cast D2_le_E1 P

/-- The third challenge's fraction is at most the round error. -/
theorem round₃_le : ((3 * Fintype.card E ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card E : ℝ≥0∞) ^ 3 ≤ roundError P E := by
  have hq : (Fintype.card E : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq' : (Fintype.card E : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have e : (3 : ℝ≥0∞) * (Fintype.card E : ℝ≥0∞) ^ 2 / (Fintype.card E : ℝ≥0∞) ^ 3 =
      3 / (Fintype.card E : ℝ≥0∞) := by
    rw [show (Fintype.card E : ℝ≥0∞) ^ 3 = (Fintype.card E : ℝ≥0∞) ^ 2 * Fintype.card E by ring,
      mul_comm (3 : ℝ≥0∞), ENNReal.mul_div_mul_left _ _ (pow_ne_zero _ hq) (ENNReal.pow_ne_top hq')]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, e, roundError]
  gcongr
  have : 4 ≤ E1 P := by unfold E1; omega
  exact_mod_cast (show 3 ≤ E1 P by omega)

/-- **At the deployed size** (`|R'| = 2^22` rows, `n = 2^24` cells, `|E| = 2^192`): `roundError ≤ 2^-166`. -/
theorem roundError_deployed (hR : P.R'.card = 2 ^ 22) (hq : Fintype.card E = 2 ^ 192) :
    roundError P E ≤ (2⁻¹ : ℝ≥0∞) ^ 166 := by
  have hE1 : E1 P ≤ 2 ^ 26 := by
    have := E1_le P
    rw [card_cells, hR] at this
    omega
  rw [roundError, hq]
  calc (E1 P : ℝ≥0∞) / ((2 ^ 192 : ℕ) : ℝ≥0∞) ≤ ((2 ^ 26 : ℕ) : ℝ≥0∞) / ((2 ^ 192 : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = (2⁻¹ : ℝ≥0∞) ^ 166 := by
        rw [← ENNReal.inv_pow, ENNReal.div_eq_inv_mul]
        have h1 : ((2 ^ 26 : ℕ) : ℝ≥0∞) = 2 ^ 26 := by norm_num
        have h2 : ((2 ^ 192 : ℕ) : ℝ≥0∞) = 2 ^ 192 := by norm_num
        rw [h1, h2]
        have h3 : (2 : ℝ≥0∞) ^ 192 = 2 ^ 166 * 2 ^ 26 := by rw [← pow_add]
        rw [h3, ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp)), mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

end Kc5
