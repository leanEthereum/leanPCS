-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-D). Built on leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0) encoding
-- (`bitsToNat`, `encKAt`, `blockK`, `novelAt_bitsToNat`, `boolPoint`); `bitsToNat_append'` restates mumbai's
-- `Whir.Sound.bitsToNat_append` (`LeanVM/Protocol/Whir/Sound/Start.lean`), not imported here.
import MaskKer.Basic

/-!
# The level-0 view of `T` read on its grid

`V5zCore.view` of a table of `2^28` words, at any coins, is read by `MaskKer.Basic`'s functionals of its grid
(`toGrid`):

* `eval_eq` (E): the table at a point is `lineV` of its grid at the point's position, slot and lane coordinates;
* `leaf_eq` (R): word `w` of a leaf is lane `63 − w`'s `rowv` at the leaf's domain point;
* `f₁_eq_zero` (F): `f₁ = 0` when `f1` vanishes at every position and slot;
* `view_eq_zero`: the view is zero when `f1`, every opened row and every claim point's lane line points vanish
  (with `PlainView.vanish_of_lines'`);
* `exists_maskOf`: a grid in `M` (`InM`) is `kerLayout.maskOf r` for some mask coordinates `r`.

`toGrid` and `ofGrid` are inverse (`toGrid_ofGrid`, `ofGrid_toGrid`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace V5zCore.MaskKer

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir ZkAlg
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Complete
open LeanVM.Protocol.EndToEnd.Complete

noncomputable section

/-! ## Indices -/

theorem bitsToNat_append' {m n : ℕ} (x : Fin m → Bool) (u : Fin n → Bool) :
    bitsToNat (Fin.append x u) = bitsToNat x + 2 ^ m * bitsToNat u := by
  simp only [bitsToNat, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.val_castAdd,
    Fin.val_natAdd, pow_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem bitsOf_bitsToNat {m : ℕ} (z : Fin m → Bool) : ZkAlg.bitsOf m (bitsToNat z) = z :=
  funext fun b ↦ testBit_bitsToNat z b

theorem bitsToNat_bitsOf {m j : ℕ} (h : j < 2 ^ m) : bitsToNat (ZkAlg.bitsOf m j) = j :=
  bitsToNat_testBit h

theorem idx_val (x : Pos) (f : Slot) (u : Lane) :
    (idx x f u).val = bitsToNat (Fin.append (Fin.append x f) u) := by
  rw [bitsToNat_append', bitsToNat_append']
  simp only [idx]

theorem idx_ofGrid (G : Grid) (x : Pos) (f : Slot) (u : Lane) : ofGrid G (idx x f u) = G x f u := by
  have hx := bitsToNat_lt x
  have hf := bitsToNat_lt f
  have hu := bitsToNat_lt u
  have e1 : (bitsToNat x + 2 ^ 20 * bitsToNat f + 2 ^ 22 * bitsToNat u) % 2 ^ 20 = bitsToNat x := by
    norm_num at hx hf hu ⊢; omega
  have e2 : (bitsToNat x + 2 ^ 20 * bitsToNat f + 2 ^ 22 * bitsToNat u) / 2 ^ 20 % 4 = bitsToNat f := by
    norm_num at hx hf hu ⊢; omega
  have e3 : (bitsToNat x + 2 ^ 20 * bitsToNat f + 2 ^ 22 * bitsToNat u) / 2 ^ 22 = bitsToNat u := by
    norm_num at hx hf hu ⊢; omega
  show G (ZkAlg.bitsOf 20 ((bitsToNat x + 2 ^ 20 * bitsToNat f + 2 ^ 22 * bitsToNat u) % 2 ^ 20))
      (ZkAlg.bitsOf 2 ((bitsToNat x + 2 ^ 20 * bitsToNat f + 2 ^ 22 * bitsToNat u) / 2 ^ 20 % 4))
      (ZkAlg.bitsOf 6 ((bitsToNat x + 2 ^ 20 * bitsToNat f + 2 ^ 22 * bitsToNat u) / 2 ^ 22)) = G x f u
  rw [e1, e2, e3, bitsOf_bitsToNat, bitsOf_bitsToNat, bitsOf_bitsToNat]

theorem toGrid_ofGrid (G : Grid) : toGrid (ofGrid G) = G := by
  funext x f u
  exact idx_ofGrid G x f u

theorem ofGrid_toGrid (t : Table 28) : ofGrid (toGrid t) = t := by
  funext i
  have hi := i.isLt
  show t (idx (ZkAlg.bitsOf 20 (i.val % 2 ^ 20)) (ZkAlg.bitsOf 2 (i.val / 2 ^ 20 % 4))
    (ZkAlg.bitsOf 6 (i.val / 2 ^ 22))) = t i
  congr 1
  apply Fin.ext
  simp only [idx]
  rw [bitsToNat_bitsOf (by norm_num at hi ⊢; omega), bitsToNat_bitsOf (by norm_num at hi ⊢; omega),
    bitsToNat_bitsOf (by norm_num at hi ⊢; omega)]
  norm_num at hi ⊢
  omega

/-- The word `idx x f u` is the cube point `x ++ f ++ u`. -/
theorem ofIdx_append (t : Table 28) (x : Pos) (f : Slot) (u : Lane) :
    ofIdx t (Fin.append (Fin.append x f) u) = t (idx x f u) := by
  unfold ofIdx
  congr 1
  rw [Equiv.symm_apply_eq, ZkAlg.bitsEquiv_apply, idx_val]
  exact (bitsOf_bitsToNat _).symm

/-! ## Points and sums -/

/-- A table point is its position, slot and lane coordinates. -/
theorem append_pX_pF_pL (q : Fin 28 → E) :
    (Fin.append (Fin.append (pX q) (pF q)) (pL q) : Fin 28 → E) = q := by
  have h1 : Fin.append (pX q) (pF q) = fun i : Fin (20 + 2) ↦ q (Fin.castAdd 6 i) := by
    calc Fin.append (pX q) (pF q)
        = Fin.append (fun i ↦ (fun i : Fin (20 + 2) ↦ q (Fin.castAdd 6 i)) (Fin.castAdd 2 i))
            (fun i ↦ (fun i : Fin (20 + 2) ↦ q (Fin.castAdd 6 i)) (Fin.natAdd 20 i)) := by
          congr 1
      _ = _ := Fin.append_castAdd_natAdd (f := fun i : Fin (20 + 2) ↦ q (Fin.castAdd 6 i))
  rw [h1]
  calc Fin.append (fun i : Fin (20 + 2) ↦ q (Fin.castAdd 6 i)) (pL q)
      = Fin.append (fun i ↦ (q : Fin (22 + 6) → E) (Fin.castAdd 6 i))
          (fun i ↦ (q : Fin (22 + 6) → E) (Fin.natAdd 22 i)) := by
        congr 1
    _ = q := Fin.append_castAdd_natAdd

/-- A sum over the cube of `28` bits, by lane, slot and position. -/
theorem sum28 {M : Type*} [AddCommMonoid M] (h : (Fin 28 → Bool) → M) :
    ∑ z, h z = ∑ u : Lane, ∑ f : Slot, ∑ x : Pos, h (Fin.append (Fin.append x f) u) :=
  (sum_cube_append (r := 22) (s := 6) h).trans
    (Finset.sum_congr rfl fun _ _ ↦ sum_cube_append (r := 20) (s := 2) _)

/-! ## (E) -/

/-- **(E) The table at a point** is `lineV` of its grid. -/
theorem eval_eq (t : Table 28) (q : Fin 28 → E) : t.eval q = lineV (toGrid t) (pX q) (pF q) (pL q) := by
  rw [Table.eval_eq_mleK, mleK, mle]
  nth_rewrite 1 [← append_pX_pF_pL q]
  rw [sum28]
  unfold lineV phi
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ofIdx_append, cubeEq_append, cubeEq_append]
  simp only [toGrid, ofK_eq_algebraMap]
  ring

/-! ## (R) -/

/-- The encoder at a domain point, on `20 + 2` bits split by position and slot. -/
theorem encKAt_split (g : (Fin (20 + 2) → Bool) → K) (p : ℕ) :
    encKAt (20 + 2) g p =
      ∑ f : Slot, ∑ x : Pos, g (Fin.append x f) * (prodW (Wx (K.ofBits p)) 1 x * prodW (Wf (K.ofBits p)) 1 f) := by
  unfold encKAt
  rw [sum_cube_append]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  refine congrArg (g (Fin.append x f) * ·) ?_
  rw [novelAt_bitsToNat (by norm_num), Fin.prod_univ_add]
  simp [prodW, Wx, Wf]

/-- **(R) Word `w` of a leaf** is lane `63 − w`'s codeword entry at the leaf's domain point. -/
theorem leaf_eq (t : Table 28) (π : ℕ) (w : Fin 64) :
    leaf t π w = rowv (toGrid t) (K.ofBits π) (ZkAlg.bitsOf 6 (63 - w.val)) := by
  rw [PlainView.leaf_apply]
  refine (encKAt_split _ _).trans ?_
  unfold rowv
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hw : 63 - w.val < 2 ^ 6 := by have := w.isLt; norm_num; omega
  have hlt : bitsToNat (Fin.append x f) + 2 ^ 22 * (63 - w.val) < 2 ^ 28 := by
    have := idx_lt x f (ZkAlg.bitsOf 6 (63 - w.val))
    rw [bitsToNat_bitsOf hw] at this
    rw [bitsToNat_append']
    exact this
  show t.toColumn.values.getD (bitsToNat (Fin.append x f) + 2 ^ 22 * (63 - w.val)) 0 * _ = _
  rw [PlainView.toColumn_getD_lt t _ hlt]
  have hidx : (⟨bitsToNat (Fin.append x f) + 2 ^ 22 * (63 - w.val), hlt⟩ : Fin (2 ^ 28)) =
      idx x f (ZkAlg.bitsOf 6 (63 - w.val)) := by
    apply Fin.ext
    simp only [idx]
    rw [bitsToNat_append', bitsToNat_bitsOf hw]
  rw [hidx]
  simp only [toGrid]
  ring

/-! ## (F) -/

/-- The cube's `eq` at a `0/1` point is an indicator. -/
theorem cubeEq_bool {m : ℕ} (y x : Fin m → Bool) :
    cubeEq (fun b ↦ if y b then (1 : E) else 0) x = if x = y then 1 else 0 := by
  unfold cubeEq
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun b _ ↦ ?_
    cases hb : x b <;> simp [hb]
  · obtain ⟨b, hb⟩ : ∃ b, x b ≠ y b := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    cases hx : x b <;> cases hy : y b <;> simp_all

/-- **(F)** `f₁ = 0` when `f1` vanishes at every position and slot. -/
theorem f₁_eq_zero {m nq : ℕ} (c : OpenCoins 28 m nq) (P : Fin 28 → E) (t : Table 28)
    (h : ∀ x f, f1 c.α (toGrid t) x f = 0) : (view c P t).f₁ = 0 := by
  simp only [view]
  funext j
  simp only [fold₁, Pi.zero_apply]
  have hj : j.val < 2 ^ 22 := j.isLt
  rw [PlainView.getD_foldAll_eq (stack₀ t) (List.ofFn c.α) 22 j
    (by rw [PlainView.length_stack₀]; simp) hj]
  set q : Fin 28 → E := fun k ↦
    if hk : k.val < 22 then (if j.val.testBit k then 1 else 0) else c.α ⟨k.val - 22, by omega⟩ with hq
  have h1 : (List.ofFn q).drop (28 - 6) = List.ofFn c.α := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp [hq]
  have h2 : (List.ofFn q).take (28 - 6) = boolPoint 22 j := by
    apply List.ext_getElem (by simp [boolPoint])
    intro i h₁ h₂
    have hi : i < 22 := by simpa using h₁
    simp only [List.getElem_take, List.getElem_ofFn, boolPoint, List.getElem_map, List.getElem_range, hq,
      Fin.val_mk, hi, ↓reduceDIte]
  have hw : PlainView.whirPt q = List.ofFn c.α ++ boolPoint 22 j := by
    rw [PlainView.whirPt, h1, h2]
  rw [← hw, ← PlainView.eval_eq_multilinearEval_stack (by norm_num) t q, eval_eq]
  have hL : pL q = c.α := by
    funext b
    simp only [pL, hq]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    exact congrArg c.α (Fin.ext (by simp))
  have hX : pX q = fun b ↦ if (fun b : Fin 20 ↦ j.val.testBit b) b then (1 : E) else 0 := by
    funext b
    simp only [pX, hq]
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  have hF : pF q = fun b ↦ if (fun b : Fin 2 ↦ j.val.testBit (20 + b)) b then (1 : E) else 0 := by
    funext b
    simp only [pF, hq]
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  rw [hL, hX, hF]
  unfold lineV phi
  simp only [cubeEq_bool, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact h _ _

/-! ## The view -/

theorem equivProd_zero {n m nq : ℕ} : View.equivProd n m nq 0 = 0 :=
  (View.equivProd n m nq).apply_symm_apply 0

theorem pX_linePoint {m nq : ℕ} (c : OpenCoins 28 m nq) (w : Fin 28 → E) (j : ℕ) :
    pX (PlainView.linePoint c w j) = pX w := by
  funext b
  simp only [pX, PlainView.linePoint]
  rw [dite_eq_right_of_eq_false (eq_false (by simp; omega))]

theorem pF_linePoint {m nq : ℕ} (c : OpenCoins 28 m nq) (w : Fin 28 → E) (j : ℕ) :
    pF (PlainView.linePoint c w j) = pF w := by
  funext b
  simp only [pF, PlainView.linePoint]
  rw [dite_eq_right_of_eq_false (eq_false (by simp; omega))]

theorem pL_linePoint {m nq : ℕ} (c : OpenCoins 28 m nq) (w : Fin 28 → E) (j : ℕ) :
    pL (PlainView.linePoint c w j) = Lpt c.α (pL w) j := by
  funext b
  simp only [pL, PlainView.linePoint, Lpt]
  by_cases hb : b.val < j
  · rw [dite_eq_left_of_eq_true (eq_true (by simp; omega))]
    simp only [hb, ↓reduceIte]
    exact congrArg c.α (Fin.ext (by simp))
  · rw [dite_eq_right_of_eq_false (eq_false (by simp; omega))]
    simp only [hb, ↓reduceIte]

/-- **The view is zero** when `f1`, the opened rows and the claim points' lane line points vanish. -/
theorem view_eq_zero {m nq : ℕ} (c : OpenCoins 28 m nq) (P : Fin 28 → E) (t : Table 28)
    (hf : ∀ x f, f1 c.α (toGrid t) x f = 0)
    (hrow : ∀ j u, rowv (toGrid t) (K.ofBits (c.Q j)) u = 0)
    (hline : ∀ w, PlainView.IsClaimPt c P w → ∀ j < 6, lineV (toGrid t) (pX w) (pF w) (Lpt c.α (pL w) j) = 0)
    (hα : ∀ w, PlainView.IsClaimPt c P w → ∀ b : Fin 6, c.α b ≠ pL w b) : view c P t = 0 := by
  have hR : ∀ w, PlainView.IsClaimPt c P w → ∀ j < 6, t.eval (PlainView.linePoint c w j) = 0 :=
    fun w hw j hj ↦ by
      rw [eval_eq, pX_linePoint, pF_linePoint, pL_linePoint]
      exact hline w hw j hj
  obtain ⟨hr, ha, hv⟩ := PlainView.vanish_of_lines' (by norm_num) c P t hR (f₁_eq_zero c P t hf)
    (fun w hw b ↦ hα w hw b)
  have hrows : (view c P t).rows = 0 := by
    simp only [view]
    funext j w
    rw [Pi.zero_apply, Pi.zero_apply, leaf_eq]
    exact hrow j _
  apply (View.equivProd 28 m nq).injective
  rw [equivProd_zero]
  simp only [View.equivProd, Equiv.coe_fn_mk]
  rw [ha, hv, hr, hrows, f₁_eq_zero c P t hf]
  rfl

/-! ## `M` is `maskOf`'s range -/

/-- A selection reaches every table that vanishes off the selected words and is constant on each coordinate's
words. -/
theorem exists_selectLin {k N : ℕ} (sel : Fin N → Option (Fin k)) (t : Fin N → K)
    (h0 : ∀ i, sel i = none → t i = 0) (h1 : ∀ i i' j, sel i = some j → sel i' = some j → t i = t i') :
    ∃ r, selectLin sel r = t := by
  classical
  refine ⟨fun j ↦ if h : ∃ i, sel i = some j then t (Classical.choose h) else 0, ?_⟩
  funext i
  show (sel i).elim 0 _ = t i
  cases hs : sel i with
  | none => exact (h0 i hs).symm
  | some j =>
    have hex : ∃ i, sel i = some j := ⟨i, hs⟩
    simp only [Option.elim_some]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact h1 _ _ j (Classical.choose_spec hex) hs

theorem kerPlace_lt {g x : ℕ} (hg : g < 32) (hx : x < 2 ^ 20) (hs : g < 4 ∨ x < 2 ^ 11) :
    kerPlace g x < kerSupportCard := by
  unfold kerPlace kerSupportCard
  split_ifs <;> norm_num at * <;> omega

theorem kerPlace_inj {g x g' x' : ℕ} (hx : x < 2 ^ 20) (hx' : x' < 2 ^ 20) (hs : g < 4 ∨ x < 2 ^ 11)
    (hs' : g' < 4 ∨ x' < 2 ^ 11) (h : kerPlace g x = kerPlace g' x') : g = g' ∧ x = x' := by
  unfold kerPlace at h
  split_ifs at h <;> norm_num at * <;> omega

/-- `kerMaskSel`'s selected words. -/
theorem kerSel_some {i : Fin (2 ^ 28)} {k : Fin (5 * kerSupportCard)} (h : kerMaskSel i = some k) :
    (i.val / 2 ^ 23 < 4 ∨ i.val % 2 ^ 20 < 2 ^ 11) ∧
      ((i.val / 2 ^ 22 % 2 = 0 ∧ i.val / 2 ^ 20 % 4 ≠ 1 ∧
          k.val = 5 * kerPlace (i.val / 2 ^ 23) (i.val % 2 ^ 20)) ∨
        (i.val / 2 ^ 22 % 2 ≠ 0 ∧
          k.val = 5 * kerPlace (i.val / 2 ^ 23) (i.val % 2 ^ 20) + 1 + i.val / 2 ^ 20 % 4)) := by
  simp only [kerMaskSel, finOpt] at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals first
    | exact ⟨by assumption, Or.inl ⟨by assumption, by assumption, rfl⟩⟩
    | exact ⟨by assumption, Or.inr ⟨by assumption, rfl⟩⟩

/-- `kerMaskSel`'s unselected words: off the support, or the slot `(1, 0)` of a lane `a = 0`. -/
theorem kerSel_none {i : Fin (2 ^ 28)} (h : kerMaskSel i = none) :
    ¬ (i.val / 2 ^ 23 < 4 ∨ i.val % 2 ^ 20 < 2 ^ 11) ∨ (i.val / 2 ^ 22 % 2 = 0 ∧ i.val / 2 ^ 20 % 4 = 1) := by
  have hi := i.isLt
  have hg : i.val / 2 ^ 23 < 32 := by norm_num at hi ⊢; omega
  have hx : i.val % 2 ^ 20 < 2 ^ 20 := Nat.mod_lt _ (by norm_num)
  have hf4 : i.val / 2 ^ 20 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  simp only [kerMaskSel, finOpt] at h
  split_ifs at h <;> (try simp only at h)
  all_goals first
    | exact Or.inr ⟨by assumption, by assumption⟩
    | exact Or.inl (by assumption)
    | (exfalso; have := kerPlace_lt hg hx (by assumption); omega)

theorem lane0_eq_false {U : ℕ} (h : U % 2 = 0) : ZkAlg.bitsOf 6 U 0 = false := by
  show U.testBit 0 = false
  rw [Nat.testBit_zero]
  simp [h]

theorem groupHigh_of {U : ℕ} (hU : U < 64) (h : 8 ≤ U) : groupHigh (ZkAlg.bitsOf 6 U) := by
  have key : ∀ V : Fin 64, 8 ≤ V.val →
      (V.val.testBit 3 = true ∨ V.val.testBit 4 = true ∨ V.val.testBit 5 = true) := by decide
  exact key ⟨U, hU⟩ h

theorem posHigh_of {x : ℕ} (hx : x < 2 ^ 20) (h : 2 ^ 11 ≤ x) : posHigh (ZkAlg.bitsOf 20 x) := by
  by_contra hc
  have hlt : x < 2 ^ 11 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hi20 : i < 20
    · by_contra hb
      exact hc ⟨⟨i, hi20⟩, hi, by simpa [ZkAlg.bitsOf] using hb⟩
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
  omega

theorem slot_one {f : ℕ} (hf : f < 4) (h : f = 1) : κ (ZkAlg.bitsOf 2 f) = 0 := by
  subst h
  have hc : ZkAlg.bitsOf 2 1 0 = true ∧ ZkAlg.bitsOf 2 1 1 = false := by decide
  simp only [κ, hc, and_self, ↓reduceIte]

theorem slot_ne_one {f : ℕ} (hf : f < 4) (h : f ≠ 1) : κ (ZkAlg.bitsOf 2 f) = 1 := by
  have hc : ¬ (ZkAlg.bitsOf 2 f 0 = true ∧ ZkAlg.bitsOf 2 f 1 = false) := by
    interval_cases f
    · decide
    · exact absurd rfl h
    · decide
    · decide
  simp only [κ, hc, ↓reduceIte]

theorem bitsOf_zero_slot : ZkAlg.bitsOf 2 0 = slot0 := by
  funext b
  simp [ZkAlg.bitsOf, slot0]

/-- **A grid in `M` is a mask** of `kerLayout`. -/
theorem exists_maskOf {G : Grid} (h : InM G) : ∃ r, kerLayout.maskOf r = ofGrid G := by
  obtain ⟨hκ, hsupp⟩ := h
  refine exists_selectLin kerMaskSel (ofGrid G) (fun i hi ↦ ?_) (fun i i' k hk hk' ↦ ?_)
  · have hi' := i.isLt
    have hU : i.val / 2 ^ 22 < 64 := by omega
    have hx : i.val % 2 ^ 20 < 2 ^ 20 := Nat.mod_lt _ (by norm_num)
    have hf4 : i.val / 2 ^ 20 % 4 < 4 := Nat.mod_lt _ (by norm_num)
    simp only [ofGrid]
    rcases kerSel_none hi with hs | ⟨ha, hf⟩
    · push Not at hs
      exact hsupp _ _ _ (groupHigh_of hU (by omega)) (posHigh_of hx hs.2)
    · rw [hκ _ _ _ (lane0_eq_false ha), slot_one hf4 hf, zero_mul]
  · have hi := i.isLt
    have hi' := i'.isLt
    have hx : i.val % 2 ^ 20 < 2 ^ 20 := Nat.mod_lt _ (by norm_num)
    have hx' : i'.val % 2 ^ 20 < 2 ^ 20 := Nat.mod_lt _ (by norm_num)
    have hf4 : i.val / 2 ^ 20 % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hf4' : i'.val / 2 ^ 20 % 4 < 4 := Nat.mod_lt _ (by norm_num)
    obtain ⟨hs, hc⟩ := kerSel_some hk
    obtain ⟨hs', hc'⟩ := kerSel_some hk'
    rcases hc with ⟨ha, hf, hkv⟩ | ⟨ha, hkv⟩ <;> rcases hc' with ⟨ha', hf', hkv'⟩ | ⟨ha', hkv'⟩
    · obtain ⟨hgg, hxx⟩ := kerPlace_inj hx hx' hs hs' (by omega)
      have hUU : i.val / 2 ^ 22 = i'.val / 2 ^ 22 := by omega
      simp only [ofGrid]
      rw [hκ _ _ _ (lane0_eq_false ha), hκ _ _ _ (lane0_eq_false ha'), slot_ne_one hf4 hf,
        slot_ne_one hf4' hf', hxx, hUU]
    · exfalso; omega
    · exfalso; omega
    · have hpf : kerPlace (i.val / 2 ^ 23) (i.val % 2 ^ 20) = kerPlace (i'.val / 2 ^ 23) (i'.val % 2 ^ 20) ∧
          i.val / 2 ^ 20 % 4 = i'.val / 2 ^ 20 % 4 := by omega
      obtain ⟨hgg, hxx⟩ := kerPlace_inj hx hx' hs hs' hpf.1
      have : i = i' := Fin.ext (by omega)
      rw [this]

end

/-! ## Axioms -/

/-- info: 'V5zCore.MaskKer.toGrid_ofGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toGrid_ofGrid

/-- info: 'V5zCore.MaskKer.ofGrid_toGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ofGrid_toGrid

/-- info: 'V5zCore.MaskKer.idx_ofGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms idx_ofGrid

/-- info: 'V5zCore.MaskKer.eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_eq

/-- info: 'V5zCore.MaskKer.leaf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leaf_eq

/-- info: 'V5zCore.MaskKer.f₁_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms f₁_eq_zero

/-- info: 'V5zCore.MaskKer.view_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms view_eq_zero

/-- info: 'V5zCore.MaskKer.exists_maskOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_maskOf

end V5zCore.MaskKer
