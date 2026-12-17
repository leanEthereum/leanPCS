-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-B). The functions are leanerVM `mumbai`'s (6175f1a0, MIT OR Apache-2.0):
-- `stackTable`, `stackWord`, `encKAt`, `foldAll`, `foldPairs`, `axpy`, `roundC0`, `roundC2`.
import V5zCore.View

/-!
# The level-0 view is `K`-linear in the table (`viewLin`)

`V5zCore.view c P` at fixed coins `c` and claim point `P` is `K`-linear in the table: every part is a
`K`-linear function of the table's words (`ZK_PLAIN_WHIR.md` §1: (V1)–(V3) and `f₁`).

* `stack₀_axpy`: the stack table of `t + k • t'` is mumbai's `axpy (ofK k)` of the two stack tables;
  `foldAll_axpy` carries it through the folds, `roundC0_axpy_right`, `roundC2_axpy_right` into the round
  polynomials (mumbai has the weight side, `roundC0_axpy`; the stack side is by symmetry, `roundC0_comm`).
* `leaf_apply` (**rows as lane evaluations**): word `j` of leaf `π` is lane `63 − j`'s encoding at the leaf's point,
  `Σ_x t[x + 2^(n−6) (63 − j)] · X_x(y_π)` (`encKAt`, the novel basis at `K.ofBits π`).
* `view_axpy`, `viewLin`, `viewLin_apply`.
-/

namespace V5zCore

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Complete

noncomputable section

namespace PlainView

/-! ## Words of a table -/

theorem toColumn_getD {n : ℕ} (t : Table n) (i : ℕ) :
    t.toColumn.values.getD i 0 = if h : i < 2 ^ n then t ⟨i, h⟩ else 0 := by
  unfold Table.toColumn
  split_ifs with h
  · simp [CompPoly.CMlPolynomialEval.mk, Vector.getD, h]
  · simp [CompPoly.CMlPolynomialEval.mk, Vector.getD, h]

theorem toColumn_getD_axpy {n : ℕ} (t t' : Table n) (k : K) (i : ℕ) :
    (t + k • t').toColumn.values.getD i 0 =
      t.toColumn.values.getD i 0 + k * t'.toColumn.values.getD i 0 := by
  simp only [toColumn_getD]
  split_ifs <;> simp

theorem ofK_add_mul (a b k : K) : ofK (a + k * b) = ofK a + ofK k * ofK b := by
  simp only [ofK_eq_algebraMap, map_add, map_mul]

/-! ## Lists: `axpy` -/

theorem getD_axpy (s : E) (a b : List E) (h : a.length = b.length) (j : ℕ) :
    (axpy s a b).getD j 0 = a.getD j 0 + s * b.getD j 0 := by
  by_cases hj : j < a.length
  · simp [axpy, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (h ▸ hj)]
  · have hj' : ¬ j < b.length := h ▸ hj
    simp only [axpy, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
      List.getElem?_eq_none (Nat.le_of_not_lt hj'), Option.getD_none, mul_zero, add_zero]
    rw [List.getElem?_eq_none (by simp [List.length_zipWith]; omega), Option.getD_none]

theorem length_foldAll_eq : ∀ (r a b : List E), a.length = b.length →
    (foldAll a r).length = (foldAll b r).length
  | [], _, _, h => h
  | c :: r, a, b, h => by
    rw [foldAll_cons, foldAll_cons]
    exact length_foldAll_eq r _ _ (by rw [length_foldPairs, length_foldPairs, h])

theorem foldAll_axpy (s : E) : ∀ (r a b : List E), a.length = b.length →
    foldAll (axpy s a b) r = axpy s (foldAll a r) (foldAll b r)
  | [], _, _, _ => rfl
  | c :: r, a, b, h => by
    rw [foldAll_cons, foldAll_cons, foldAll_cons, foldPairs_axpy s c a b h]
    exact foldAll_axpy s r _ _ (by rw [length_foldPairs, length_foldPairs, h])

theorem roundC0_comm : ∀ W g : List E, roundC0 W g = roundC0 g W
  | w0 :: w1 :: ws, g0 :: g1 :: gs => by rw [roundC0, roundC0, roundC0_comm ws gs, mul_comm]
  | [], g => by rcases g with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [roundC0]
  | [_], g => by rcases g with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [roundC0]
  | _ :: _ :: _, [] => by simp [roundC0]
  | _ :: _ :: _, [_] => by simp [roundC0]

theorem roundC2_comm : ∀ W g : List E, roundC2 W g = roundC2 g W
  | w0 :: w1 :: ws, g0 :: g1 :: gs => by rw [roundC2, roundC2, roundC2_comm ws gs, mul_comm]
  | [], g => by rcases g with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [roundC2]
  | [_], g => by rcases g with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [roundC2]
  | _ :: _ :: _, [] => by simp [roundC2]
  | _ :: _ :: _, [_] => by simp [roundC2]

theorem roundC0_axpy_right (s : E) (W g G : List E) (h : g.length = G.length) :
    roundC0 W (axpy s g G) = roundC0 W g + s * roundC0 W G := by
  rw [roundC0_comm, roundC0_axpy s g G W h, roundC0_comm g, roundC0_comm G]

theorem roundC2_axpy_right (s : E) (W g G : List E) (h : g.length = G.length) :
    roundC2 W (axpy s g G) = roundC2 W g + s * roundC2 W G := by
  rw [roundC2_comm, roundC2_axpy s g G W h, roundC2_comm g, roundC2_comm G]

/-! ## The stack table and the leaves -/

theorem stack₀_axpy {n : ℕ} (t t' : Table n) (k : K) :
    stack₀ (t + k • t') = axpy (ofK k) (stack₀ t) (stack₀ t') := by
  apply List.ext_getElem
  · simp [stack₀, axpy]
  · intro i h₁ h₂
    simp [stack₀, stackTable, axpy, toColumn_getD_axpy, ofK_add_mul]

theorem length_stack₀ {n : ℕ} (t : Table n) : (stack₀ t).length = 2 ^ n := by
  simp [stack₀]

/-- **Rows as lane evaluations.** Word `j` of leaf `π` is lane `63 − j`'s encoding at the leaf's point. -/
theorem leaf_apply {n : ℕ} (t : Table n) (π : ℕ) (j : Fin 64) :
    leaf t π j = encKAt (n - laneBits) (blockK n t.toColumn (63 - j.val)) π := by
  have hj := j.isLt
  simp only [leaf, stackWord, List.getD_eq_getElem?_getD]
  rw [List.getElem?_reverse (by simp; omega)]
  simp only [List.length_map, List.length_range, List.getElem?_map]
  rw [List.getElem?_range (by simp [laneBits]; omega)]
  simp [laneBits]

theorem encKAt_axpy (κ : ℕ) (g g' : (Fin κ → Bool) → K) (k : K) (p : ℕ) :
    encKAt κ (fun x ↦ g x + k * g' x) p = encKAt κ g p + k * encKAt κ g' p := by
  simp only [encKAt, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem leaf_axpy {n : ℕ} (t t' : Table n) (k : K) (π : ℕ) (j : Fin 64) :
    leaf (t + k • t') π j = leaf t π j + k * leaf t' π j := by
  rw [leaf_apply, leaf_apply, leaf_apply, ← encKAt_axpy]
  congr 1
  funext x
  simp only [blockK, toColumn_getD_axpy]

theorem eval_axpy {n : ℕ} (t t' : Table n) (k : K) (p : Fin n → E) :
    (t + k • t').eval p = t.eval p + ofK k * t'.eval p := by
  unfold Table.eval
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : (t + k • t') x = t x + k * t' x := rfl
  rw [hx, ofK_add_mul]
  ring

/-! ## The view -/

theorem equivProd_add {n m nq : ℕ} (a b : View n m nq) :
    View.equivProd n m nq (a + b) = View.equivProd n m nq a + View.equivProd n m nq b :=
  (View.equivProd n m nq).apply_symm_apply _

theorem equivProd_smul {n m nq : ℕ} (k : K) (a : View n m nq) :
    View.equivProd n m nq (k • a) = k • View.equivProd n m nq a :=
  (View.equivProd n m nq).apply_symm_apply _

theorem smul_E (k : K) (x : E) : k • x = ofK k * x := Algebra.smul_def k x

theorem view_axpy {n m nq : ℕ} (c : OpenCoins n m nq) (P : Fin n → E) (t t' : Table n) (k : K) :
    view c P (t + k • t') = view c P t + k • view c P t' := by
  apply (View.equivProd n m nq).injective
  rw [equivProd_add, equivProd_smul]
  have hl := length_stack₀ t
  have hl' := length_stack₀ t'
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext i
    simp [View.equivProd, view, eval_axpy, smul_E]
  · simp [View.equivProd, view, eval_axpy, smul_E]
  · funext i
    simp only [View.equivProd, view, roundAt, Equiv.coe_fn_mk]
    rw [stack₀_axpy, foldAll_axpy _ _ _ _ (by rw [hl, hl']),
      roundC0_axpy_right _ _ _ _ (length_foldAll_eq _ _ _ (by rw [hl, hl'])),
      roundC2_axpy_right _ _ _ _ (length_foldAll_eq _ _ _ (by rw [hl, hl']))]
    refine Prod.ext ?_ ?_ <;> simp [smul_E, roundAt]
  · funext i j
    simp [View.equivProd, view, leaf_axpy]
  · funext j
    simp only [View.equivProd, view, fold₁, Equiv.coe_fn_mk, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_E]
    rw [stack₀_axpy, foldAll_axpy _ _ _ _ (by rw [hl, hl']),
      getD_axpy _ _ _ (length_foldAll_eq _ _ _ (by rw [hl, hl']))]

theorem view_add {n m nq : ℕ} (c : OpenCoins n m nq) (P : Fin n → E) (t t' : Table n) :
    view c P (t + t') = view c P t + view c P t' := by
  simpa using view_axpy c P t t' 1

theorem view_zero {n m nq : ℕ} (c : OpenCoins n m nq) (P : Fin n → E) : view c P 0 = 0 := by
  have h := view_add c P 0 0
  rw [add_zero] at h
  exact (left_eq_add.mp h).symm ▸ rfl

theorem view_smul {n m nq : ℕ} (c : OpenCoins n m nq) (P : Fin n → E) (k : K) (t : Table n) :
    view c P (k • t) = k • view c P t := by
  simpa [view_zero] using view_axpy c P 0 t k

/-- **The view is `K`-linear in the table** at fixed coins and claim point. -/
def viewLin {n m nq : ℕ} (c : OpenCoins n m nq) (P : Fin n → E) : Table n →ₗ[K] View n m nq where
  toFun := view c P
  map_add' := view_add c P
  map_smul' := view_smul c P

theorem viewLin_apply {n m nq : ℕ} (c : OpenCoins n m nq) (P : Fin n → E) (t : Table n) :
    viewLin c P t = view c P t := rfl

end PlainView

end

end V5zCore
