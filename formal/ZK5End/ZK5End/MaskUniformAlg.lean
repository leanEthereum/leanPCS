-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` §2(e), WP-P, `StepReveal`): the masks' answer maps at the out-of-domain point
-- are onto `E` at the points of `GW`, `GT` (Theorems 1 and 5's (V1)).
import ZK5End.Solve
import ZkAlg.Bridge
import LeanVM.Protocol.Whir.Complete.Tables

/-!
# The masks' answer maps are onto `E` at good points

A layout's mask answer map at a point list `z` is `r ↦ tableEval (maskOf r) z`, `K`-linear (`ansLin`). It is onto `E`
as soon as its image (a `K`-subspace) holds `c`, `c x`, `c y` with `c ≠ 0`, `x ∉ K` and `y ∉ K + K x`
(`surjective_of_three`: `1, x, y` are a basis of `E` over `K`, `[E : K] = 3`).

* **Product tables** (`cubeTable S T`, `1` on the words whose bits in `S` are set and in `T` clear, `0` elsewhere):
  their value at `z` is `Π_{b ∈ S} z_b · Π_{b ∈ T} (1 − z_b)` (`tableEval_cubeTable`, by `ZkAlg.mle_affine`).
* **Selections reach them** (`mem_range_selectLin`): a table supported on words where the selection is defined and
  injective is a mask table.
* **`W`** (`haLayout 26`): every word with `a = 1` (bit `20`) is its own mask coordinate. The tables `[a = 1]`,
  `[a = 1, bit j]` give `z₂₀`, `z₂₀ z_j`. **`GW z`**: `|z| = 26`, `z₂₀ ≠ 0`, `z₀ ∉ K`, and `z₁` or `z₂ ∉ K + K z₀`
  (`ansW_surjective`).
* **`T`** (`kerLayout`, the deployed sparse support): every word with `a = 1` (bit `22`) in the groups `g < 4` (bits
  `25–27` clear) is its own mask coordinate. They give `c = z₂₂ (1 − z₂₅)(1 − z₂₆)(1 − z₂₇)`, `c z_j`. **`GT z`**:
  `|z| = 28`, `z₂₂ ≠ 0`, `z₂₅, z₂₆, z₂₇ ≠ 1`, `z₀ ∉ K`, and `z₁` or `z₂ ∉ K + K z₀` (`ansT_surjective`).
-/

namespace V5z.MaskUniform

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd PcsQuotient V5zCore
open ZkAlg Finset

set_option linter.unusedSimpArgs false

noncomputable section

/-! ## A table's value at `List.ofFn p` -/

theorem tableEval_ofFn {n : ℕ} (t : Table n) (p : Fin n → E) :
    tableEval t.toArray (List.ofFn p) = t.eval p := by
  rw [tableEval, LeanVM.Prover.mleK_eq,
    LeanVM.Protocol.Whir.Complete.multilinearEval_eq_sum n _ _ (by simp [Table.toArray]) (by simp), Table.eval,
    Finset.sum_range (fun i ↦ (t.toArray.toList.map ofK).getD i 0 * eqEval (boolPoint n i) (List.ofFn p))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [LeanVM.Protocol.Whir.Complete.eqEval_comm, mul_comm]
  congr 2
  simp [Table.toArray, List.getD_eq_getElem?_getD, x.isLt]

/-- A list of length `n` is `List.ofFn` of its entries. -/
theorem ofFn_getD (z : List E) {n : ℕ} (hz : z.length = n) : List.ofFn (fun b : Fin n ↦ z.getD b 0) = z := by
  subst hz
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD]

/-! ## Product tables -/

/-- `Π_b (u_b + v_b · bit_b(i))`. -/
def prodTable {n : ℕ} (u v : Fin n → K) : Table n :=
  fun i ↦ ∏ b, (u b + v b * if (i : ℕ).testBit b then 1 else 0)

theorem testBit_symm {n : ℕ} (x : Fin n → Bool) (b : Fin n) : ((bitsEquiv n).symm x : ℕ).testBit b = x b := by
  have := congrFun (show bitsOf n ((bitsEquiv n).symm x) = x by rw [← bitsEquiv_apply, Equiv.apply_symm_apply]) b
  exact this

theorem tableEval_prodTable {n : ℕ} (u v : Fin n → K) (p : Fin n → E) :
    tableEval (prodTable u v).toArray (List.ofFn p) = ∏ b, (ofK (u b) + ofK (v b) * p b) := by
  rw [tableEval_ofFn, Table.eval_eq_mleK, ZkAlg.mleK]
  have h : (fun x ↦ algebraMap K E (ofIdx (prodTable u v) x)) =
      fun x ↦ ∏ b, (ofK (u b) + ofK (v b) * if x b then 1 else 0) := by
    funext x
    simp only [ofIdx, prodTable, testBit_symm, map_prod]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp only [ofK_eq_algebraMap, map_add, map_zero, mul_one, mul_zero]
  rw [h]
  exact mle_affine _ _ p

/-- **The sub-cube table**: `1` on the words whose bits in `S` are set and in `T` clear. -/
def cubeTable {n : ℕ} (S T : Finset (Fin n)) : Table n :=
  prodTable (fun b ↦ if b ∈ S then 0 else 1) (fun b ↦ if b ∈ S then 1 else if b ∈ T then -1 else 0)

theorem tableEval_cubeTable {n : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T) (p : Fin n → E) :
    tableEval (cubeTable S T).toArray (List.ofFn p) = (∏ b ∈ S, p b) * ∏ b ∈ T, (1 - p b) := by
  rw [cubeTable, tableEval_prodTable]
  have e : ∀ b, ofK (if b ∈ S then (0 : K) else 1) + ofK (if b ∈ S then (1 : K) else if b ∈ T then -1 else 0) * p b =
      (if b ∈ S then p b else 1) * (if b ∈ T then 1 - p b else 1) := by
    intro b
    by_cases hS : b ∈ S
    · have hT : b ∉ T := Finset.disjoint_left.1 hST hS
      simp only [hS, hT, ite_true, ite_false, ofK_eq_algebraMap, map_zero, map_one]; ring
    · by_cases hT : b ∈ T
      · simp only [hS, hT, ite_true, ite_false, ofK_eq_algebraMap, map_one, map_neg]; ring
      · simp only [hS, hT, ite_false, ofK_eq_algebraMap, map_zero, map_one]; ring
  simp only [e, Finset.prod_mul_distrib]
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  simp

/-- The sub-cube table vanishes off its sub-cube. -/
theorem cubeTable_ne_zero {n : ℕ} {S T : Finset (Fin n)} {i : Fin (2 ^ n)} (h : cubeTable S T i ≠ 0) :
    (∀ b ∈ S, (i : ℕ).testBit b = true) ∧ ∀ b ∈ T, b ∉ S → (i : ℕ).testBit b = false := by
  refine ⟨fun b hb ↦ ?_, fun b hb hbS ↦ ?_⟩
  · by_contra hc
    refine h (Finset.prod_eq_zero (Finset.mem_univ b) ?_)
    simp [hb, hc]
  · by_contra hc
    refine h (Finset.prod_eq_zero (Finset.mem_univ b) ?_)
    simp only [Bool.not_eq_false] at hc
    simp [hb, hbS, hc]

/-! ## Selections reach the tables supported where they are injective -/

theorem mem_range_selectLin {k N : ℕ} (sel : Fin N → Option (Fin k)) (τ : Fin N → K)
    (hsome : ∀ i, τ i ≠ 0 → (sel i).isSome)
    (hinj : ∀ i i', τ i ≠ 0 → sel i' = sel i → i' = i) :
    ∃ r, selectLin sel r = τ := by
  classical
  refine ⟨fun j ↦ ∑ i, if sel i = some j then τ i else 0, funext fun i ↦ ?_⟩
  show (sel i).elim 0 _ = τ i
  rcases h : sel i with _ | j
  · simp only [Option.elim]
    by_contra hne
    have := hsome i (Ne.symm hne)
    rw [h] at this
    simp at this
  · simp only [Option.elim]
    rw [Finset.sum_eq_single i]
    · simp [h]
    · intro i' _ hi'
      split_ifs with hs
      · by_contra hne
        exact hi' (hinj i' i hne (h.trans hs.symm)).symm
      · rfl
    · simp

/-! ## Three values `c, c x, c y` span `E` -/

theorem linearIndependent_three {x y : E} (hx : x ∉ Set.range (algebraMap K E))
    (hy : ∀ a b : K, y ≠ algebraMap K E a + algebraMap K E b * x) :
    LinearIndependent K ![1, x, y] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Algebra.smul_def, mul_one] at hg
  have inj := (algebraMap K E).injective
  have h2 : g 2 = 0 := by
    by_contra h2
    have h2' : algebraMap K E (g 2) ≠ 0 := by rwa [map_ne_zero]
    refine hy (-(g 0 / g 2)) (-(g 1 / g 2)) ?_
    simp only [map_neg, map_div₀]
    field_simp
    linear_combination hg
  have h1 : g 1 = 0 := by
    by_contra h1
    have h1' : algebraMap K E (g 1) ≠ 0 := by rwa [map_ne_zero]
    refine hx ⟨-(g 0 / g 1), ?_⟩
    simp only [h2, map_zero, zero_mul, add_zero] at hg
    simp only [map_neg, map_div₀]
    field_simp
    linear_combination -hg
  have h0 : g 0 = 0 := by
    simp only [h2, h1, map_zero, zero_mul, add_zero] at hg
    exact (map_eq_zero_iff _ inj).1 hg
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem span_three {x y : E} (hx : x ∉ Set.range (algebraMap K E))
    (hy : ∀ a b : K, y ≠ algebraMap K E a + algebraMap K E b * x) :
    Submodule.span K (Set.range ![1, x, y]) = ⊤ :=
  (linearIndependent_three hx hy).span_eq_top_of_card_eq_finrank (by simp [finrank_KE])

/-- **Onto `E`**: a `K`-linear map into `E` whose image holds `c`, `c x`, `c y` (`c ≠ 0`, `x ∉ K`,
`y ∉ K + K x`). -/
theorem surjective_of_three {M : Type*} [AddCommGroup M] [Module K M] (L : M →ₗ[K] E) {c x y : E} (hc : c ≠ 0)
    (hx : x ∉ Set.range (algebraMap K E)) (hy : ∀ a b : K, y ≠ algebraMap K E a + algebraMap K E b * x)
    (h1 : c ∈ Set.range L) (h2 : c * x ∈ Set.range L) (h3 : c * y ∈ Set.range L) : Function.Surjective L := by
  have hle : Submodule.span K (Set.range ![1, x, y]) ≤ (LinearMap.range L).comap (LinearMap.mulLeft K c) := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · simpa using h1
    · simpa using h2
    · simpa using h3
  intro e
  have he : c⁻¹ * e ∈ Submodule.span K (Set.range ![1, x, y]) := by rw [span_three hx hy]; trivial
  obtain ⟨m, hm⟩ := hle he
  refine ⟨m, ?_⟩
  rw [hm, LinearMap.mulLeft_apply, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- `y ∉ K + K x`. -/
def NotAff (x y : E) : Prop := ∀ a b : K, y ≠ algebraMap K E a + algebraMap K E b * x

/-! ## The answer map -/

/-- **A layout's mask answer map** at the point list `z`: `r ↦ tableEval (maskOf r) z`. -/
def ansLin (L : V5zCore.Layout) (z : List E) : (Fin L.maskDim → K) →ₗ[K] E := (V5z.Solve.tabEvalLin L.n z).comp L.maskOf

theorem ansLin_apply (L : V5zCore.Layout) (z : List E) (r : Fin L.maskDim → K) :
    ansLin L z r = tableEval (L.maskOf r).toArray z := rfl

/-- A sub-cube table the selection reaches gives its value. -/
theorem mem_range_ans {L : V5zCore.Layout} (sel : Fin (2 ^ L.n) → Option (Fin L.maskDim))
    (hsel : L.maskOf = selectLin sel) (S T : Finset (Fin L.n)) (hST : Disjoint S T) (p : Fin L.n → E)
    (hsome : ∀ i, cubeTable S T i ≠ 0 → (sel i).isSome)
    (hinj : ∀ i i', cubeTable S T i ≠ 0 → sel i' = sel i → i' = i) :
    (∏ b ∈ S, p b) * ∏ b ∈ T, (1 - p b) ∈ Set.range (ansLin L (List.ofFn p)) := by
  obtain ⟨r, hr⟩ := mem_range_selectLin sel _ hsome hinj
  refine ⟨r, ?_⟩
  rw [ansLin_apply, hsel, hr, tableEval_cubeTable S T hST]

/-! ## `W`: the `h, a` layout's words with `a = 1` -/

theorem finOpt_isSome {k j : ℕ} (h : j < k) : (finOpt k j).isSome := by simp [finOpt, h]

theorem finOpt_inj {k j j' : ℕ} (h : j < k) (e : finOpt k j' = finOpt k j) : j' = j := by
  unfold finOpt at e
  rw [dif_pos h] at e
  split_ifs at e
  · simpa using e

theorem finOpt_ne_none {k j : ℕ} (h : j < k) : finOpt k j ≠ none := by simp [finOpt, h]

theorem testBit_iff (v b : ℕ) : v.testBit b = true ↔ v / 2 ^ b % 2 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp

theorem testBit_false_iff (v b : ℕ) : v.testBit b = false ↔ v / 2 ^ b % 2 = 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp

/-- The mask coordinate of word `v` in `haLayout 26` (where it has one). -/
def haCode (v : ℕ) : ℕ :=
  v % 2 ^ 19 + 2 ^ 19 * (v / 2 ^ 21) + 2 ^ 24 * (if v / 2 ^ 20 % 2 = 0 then 0 else if v / 2 ^ 19 % 2 = 0 then 1 else 2)

theorem haCode_lt (v : ℕ) (hv : v < 2 ^ 26) : haCode v < 3 * 2 ^ (26 - 2) := by
  unfold haCode; split_ifs <;> omega

/-- `haMaskSel 26` in closed form. -/
theorem haMaskSel_eq (i : Fin (2 ^ 26)) : haMaskSel 26 i =
    if i.val / 2 ^ 19 % 2 = 1 ∧ i.val / 2 ^ 20 % 2 = 0 then none else finOpt (3 * 2 ^ (26 - 2)) (haCode i.val) := by
  unfold haMaskSel haCode
  have e1 : (26 : ℕ) - 6 = 20 := rfl
  have e2 : (20 : ℕ) - 1 = 19 := rfl
  have e3 : (26 : ℕ) - 2 = 24 := rfl
  simp only [e1, e2, e3]
  have k1 : i.val % 2 ^ 20 / 2 ^ 19 % 2 = i.val / 2 ^ 19 % 2 := by omega
  have k2 : i.val % 2 ^ 20 % 2 ^ 19 = i.val % 2 ^ 19 := by omega
  have k3 : i.val / 2 ^ 20 / 2 = i.val / 2 ^ 21 := by omega
  simp only [k1, k2, k3]

theorem haMaskSel_some (i : Fin (2 ^ 26)) (ha : (i : ℕ).testBit 20 = true) : (haMaskSel 26 i).isSome := by
  rw [testBit_iff] at ha
  rw [haMaskSel_eq, if_neg (by omega)]
  exact finOpt_isSome (haCode_lt _ i.isLt)

theorem haMaskSel_inj (i i' : Fin (2 ^ 26)) (ha : (i : ℕ).testBit 20 = true)
    (e : haMaskSel 26 i' = haMaskSel 26 i) : i' = i := by
  rw [testBit_iff] at ha
  have hi := i.isLt
  have hi' := i'.isLt
  have hlt := haCode_lt _ hi
  rw [haMaskSel_eq, haMaskSel_eq, if_neg (show ¬ (i.val / 2 ^ 19 % 2 = 1 ∧ i.val / 2 ^ 20 % 2 = 0) by omega)] at e
  by_cases h1 : i'.val / 2 ^ 19 % 2 = 1 ∧ i'.val / 2 ^ 20 % 2 = 0
  · rw [if_pos h1] at e
    exact absurd e.symm (finOpt_ne_none hlt)
  · rw [if_neg h1] at e
    have := finOpt_inj hlt e
    unfold haCode at this
    apply Fin.ext
    split_ifs at this <;> omega

/-- `S = {20} ∪ J` (bit `20` is `a`), `T = ∅`: `W`'s mask reaches the sub-cube table. -/
theorem memW (J : Finset (Fin 26)) (p : Fin 26 → E) :
    (∏ b ∈ insert ⟨20, by norm_num⟩ J, p b) * ∏ b ∈ (∅ : Finset (Fin 26)), (1 - p b) ∈
      Set.range (ansLin wLayout (List.ofFn p)) := by
  refine mem_range_ans (L := wLayout) (haMaskSel 26) rfl _ _ (Finset.disjoint_empty_right _) p
    (fun i hi ↦ haMaskSel_some i ((cubeTable_ne_zero hi).1 _ (Finset.mem_insert_self _ _)))
    (fun i i' hi e ↦ haMaskSel_inj i i' ((cubeTable_ne_zero hi).1 _ (Finset.mem_insert_self _ _)) e)

/-- **`W`'s good out-of-domain points**: `|z| = 26`, `z₂₀ ≠ 0`, `z₀ ∉ K`, and `z₁` or `z₂ ∉ K + K z₀`. -/
def GW (z : List E) : Prop :=
  z.length = 26 ∧ z.getD 20 0 ≠ 0 ∧ z.getD 0 0 ∉ Set.range (algebraMap K E) ∧
    (NotAff (z.getD 0 0) (z.getD 1 0) ∨ NotAff (z.getD 0 0) (z.getD 2 0))

/-- **`W`'s mask answer map is onto `E` at the points of `GW`.** -/
theorem ansW_surjective {z : List E} (hz : GW z) : Function.Surjective (ansLin wLayout z) := by
  obtain ⟨hl, h20, h0, h12⟩ := hz
  set p : Fin 26 → E := fun b ↦ z.getD b 0 with hp
  have hz : List.ofFn p = z := ofFn_getD z hl
  rw [← hz]
  have m0 := memW ∅ p
  have mj : ∀ j : Fin 26, j.val < 3 → p ⟨20, by norm_num⟩ * p j ∈ Set.range (ansLin wLayout (List.ofFn p)) := by
    intro j hj
    have := memW {j} p
    rwa [Finset.prod_insert (by simp; omega), Finset.prod_singleton, Finset.prod_empty, mul_one] at this
  rw [Finset.prod_insert (Finset.notMem_empty _), Finset.prod_empty, Finset.prod_empty, mul_one, mul_one] at m0
  have m1 := mj ⟨0, by norm_num⟩ (by norm_num)
  rcases h12 with h | h
  · exact surjective_of_three _ h20 h0 h m0 m1 (mj ⟨1, by norm_num⟩ (by norm_num))
  · exact surjective_of_three _ h20 h0 h m0 m1 (mj ⟨2, by norm_num⟩ (by norm_num))

/-! ## `T`: the kernel layout's words with `a = 1` in the groups `g < 4` -/

/-- The mask coordinate of a word with `a = 1` in the groups `g < 4`. -/
def kerCode (v : ℕ) : ℕ := 5 * (v % 2 ^ 20 + 2 ^ 20 * (v / 2 ^ 23)) + 1 + v / 2 ^ 20 % 4

theorem kerMaskSel_eq (i : Fin (2 ^ 28)) (ha : i.val / 2 ^ 22 % 2 = 1) (hg : i.val / 2 ^ 23 < 4) :
    kerMaskSel i = finOpt (5 * kerSupportCard) (kerCode i.val) := by
  have ha0 : ¬ (i.val / 2 ^ 22 % 2 = 0) := by omega
  have hor : i.val / 2 ^ 23 < 4 ∨ i.val % 2 ^ 20 < 2 ^ 11 := Or.inl hg
  unfold kerMaskSel kerPlace kerCode
  simp only [hor, ha0, hg, if_true, if_false, true_or]

theorem kerCode_lt (v : ℕ) (hg : v / 2 ^ 23 < 4) : kerCode v < 5 * kerSupportCard := by
  unfold kerCode kerSupportCard; omega

theorem kerMaskSel_some (i : Fin (2 ^ 28)) (ha : i.val / 2 ^ 22 % 2 = 1) (hg : i.val / 2 ^ 23 < 4) :
    (kerMaskSel i).isSome := by
  rw [kerMaskSel_eq i ha hg]
  exact finOpt_isSome (kerCode_lt _ hg)

theorem decomp28 (v : ℕ) (hv : v < 268435456) :
    v = v % 1048576 + 1048576 * (v / 1048576 % 4) + 4194304 * (v / 4194304 % 2) + 8388608 * (v / 8388608) ∧
      v % 1048576 < 1048576 ∧ v / 1048576 % 4 < 4 ∧ v / 4194304 % 2 < 2 ∧ v / 8388608 < 32 := by
  omega

theorem kerMaskSel_inj_nat (v v' : ℕ) (hi : v < 268435456) (hi' : v' < 268435456) (ha : v / 4194304 % 2 = 1)
    (hg : v / 8388608 < 4) (hlt : kerCode v < 5 * kerSupportCard)
    (e : kerMaskSel ⟨v', hi'⟩ = finOpt (5 * kerSupportCard) (kerCode v)) : v' = v := by
  unfold kerMaskSel kerPlace at e
  simp only at e
  unfold kerCode at hlt e
  unfold kerSupportCard at hlt e
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hlt e
  obtain ⟨d, b1, b2, b3, b4⟩ := decomp28 v hi
  obtain ⟨d', b1', b2', b3', b4'⟩ := decomp28 v' hi'
  generalize v % 1048576 = X at *
  generalize v / 1048576 % 4 = F at *
  generalize v / 4194304 % 2 = A at *
  generalize v / 8388608 = G at *
  generalize v' % 1048576 = X' at *
  generalize v' / 1048576 % 4 = F' at *
  generalize v' / 4194304 % 2 = A' at *
  generalize v' / 8388608 = G' at *
  subst d d'
  split_ifs at e <;>
    first
    | exact absurd e (finOpt_ne_none hlt).symm
    | (have := finOpt_inj hlt e
       omega)

theorem kerMaskSel_inj (i i' : Fin (2 ^ 28)) (ha : i.val / 2 ^ 22 % 2 = 1) (hg : i.val / 2 ^ 23 < 4)
    (e : kerMaskSel i' = kerMaskSel i) : i' = i := by
  rw [kerMaskSel_eq i ha hg] at e
  exact Fin.ext (kerMaskSel_inj_nat i.val i'.val i.isLt i'.isLt ha hg (kerCode_lt _ hg) e)

/-- `S = {22} ∪ J` (bit `22` is `a`), `T = {25, 26, 27}` (the groups `g < 4`): `T`'s mask reaches the sub-cube
table. -/
theorem memT (J : Finset (Fin 28)) (hJ : ∀ j ∈ J, j.val < 22) (p : Fin 28 → E) :
    (∏ b ∈ insert ⟨22, by norm_num⟩ J, p b) *
        ∏ b ∈ ({⟨25, by norm_num⟩, ⟨26, by norm_num⟩, ⟨27, by norm_num⟩} : Finset (Fin 28)), (1 - p b) ∈
      Set.range (ansLin tLayout (List.ofFn p)) := by
  have hST : Disjoint (insert (⟨22, by norm_num⟩ : Fin 28) J)
      ({⟨25, by norm_num⟩, ⟨26, by norm_num⟩, ⟨27, by norm_num⟩} : Finset (Fin 28)) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb hb'
    rcases hb with rfl | hb
    · rcases hb' with h | h | h <;> simp [Fin.ext_iff] at h
    · have := hJ b hb
      rcases hb' with rfl | rfl | rfl <;> simp at this
  have key : ∀ i : Fin (2 ^ 28), cubeTable (insert (⟨22, by norm_num⟩ : Fin 28) J)
      ({⟨25, by norm_num⟩, ⟨26, by norm_num⟩, ⟨27, by norm_num⟩} : Finset (Fin 28)) i ≠ 0 →
      i.val / 2 ^ 22 % 2 = 1 ∧ i.val / 2 ^ 23 < 4 := by
    intro i hi
    obtain ⟨h1, h2⟩ := cubeTable_ne_zero hi
    have a := (testBit_iff _ _).1 (h1 ⟨22, by norm_num⟩ (Finset.mem_insert_self _ _))
    have nS : ∀ k : Fin 28, 25 ≤ k.val → k ∉ insert (⟨22, by norm_num⟩ : Fin 28) J := by
      intro k hk hm
      rcases Finset.mem_insert.1 hm with h | h
      · rw [Fin.ext_iff] at h; simp at h; omega
      · have := hJ k h; omega
    have b25 := (testBit_false_iff _ _).1 (h2 ⟨25, by norm_num⟩ (by simp) (nS _ (by norm_num)))
    have b26 := (testBit_false_iff _ _).1 (h2 ⟨26, by norm_num⟩ (by simp) (nS _ (by norm_num)))
    have b27 := (testBit_false_iff _ _).1 (h2 ⟨27, by norm_num⟩ (by simp) (nS _ (by norm_num)))
    have hi' := i.isLt
    simp only at a b25 b26 b27
    exact ⟨a, by omega⟩
  refine mem_range_ans (L := tLayout) kerMaskSel rfl _ _ hST p
    (fun i hi ↦ kerMaskSel_some i (key i hi).1 (key i hi).2)
    (fun i i' hi e ↦ kerMaskSel_inj i i' (key i hi).1 (key i hi).2 e)

/-- **`T`'s good out-of-domain points**: `|z| = 28`, `z₂₂ ≠ 0`, `z₂₅, z₂₆, z₂₇ ≠ 1`, `z₀ ∉ K`, and `z₁` or
`z₂ ∉ K + K z₀`. -/
def GT (z : List E) : Prop :=
  z.length = 28 ∧ z.getD 22 0 ≠ 0 ∧ z.getD 25 0 ≠ 1 ∧ z.getD 26 0 ≠ 1 ∧ z.getD 27 0 ≠ 1 ∧
    z.getD 0 0 ∉ Set.range (algebraMap K E) ∧
    (NotAff (z.getD 0 0) (z.getD 1 0) ∨ NotAff (z.getD 0 0) (z.getD 2 0))

/-- **`T`'s mask answer map is onto `E` at the points of `GT`.** -/
theorem ansT_surjective {z : List E} (hz : GT z) : Function.Surjective (ansLin tLayout z) := by
  obtain ⟨hl, h22, h25, h26, h27, h0, h12⟩ := hz
  set p : Fin 28 → E := fun b ↦ z.getD b 0 with hp
  have hz : List.ofFn p = z := ofFn_getD z hl
  rw [← hz]
  set c := p ⟨22, by norm_num⟩ * ((1 - p ⟨25, by norm_num⟩) * ((1 - p ⟨26, by norm_num⟩) *
    (1 - p ⟨27, by norm_num⟩))) with hc
  have hT : ∏ b ∈ ({⟨25, by norm_num⟩, ⟨26, by norm_num⟩, ⟨27, by norm_num⟩} : Finset (Fin 28)), (1 - p b) =
      (1 - p ⟨25, by norm_num⟩) * ((1 - p ⟨26, by norm_num⟩) * (1 - p ⟨27, by norm_num⟩)) := by
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
  have m0 := memT ∅ (by simp) p
  rw [Finset.prod_insert (Finset.notMem_empty _), Finset.prod_empty, mul_one, hT, ← mul_assoc] at m0
  have mj : ∀ j : Fin 28, j.val < 3 → c * p j ∈ Set.range (ansLin tLayout (List.ofFn p)) := by
    intro j hj
    have := memT {j} (by simp; omega) p
    rwa [Finset.prod_insert (by simp; omega), Finset.prod_singleton, hT,
      show ∀ a b d : E, a * b * d = a * d * b from fun a b d ↦ by ring] at this
  have hc0 : c ≠ 0 := by
    have s1 : (1 : E) - p ⟨25, by norm_num⟩ ≠ 0 := sub_ne_zero.2 (Ne.symm h25)
    have s2 : (1 : E) - p ⟨26, by norm_num⟩ ≠ 0 := sub_ne_zero.2 (Ne.symm h26)
    have s3 : (1 : E) - p ⟨27, by norm_num⟩ ≠ 0 := sub_ne_zero.2 (Ne.symm h27)
    exact mul_ne_zero h22 (mul_ne_zero s1 (mul_ne_zero s2 s3))
  have m0' : c ∈ Set.range (ansLin tLayout (List.ofFn p)) := by rw [hc, ← mul_assoc]; exact m0
  have m1 := mj ⟨0, by norm_num⟩ (by norm_num)
  rcases h12 with h | h
  · exact surjective_of_three _ hc0 h0 h m0' m1 (mj ⟨1, by norm_num⟩ (by norm_num))
  · exact surjective_of_three _ hc0 h0 h m0' m1 (mj ⟨2, by norm_num⟩ (by norm_num))

end

end V5z.MaskUniform
