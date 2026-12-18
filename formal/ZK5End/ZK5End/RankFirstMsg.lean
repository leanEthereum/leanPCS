-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `PostLam`'s rank step). The round polynomial is leanerVM `mumbai`'s (6175f1a0, MIT OR
-- Apache-2.0: `Statement/Prover/Whir.lean`'s `roundA`, `roundC0A`; `LeanVM/Protocol/Whir/Complete`'s `roundC0`,
-- `basisTable`, `polyEval_roundQuad`), the computation `PlainView.Lines`'s `round_dot_eq_zero` at round `0`.
import ZK5End.AdaptCutStatic
import ZK5End.GoodPoints
import Zk5Reveal.Reveal
import ZK5End.MaskUniformAlg
import WhirView.ViewBridge
import PlainView.Lines

/-!
# The first sumcheck message is unpredictable on the answer's fibre (`rank_firstMsg_W`, `rank_firstMsg_T`)

The opening's first message (`roundA target W₀ f₀`, `W₀ = pcsWeightTable n z P λ`, `f₀ = stackTableA n t`) is two
scalars `(c₀, c₂)`. Its constant coefficient is, with `a = n − 6` the first coordinate WHIR folds,

  `c₀ = (1 + z_a) · t(z[a ↦ 0]) + λ (1 + P_a) · t(P[a ↦ 0])` (**`roundC0A_pcs`**),

so at the layouts' claim points (`P_a = 0`, the masks invisible at `P`) the mask enters `c₀` only through
`(1 + z_a) · m(z[a ↦ 0])`. **`ansPairLin L z`**: the mask's map `r ↦ (m(z), m(z[a ↦ 0]))`; it is onto `E²` at the good
points `GW2`, `GT2` (`ansPairW_surjective`, `ansPairT_surjective`: the sub-cube masks on `a = 1` give
`(z_a c, 0)`-directions, those on `a = 0` (`W`: the class `(h, a) = (0, 0)`; `T`: `κ ⊗` the groups `g < 4`) the
others). So on the fibre `{r : t_r(z) = o}` the first message's constant coefficient takes every value equally often:
**`card_fib_c0`**: `|fib ∩ {c₀ = v}| · |E| = |fib|` (`rank_firstMsg_W`, `rank_firstMsg_T` at `wLayout`, `tLayout`).
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Protocol.Whir.Complete (foldAll roundC0 roundC2 basisTable stackTable)
open LeanVM.Protocol.EndToEnd (boolPoint laneBits IsMultilinearFn)
open PcsQuotient V5zCore
open Finset

set_option autoImplicit false
set_option linter.deprecated false

namespace V5z.StepWT

noncomputable section

/-! ### The constant coefficient of the first round -/

/-- **The first message's constant coefficient** (`roundA`'s first scalar) of the table `t` at the out-of-domain
point `z`, the claim point `P` and `λ`. -/
def firstC0 (n : ℕ) (z P : List E) (lam : E) (t : Array K) : E :=
  roundC0A (pcsWeightTable n z P lam) (stackTableA n t)

/-- The point `w` with its coordinate `a = n − 6` set to `x`. -/
def setA {n : ℕ} (w : Fin n → E) (x : E) : Fin n → E := fun k ↦ if k.val = n - 6 then x else w k

theorem roundC0_eq_dot (W g : List E) (hl : W.length = g.length) (he : Even W.length) :
    roundC0 W g = dot (foldPairs 0 W) (foldPairs 0 g) := by
  have h := LeanVM.Protocol.Whir.Complete.polyEval_roundQuad 0 W g hl he
  rw [LeanVM.Protocol.Whir.Complete.roundQuad, LeanVM.Protocol.Whir.Complete.polyEval_three] at h
  simpa using h

open V5zCore.PlainView in
theorem whirPt_setA {n : ℕ} (hn : 6 ≤ n) (w : Fin n → E) (x : E) :
    whirPt (setA w x) = x :: (whirPt w).drop 1 := by
  have hset : List.ofFn (setA w x) = (List.ofFn w).set (n - 6) x := by
    apply List.ext_getElem (by simp)
    intro e h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_set, setA]
    split_ifs <;> first | rfl | omega
  have hd : ((List.ofFn w).set (n - 6) x).drop (n - 6) = x :: (List.ofFn w).drop (n - 6 + 1) := by
    apply List.ext_getElem (by simp; omega)
    intro e h₁ h₂
    rcases e with _ | e
    · simp
    · simp only [List.getElem_drop, List.getElem_set, List.getElem_cons_succ]
      split_ifs
      · omega
      · congr 1; omega
  have ht : ((List.ofFn w).set (n - 6) x).take (n - 6) = (List.ofFn w).take (n - 6) :=
    List.take_set_of_le (le_refl _)
  have hl : ((List.ofFn w).drop (n - 6)).length = 6 := by simp; omega
  rw [whirPt, hset, hd, ht, whirPt, List.drop_append_of_le_length (by omega), List.drop_drop, List.cons_append]

open V5zCore.PlainView in
/-- The kernel of a point at a rotated point whose lane coordinate `0` is `0`. -/
theorem eqEval_rot_zero {n : ℕ} (hn : 6 ≤ n) (w : Fin n → E) (s : List E) (hs : s.length = n - 1) :
    eqEval (List.ofFn w) (((0 : E) :: s).drop laneBits ++ ((0 : E) :: s).take laneBits) =
      (1 + w ⟨n - 6, by omega⟩) * eqEval ((whirPt w).drop 1) s := by
  rw [← rot_whirPt hn w, LeanVM.Protocol.Whir.Complete.eqEval_rotate _ _ _ (by simp; omega)]
  rw [← List.take_append_drop 1 (whirPt w),
    show ((0 : E) :: s) = [0] ++ s from rfl,
    LeanVM.Protocol.Whir.Complete.eqEval_append _ _ _ _ (by simp; omega), List.take_append_drop]
  have h0 : (whirPt w).take 1 = [w ⟨n - 6, by omega⟩] := by
    have := whirPt_getD hn w 0
    rw [List.take_one, List.head?_eq_getElem? ]
    rw [List.getD_eq_getElem _ _ (by simp; omega)] at this
    simp only [Fin.val_zero, add_zero] at this
    rw [List.getElem?_eq_getElem (by simp; omega), this]
    rfl
  rw [h0]
  simp [eqEval]

open V5zCore.PlainView LeanVM.Protocol.Whir.Complete in
/-- **Round `0`'s constant coefficient**, list form: `(1 + z_a) t(z[a ↦ 0]) + λ (1 + P_a) t(P[a ↦ 0])`. -/
theorem roundC0_basis {n : ℕ} (hn : 6 ≤ n) (z P : Fin n → E) (lam : E) (t : Table n) :
    roundC0 (basisTable n (powers lam 2) [(eqEval (List.ofFn z), 0), (eqEval (List.ofFn P), 0)]) (stack₀ t) =
      (1 + z ⟨n - 6, by omega⟩) * t.eval (setA z 0) + lam * ((1 + P ⟨n - 6, by omega⟩) * t.eval (setA P 0)) := by
  set W := basisTable n (powers lam 2) [(eqEval (List.ofFn z), 0), (eqEval (List.ofFn P), 0)] with hWdef
  set g := stack₀ t with hgdef
  have hW : W.length = 2 ^ ([(0 : E)].length + (n - 1)) := by
    rw [hWdef, basisTable, length_tableOf]; congr 1; simp; omega
  have hg : g.length = 2 ^ ([(0 : E)].length + (n - 1)) := by
    rw [hgdef, stack₀, length_stackTable]; congr 1; simp; omega
  rw [roundC0_eq_dot W g (by rw [hW, hg]) (by rw [hW]; exact Nat.even_pow.mpr ⟨even_two, by simp⟩)]
  have hfW : foldPairs 0 W = foldAll W [0] := rfl
  have hfg : foldPairs 0 g = foldAll g [0] := rfl
  rw [hfW, hfg, dot_eq_sum _ _ (by rw [length_foldAll [0] W (n - 1) hW, length_foldAll [0] g (n - 1) hg]),
    length_foldAll [0] W (n - 1) hW]
  have hml : ∀ c ∈ [((eqEval (List.ofFn z), (0 : E)) : StackClaim), (eqEval (List.ofFn P), 0)],
      IsMultilinearFn n c.1 := by
    intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl
    · simpa using isMultilinearFn_eqEval (List.ofFn z)
    · simpa using isMultilinearFn_eqEval (List.ofFn P)
  have hterm : ∀ x ∈ range (2 ^ (n - 1)), (foldAll W [0]).getD x 0 * (foldAll g [0]).getD x 0 =
      (1 + z ⟨n - 6, by omega⟩) * (eqEval ((whirPt z).drop 1) (boolPoint (n - 1) x) * (foldAll g [0]).getD x 0) +
        lam * ((1 + P ⟨n - 6, by omega⟩) *
          (eqEval ((whirPt P).drop 1) (boolPoint (n - 1) x) * (foldAll g [0]).getD x 0)) := by
    intro x hx
    rw [getD_foldAll_eq W [0] (n - 1) x hW (mem_range.mp hx), hWdef,
      multilinearEval_basisTable (by simp [laneBits]; omega) _ _ hml _ (by simp; omega)]
    simp only [batchedBasis, List.map_cons, List.map_nil, WhirView.dot_powers_two, List.singleton_append]
    rw [eqEval_rot_zero hn z _ (by simp), eqEval_rot_zero hn P _ (by simp)]
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have hgl : (foldAll g [0]).length = 2 ^ (n - 1) := length_foldAll [0] g (n - 1) hg
  rw [sum_eq_multilinearEval _ _ (n - 1) hgl (by simp),
    sum_eq_multilinearEval _ _ (n - 1) hgl (by simp), ← me_append, ← me_append,
    List.singleton_append, List.singleton_append, ← whirPt_setA hn, ← whirPt_setA hn,
    ← eval_eq_multilinearEval_stack hn, ← eval_eq_multilinearEval_stack hn]

/-- **Round `0`'s constant coefficient** (`roundC0A` of the opening's arrays). -/
theorem firstC0_eq {n : ℕ} (hn : 6 ≤ n) (z P : Fin n → E) (lam : E) (t : Table n) :
    firstC0 n (List.ofFn z) (List.ofFn P) lam t.toArray =
      (1 + z ⟨n - 6, by omega⟩) * t.eval (setA z 0) + lam * ((1 + P ⟨n - 6, by omega⟩) * t.eval (setA P 0)) := by
  unfold firstC0
  rw [Enc.roundC0A_eq, WhirView.pcsWeightTable_toList hn _ _ [(eqEval (List.ofFn z), 0), (eqEval (List.ofFn P), 0)]
    rfl (by simp) (by simp) lam]
  have hs : (stackTableA n t.toArray).toList = stack₀ t := WhirView.stack₀A_toList t
  rw [hs]
  exact roundC0_basis hn z P lam t

/-! ### The mask's answers at `z` and at `z[a ↦ 0]` -/

open V5z.MaskUniform

/-- **The mask's two answers**: `r ↦ (m_r(z), m_r(z[a ↦ 0]))`. -/
def ansPairLin (L : V5zCore.Layout) (z : Fin L.n → E) : (Fin L.maskDim → K) →ₗ[K] E × E :=
  LinearMap.prod (ansLin L (List.ofFn z)) (ansLin L (List.ofFn (setA z 0)))

theorem ansPairLin_apply (L : V5zCore.Layout) (z : Fin L.n → E) (r : Fin L.maskDim → K) :
    ansPairLin L z r = (tableEval (L.maskOf r).toArray (List.ofFn z),
      tableEval (L.maskOf r).toArray (List.ofFn (setA z 0))) := rfl

/-- A linear map onto `E × E` from the directions `(e, 0)` and onto the second coordinate. -/
theorem surjective_pair {M : Type*} [AddCommGroup M] [Module K M] (Φ : M →ₗ[K] E × E)
    (h1 : ∀ e : E, (e, (0 : E)) ∈ Set.range Φ) (h2 : Function.Surjective ((LinearMap.snd K E E).comp Φ)) :
    Function.Surjective Φ := by
  rintro ⟨u, v⟩
  obtain ⟨m, hm⟩ := h2 v
  obtain ⟨m', hm'⟩ := h1 (u - (Φ m).1)
  refine ⟨m + m', ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.snd_apply] at hm
  rw [map_add, hm']
  ext
  · simp
  · simp [hm]

/-- A `K`-subspace of `E` holding `c, c x, c y, c x y` (`c ≠ 0`, `x, y ∉ K`) is everything. -/
theorem mem_of_two (S : Submodule K E) {c x y : E} (hc : c ≠ 0) (hx : x ∉ Set.range (algebraMap K E))
    (hy : y ∉ Set.range (algebraMap K E)) (h1 : c ∈ S) (h2 : c * x ∈ S) (h3 : c * y ∈ S)
    (h4 : c * (x * y) ∈ S) (e : E) : e ∈ S := by
  obtain ⟨m, hm⟩ := surjective_of_two S.subtype hc hx hy ⟨⟨c, h1⟩, rfl⟩ ⟨⟨_, h2⟩, rfl⟩ ⟨⟨_, h3⟩, rfl⟩
    ⟨⟨_, h4⟩, rfl⟩ e
  rw [← hm]
  exact m.2

theorem mem_dir {M : Type*} [AddCommGroup M] [Module K M] (Φ : M →ₗ[K] E × E) {e : E}
    (h : (e, (0 : E)) ∈ Set.range Φ) : e ∈ (LinearMap.range Φ).comap (LinearMap.inl K E E) := by
  rw [Submodule.mem_comap, LinearMap.inl_apply, LinearMap.mem_range]
  exact h

/-- A sub-cube table the selection reaches, by its values at every point. -/
theorem mem_cube_gen {L : V5zCore.Layout} (sel : Fin (2 ^ L.n) → Option (Fin L.maskDim))
    (hsel : L.maskOf = selectLin sel) (S T : Finset (Fin L.n)) (hST : Disjoint S T)
    (hsome : ∀ i, cubeTable S T i ≠ 0 → (sel i).isSome)
    (hinj : ∀ i i', cubeTable S T i ≠ 0 → sel i' = sel i → i' = i) :
    ∃ r, ∀ p : Fin L.n → E, tableEval (L.maskOf r).toArray (List.ofFn p) = (∏ b ∈ S, p b) * ∏ b ∈ T, (1 - p b) := by
  obtain ⟨r, hr⟩ := mem_range_selectLin sel _ hsome hinj
  exact ⟨r, fun p ↦ by rw [hsel, hr, tableEval_cubeTable S T hST]⟩

/-! ### `W` -/

theorem haMaskSel_some' (i : Fin (2 ^ 26)) (h : ¬ (i.val / 2 ^ 19 % 2 = 1 ∧ i.val / 2 ^ 20 % 2 = 0)) :
    (haMaskSel 26 i).isSome := by
  rw [haMaskSel_eq, if_neg h]
  exact finOpt_isSome (haCode_lt _ i.isLt)

theorem haMaskSel_inj' (i i' : Fin (2 ^ 26)) (h : ¬ (i.val / 2 ^ 19 % 2 = 1 ∧ i.val / 2 ^ 20 % 2 = 0))
    (e : haMaskSel 26 i' = haMaskSel 26 i) : i' = i := by
  have hi := i.isLt
  have hi' := i'.isLt
  have hlt := haCode_lt _ hi
  rw [haMaskSel_eq, haMaskSel_eq, if_neg h] at e
  by_cases h1 : i'.val / 2 ^ 19 % 2 = 1 ∧ i'.val / 2 ^ 20 % 2 = 0
  · rw [if_pos h1] at e
    exact absurd e.symm (finOpt_ne_none hlt)
  · rw [if_neg h1] at e
    have := finOpt_inj hlt e
    unfold haCode at this
    apply Fin.ext
    split_ifs at this <;> omega

/-- The masks of `W` reach every sub-cube table off the class `(h, a) = (1, 0)`. -/
theorem memW_cube (S T : Finset (Fin 26)) (hST : Disjoint S T)
    (hcls : ∀ i : Fin (2 ^ 26), cubeTable S T i ≠ 0 → ¬ (i.val / 2 ^ 19 % 2 = 1 ∧ i.val / 2 ^ 20 % 2 = 0)) :
    ∃ r, ∀ p : Fin 26 → E, tableEval (wLayout.maskOf r).toArray (List.ofFn p) =
      (∏ b ∈ S, p b) * ∏ b ∈ T, (1 - p b) :=
  mem_cube_gen (L := wLayout) (haMaskSel 26) rfl S T hST (fun i hi ↦ haMaskSel_some' i (hcls i hi))
    (fun i i' hi e ↦ haMaskSel_inj' i i' (hcls i hi) e)

theorem setA_ne {n : ℕ} (w : Fin n → E) (x : E) (b : Fin n) (hb : b.val ≠ n - 6) : setA w x b = w b := by
  simp [setA, hb]

theorem setA_eq {n : ℕ} (w : Fin n → E) (x : E) (b : Fin n) (hb : b.val = n - 6) : setA w x b = x := by
  simp [setA, hb]

/-- `W`'s masks on `a = 1`: `(Π_{20 ∪ J} z_b, 0)`. -/
theorem memW_one (J : Finset (Fin 26)) (hJ : ∀ j ∈ J, j.val < 2) (z : Fin 26 → E) :
    (∏ b ∈ insert ⟨20, by norm_num⟩ J, z b, (0 : E)) ∈ Set.range (ansPairLin wLayout z) := by
  have hnot : (⟨20, by norm_num⟩ : Fin 26) ∉ J := fun h ↦ by have := hJ _ h; simp at this
  obtain ⟨r, hr⟩ := memW_cube (insert ⟨20, by norm_num⟩ J) ∅ (Finset.disjoint_empty_right _) fun i hi ↦ by
    have := (testBit_iff _ _).1 ((cubeTable_ne_zero hi).1 _ (Finset.mem_insert_self _ _))
    simp only at this
    omega
  refine ⟨r, Prod.ext ((hr z).trans (by simp)) ((hr (setA z 0)).trans ?_)⟩
  rw [Finset.prod_insert hnot, setA_eq z 0 _ rfl]
  simp

/-- `W`'s masks on `(h, a) = (0, 0)`: second answer `Π_J z_b (1 − z_19)`. -/
theorem memW_zero (J : Finset (Fin 26)) (hJ : ∀ j ∈ J, j.val < 2) (z : Fin 26 → E) :
    (∏ b ∈ J, z b) * (1 - z ⟨19, by norm_num⟩) ∈
      Set.range ((LinearMap.snd K E E).comp (ansPairLin wLayout z)) := by
  have hST : Disjoint J {⟨19, by norm_num⟩, ⟨20, by norm_num⟩} := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    have := hJ b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
    rcases hb' with rfl | rfl <;> simp at this
  obtain ⟨r, hr⟩ := memW_cube J {⟨19, by norm_num⟩, ⟨20, by norm_num⟩} hST fun i hi ↦ by
    have h19 := (testBit_false_iff _ _).1 ((cubeTable_ne_zero hi).2 ⟨19, by norm_num⟩ (by simp)
      (fun h ↦ Finset.disjoint_left.1 hST h (by simp)))
    simp only at h19
    omega
  refine ⟨r, (hr (setA z 0)).trans ?_⟩
  rw [Finset.prod_pair (by simp), setA_ne z 0 _ (by norm_num),
    setA_eq z 0 ⟨20, by norm_num⟩ rfl, sub_zero, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun b hb ↦ setA_ne z 0 b ?_
  have := hJ b hb
  show b.val ≠ 20
  omega

/-- **`W`'s two answers are onto `E²`** at `z₂₀ ≠ 0`, `z₁₉ ≠ 1`, `z₀, z₁ ∉ K`. -/
theorem ansPairW_surjective (z : Fin 26 → E) (h20 : z ⟨20, by norm_num⟩ ≠ 0) (h19 : z ⟨19, by norm_num⟩ ≠ 1)
    (h0 : z 0 ∉ Set.range (algebraMap K E)) (h1 : z 1 ∉ Set.range (algebraMap K E)) :
    Function.Surjective (ansPairLin wLayout z) := by
  refine surjective_pair _ (fun e ↦ ?_) ?_
  · have m0 := memW_one ∅ (by simp) z
    have m1 := memW_one {0} (by simp) z
    have m2 := memW_one {1} (by simp) z
    have m3 := memW_one {0, 1} (by simp) z
    rw [Finset.prod_insert (by simp), Finset.prod_empty, mul_one] at m0
    rw [Finset.prod_insert (by simp), Finset.prod_singleton] at m1 m2
    rw [Finset.prod_insert (by simp), Finset.prod_pair (by simp)] at m3
    have := mem_of_two _ h20 h0 h1 (mem_dir _ m0) (mem_dir _ m1) (mem_dir _ m2) (mem_dir _ m3) e
    rw [Submodule.mem_comap, LinearMap.inl_apply, LinearMap.mem_range] at this
    exact this
  · have hc : (1 : E) - z ⟨19, by norm_num⟩ ≠ 0 := sub_ne_zero.2 (Ne.symm h19)
    have m0 := memW_zero ∅ (by simp) z
    have m1 := memW_zero {0} (by simp) z
    have m2 := memW_zero {1} (by simp) z
    have m3 := memW_zero {0, 1} (by simp) z
    rw [Finset.prod_empty, one_mul] at m0
    rw [Finset.prod_singleton, mul_comm] at m1 m2
    rw [Finset.prod_pair (by simp), mul_comm] at m3
    exact surjective_of_two _ hc h0 h1 m0 m1 m2 m3

/-! ### `T` -/

/-- **A table constant on the selection's fibres and zero off it is a selection.** -/
theorem mem_range_selectLin_const {k N : ℕ} (sel : Fin N → Option (Fin k)) (τ : Fin N → K)
    (hnone : ∀ i, sel i = none → τ i = 0) (hconst : ∀ i i', sel i' = sel i → (sel i).isSome → τ i' = τ i) :
    ∃ r, selectLin sel r = τ := by
  classical
  refine ⟨fun j ↦ if h : ∃ i, sel i = some j then τ h.choose else 0, funext fun i ↦ ?_⟩
  show (sel i).elim 0 _ = τ i
  rcases hs : sel i with _ | j
  · exact (hnone i hs).symm
  · have hex : ∃ i', sel i' = some j := ⟨i, hs⟩
    simp only [Option.elim, dif_pos hex]
    exact hconst i _ (hex.choose_spec.trans hs.symm) (by rw [hs]; rfl)

/-- **A sub-cube table's values**: `1` where the bits of `S` are set and those of `T` off `S` clear. -/
theorem cubeTable_eq_ite {n : ℕ} (S T : Finset (Fin n)) (i : Fin (2 ^ n)) :
    cubeTable S T i = if (∀ b ∈ S, (i : ℕ).testBit b = true) ∧ (∀ b ∈ T, b ∉ S → (i : ℕ).testBit b = false)
      then 1 else 0 := by
  unfold cubeTable prodTable
  split_ifs with h
  · refine Finset.prod_eq_one fun b _ ↦ ?_
    by_cases hS : b ∈ S
    · simp [hS, h.1 b hS]
    · by_cases hT : b ∈ T
      · simp [hS, hT, h.2 b hT hS]
      · simp [hS, hT]
  · simp only [not_and_or, not_forall] at h
    rcases h with ⟨b, hb, hbit⟩ | ⟨b, hb, hbS, hbit⟩
    · refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      simp [hb, hbit]
    · refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      simp only [Bool.not_eq_false] at hbit
      simp [hb, hbS, hbit]

/-- The selection of `T`'s kernel layout: two words on one coordinate are one word, or two words of one
`(x'', g)` on `a = 0` at slots other than `(1, 0)`. -/
theorem kerSel_fib (v v' : ℕ) (hi : v < 268435456) (hi' : v' < 268435456)
    (e : kerMaskSel ⟨v', hi'⟩ = kerMaskSel ⟨v, hi⟩) (hs : (kerMaskSel ⟨v, hi⟩).isSome) :
    v' = v ∨ (v % 1048576 = v' % 1048576 ∧ v / 8388608 = v' / 8388608 ∧ v / 4194304 % 2 = 0 ∧
      v' / 4194304 % 2 = 0 ∧ v / 1048576 % 4 ≠ 1 ∧ v' / 1048576 % 4 ≠ 1) := by
  unfold kerMaskSel kerPlace at e hs
  simp only at e hs
  unfold kerSupportCard at e hs
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at e hs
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
  split_ifs at e hs <;> (try simp only [Option.isSome_none, Bool.false_eq_true] at hs) <;>
    first
    | exact absurd e (finOpt_ne_none (by omega))
    | exact absurd e.symm (finOpt_ne_none (by omega))
    | (have := finOpt_inj (by omega) e
       omega)

theorem testBit_eq_of (v v' : ℕ) (hX : v % 2 ^ 20 = v' % 2 ^ 20) (hA : v / 2 ^ 22 % 2 = v' / 2 ^ 22 % 2)
    (hG : v / 2 ^ 23 = v' / 2 ^ 23) (b : ℕ) (hb : b < 20 ∨ b = 22 ∨ 23 ≤ b) : v.testBit b = v'.testBit b := by
  rcases hb with hb | rfl | hb
  · have h1 := Nat.testBit_mod_two_pow v 20 b
    have h2 := Nat.testBit_mod_two_pow v' 20 b
    rw [hX] at h1
    rw [h1] at h2
    simpa [hb] using h2
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hA]
  · have h1 := Nat.testBit_div_two_pow (x := v) (n := 23) (i := b - 23)
    have h2 := Nat.testBit_div_two_pow (x := v') (n := 23) (i := b - 23)
    rw [show b - 23 + 23 = b by omega] at h1 h2
    rw [← h1, ← h2, hG]

/-- The slot bits `20`, `21` at `(1, 0)`: `(v / 2^20) % 4 = 1`. -/
theorem slot_one_iff (v : ℕ) : v.testBit 20 = true ∧ v.testBit 21 = false ↔ v / 1048576 % 4 = 1 := by
  rw [testBit_iff, testBit_false_iff]
  omega

/-- The group bits `25 … 27` clear: `v / 2^23 < 4`. -/
theorem groups_clear_iff (v : ℕ) (hv : v < 268435456) :
    (v.testBit 25 = false ∧ v.testBit 26 = false ∧ v.testBit 27 = false) ↔ v / 8388608 < 4 := by
  rw [testBit_false_iff, testBit_false_iff, testBit_false_iff]
  omega

/-- `T`'s `κ`-table: on `a = 0`, the groups `g < 4`, the sub-cube of `J` in the in-lane bits, at the slots other than
`(1, 0)`. -/
def kapTable (J : Finset (Fin 28)) : Table 28 :=
  cubeTable J {⟨22, by norm_num⟩, ⟨25, by norm_num⟩, ⟨26, by norm_num⟩, ⟨27, by norm_num⟩} -
    cubeTable (insert ⟨20, by norm_num⟩ J)
      {⟨21, by norm_num⟩, ⟨22, by norm_num⟩, ⟨25, by norm_num⟩, ⟨26, by norm_num⟩, ⟨27, by norm_num⟩}

theorem tableEval_sub {n : ℕ} (t t' : Table n) (pt : List E) :
    tableEval (t - t').toArray pt = tableEval t.toArray pt - tableEval t'.toArray pt := by
  rw [sub_eq_add_neg, show -t' = (-1 : K) • t' by simp, V5z.Solve.tableEval_add, V5z.Solve.tableEval_smul,
    map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]

theorem cubeTable_congr {n : ℕ} (S T : Finset (Fin n)) (i i' : Fin (2 ^ n))
    (h : ∀ b : Fin n, b ∈ S ∨ b ∈ T → (i : ℕ).testBit b = (i' : ℕ).testBit b) :
    cubeTable S T i = cubeTable S T i' := by
  rw [cubeTable_eq_ite, cubeTable_eq_ite]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun b hb ↦ (h b (Or.inl hb)) ▸ h1 b hb, fun b hb hbS ↦ (h b (Or.inr hb)) ▸ h2 b hb hbS⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun b hb ↦ (h b (Or.inl hb)).symm ▸ h1 b hb, fun b hb hbS ↦ (h b (Or.inr hb)).symm ▸ h2 b hb hbS⟩

theorem kerMaskSel_some0 (i : Fin (2 ^ 28)) (ha : i.val / 4194304 % 2 = 0) (hg : i.val / 8388608 < 4)
    (hf : i.val / 1048576 % 4 ≠ 1) : (kerMaskSel i).isSome := by
  have hi := i.isLt
  unfold kerMaskSel kerPlace
  simp only
  unfold kerSupportCard
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
  split_ifs <;> first | omega | exact finOpt_isSome (by omega)

/-- **`T`'s `κ`-tables are masks.** -/
theorem kap_mem (J : Finset (Fin 28)) (hJ : ∀ j ∈ J, j.val < 2) :
    ∃ r, selectLin kerMaskSel r = kapTable J := by
  have hJ20 : (⟨20, by norm_num⟩ : Fin 28) ∉ J := fun h ↦ by have := hJ _ h; simp at this
  -- the second cube's condition implies the first's
  have hC : ∀ i : Fin (2 ^ 28), kapTable J i ≠ 0 →
      i.val / 4194304 % 2 = 0 ∧ i.val / 8388608 < 4 ∧ i.val / 1048576 % 4 ≠ 1 := by
    intro i hi
    have hi28 := i.isLt
    set T1 : Finset (Fin 28) := {⟨22, by norm_num⟩, ⟨25, by norm_num⟩, ⟨26, by norm_num⟩, ⟨27, by norm_num⟩}
      with hT1
    set S2 : Finset (Fin 28) := insert ⟨20, by norm_num⟩ J with hS2
    set T2 : Finset (Fin 28) := {⟨21, by norm_num⟩, ⟨22, by norm_num⟩, ⟨25, by norm_num⟩, ⟨26, by norm_num⟩,
      ⟨27, by norm_num⟩} with hT2
    have hk : kapTable J i = cubeTable J T1 i - cubeTable S2 T2 i := rfl
    rw [hk, cubeTable_eq_ite J T1, cubeTable_eq_ite S2 T2] at hi
    have hnJ : ∀ b : Fin 28, 2 ≤ b.val → b ∉ J := fun b hb h ↦ by have := hJ _ h; omega
    by_cases h1 : (∀ b ∈ J, (i : ℕ).testBit b = true) ∧ (∀ b ∈ T1, b ∉ J → (i : ℕ).testBit b = false)
    · obtain ⟨hS, hT⟩ := h1
      have b22 := (testBit_false_iff _ _).1 (hT ⟨22, by norm_num⟩ (by simp [hT1]) (hnJ _ (by norm_num)))
      have b25 := hT ⟨25, by norm_num⟩ (by simp [hT1]) (hnJ _ (by norm_num))
      have b26 := hT ⟨26, by norm_num⟩ (by simp [hT1]) (hnJ _ (by norm_num))
      have b27 := hT ⟨27, by norm_num⟩ (by simp [hT1]) (hnJ _ (by norm_num))
      have hg := (groups_clear_iff _ hi28).1 ⟨b25, b26, b27⟩
      refine ⟨by simpa using b22, hg, fun hf ↦ hi ?_⟩
      obtain ⟨h20, h21⟩ := (slot_one_iff _).2 hf
      have h2 : (∀ b ∈ S2, (i : ℕ).testBit b = true) ∧ (∀ b ∈ T2, b ∉ S2 → (i : ℕ).testBit b = false) := by
        refine ⟨fun b hb ↦ ?_, fun b hb hbS ↦ ?_⟩
        · rcases Finset.mem_insert.1 hb with rfl | hb
          · exact h20
          · exact hS b hb
        · simp only [hT2, Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl
          · exact h21
          all_goals exact hT _ (by simp [hT1]) (fun h ↦ hbS (Finset.mem_insert_of_mem h))
      rw [if_pos ⟨hS, hT⟩, if_pos h2, sub_self]
    · exfalso
      rw [if_neg h1] at hi
      by_cases h2 : (∀ b ∈ S2, (i : ℕ).testBit b = true) ∧ (∀ b ∈ T2, b ∉ S2 → (i : ℕ).testBit b = false)
      · apply h1
        obtain ⟨hS, hT⟩ := h2
        refine ⟨fun b hb ↦ hS b (Finset.mem_insert_of_mem hb), fun b hb hbJ ↦ hT b ?_ ?_⟩
        · simp only [hT1, hT2, Finset.mem_insert, Finset.mem_singleton] at hb ⊢
          tauto
        · intro h
          rcases Finset.mem_insert.1 h with rfl | h
          · simp [hT1] at hb
          · exact hbJ h
      · rw [if_neg h2] at hi
        exact hi (sub_self 0)
  refine mem_range_selectLin_const kerMaskSel _ (fun i hn ↦ ?_) (fun i i' e hs ↦ ?_)
  · by_contra hne
    obtain ⟨ha, hg, hf⟩ := hC i hne
    have := kerMaskSel_some0 i ha hg hf
    rw [hn] at this
    exact absurd this (by simp)
  · rcases kerSel_fib i.val i'.val i.isLt i'.isLt e hs with h | ⟨hX, hG, hA, hA', hF, hF'⟩
    · rw [Fin.ext h]
    · have hz2 : ∀ j : Fin (2 ^ 28), j.val / 1048576 % 4 ≠ 1 →
          cubeTable (insert (⟨20, by norm_num⟩ : Fin 28) J)
            {⟨21, by norm_num⟩, ⟨22, by norm_num⟩, ⟨25, by norm_num⟩, ⟨26, by norm_num⟩, ⟨27, by norm_num⟩} j = 0 := by
        intro j hj
        by_contra hne
        obtain ⟨h1, h2⟩ := cubeTable_ne_zero hne
        exact hj ((slot_one_iff _).1 ⟨h1 _ (Finset.mem_insert_self _ _), h2 ⟨21, by norm_num⟩ (by simp)
          (fun h ↦ by rcases Finset.mem_insert.1 h with h | h
                      · simp at h
                      · have := hJ _ h; simp at this)⟩)
      simp only [kapTable, Pi.sub_apply, hz2 i hF, hz2 i' hF', sub_zero]
      refine cubeTable_congr _ _ _ _ fun b hb ↦ (testBit_eq_of _ _ ?_ ?_ ?_ b ?_).symm
      · simpa using hX
      · simp only [Nat.reducePow]; omega
      · simpa using hG
      · rcases hb with hb | hb
        · have := hJ b hb; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl | rfl <;> simp

/-- `(1 − z₂₅)(1 − z₂₆)(1 − z₂₇)`: the groups `g < 4`. -/
def grp (z : Fin 28 → E) : E := (1 - z ⟨25, by norm_num⟩) * ((1 - z ⟨26, by norm_num⟩) * (1 - z ⟨27, by norm_num⟩))

theorem prod_grp (z : Fin 28 → E) :
    ∏ b ∈ ({⟨25, by norm_num⟩, ⟨26, by norm_num⟩, ⟨27, by norm_num⟩} : Finset (Fin 28)), (1 - z b) = grp z := by
  rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  rfl

/-- `T`'s masks on `a = 1` in the groups `g < 4`: `(Π_{22 ∪ J} z_b · grp z, 0)`. -/
theorem memT_one (J : Finset (Fin 28)) (hJ : ∀ j ∈ J, j.val < 2) (z : Fin 28 → E) :
    ((∏ b ∈ insert ⟨22, by norm_num⟩ J, z b) * grp z, (0 : E)) ∈ Set.range (ansPairLin tLayout z) := by
  have hnot : (⟨22, by norm_num⟩ : Fin 28) ∉ J := fun h ↦ by have := hJ _ h; simp at this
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
  obtain ⟨r, hr⟩ := mem_cube_gen (L := tLayout) kerMaskSel rfl _ _ hST
    (fun i hi ↦ kerMaskSel_some i (key i hi).1 (key i hi).2)
    (fun i i' hi e ↦ kerMaskSel_inj i i' (key i hi).1 (key i hi).2 e)
  have hr : ∀ p : Fin 28 → E, tableEval (tLayout.maskOf r).toArray (List.ofFn p) =
      (∏ b ∈ insert (⟨22, by norm_num⟩ : Fin 28) J, p b) *
        ∏ b ∈ ({⟨25, by norm_num⟩, ⟨26, by norm_num⟩, ⟨27, by norm_num⟩} : Finset (Fin 28)), (1 - p b) := hr
  refine ⟨r, Prod.ext ((hr z).trans (by rw [prod_grp])) ((hr (setA z 0)).trans ?_)⟩
  rw [Finset.prod_insert hnot, setA_eq z 0 _ rfl]
  simp

/-- The `κ`-table's value at `z[a ↦ 0]`. -/
theorem kap_eval (J : Finset (Fin 28)) (hJ : ∀ j ∈ J, j.val < 2) (z : Fin 28 → E) :
    tableEval (kapTable J).toArray (List.ofFn (setA z 0)) =
      (∏ b ∈ J, z b) * (grp z * (1 - z ⟨20, by norm_num⟩ * (1 - z ⟨21, by norm_num⟩))) := by
  have hnJ : ∀ b : Fin 28, 2 ≤ b.val → b ∉ J := fun b hb h ↦ by have := hJ _ h; omega
  rw [kapTable, tableEval_sub, tableEval_cubeTable, tableEval_cubeTable]
  · have h1 : ∏ b ∈ insert (⟨20, by norm_num⟩ : Fin 28) J, setA z 0 b =
        z ⟨20, by norm_num⟩ * ∏ b ∈ J, setA z 0 b :=
      by rw [Finset.prod_insert (hnJ _ (by norm_num)), setA_ne z 0 _ (by norm_num)]
    have hJs : ∏ b ∈ J, setA z 0 b = ∏ b ∈ J, z b := Finset.prod_congr rfl fun b hb ↦ by
      have := hJ b hb
      exact setA_ne z 0 b (by show b.val ≠ 22; omega)
    rw [h1, hJs, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, setA_eq z 0 ⟨22, by norm_num⟩ rfl,
      setA_ne z 0 ⟨21, by norm_num⟩ (by norm_num), setA_ne z 0 ⟨25, by norm_num⟩ (by norm_num),
      setA_ne z 0 ⟨26, by norm_num⟩ (by norm_num), setA_ne z 0 ⟨27, by norm_num⟩ (by norm_num), grp]
    ring
  · rw [Finset.disjoint_left]
    intro b hb hb'
    rcases Finset.mem_insert.1 hb with rfl | hb
    · simp at hb'
    · exact hnJ b (by simp only [Finset.mem_insert, Finset.mem_singleton] at hb'; rcases hb' with rfl | rfl | rfl | rfl | rfl <;> simp) hb
  · rw [Finset.disjoint_left]
    intro b hb hb'
    exact hnJ b (by simp only [Finset.mem_insert, Finset.mem_singleton] at hb'; rcases hb' with rfl | rfl | rfl | rfl <;> simp) hb

/-- `T`'s `κ`-masks: second answer `Π_J z_b · grp z · (1 − z₂₀ (1 − z₂₁))`. -/
theorem memT_zero (J : Finset (Fin 28)) (hJ : ∀ j ∈ J, j.val < 2) (z : Fin 28 → E) :
    (∏ b ∈ J, z b) * (grp z * (1 - z ⟨20, by norm_num⟩ * (1 - z ⟨21, by norm_num⟩))) ∈
      Set.range ((LinearMap.snd K E E).comp (ansPairLin tLayout z)) := by
  obtain ⟨r, hr⟩ := kap_mem J hJ
  refine ⟨r, ?_⟩
  have hm : tLayout.maskOf r = kapTable J := hr
  exact (congrArg (fun t ↦ tableEval (Table.toArray t) (List.ofFn (setA z 0))) hm).trans (kap_eval J hJ z)

/-- **`T`'s two answers are onto `E²`** at `z₂₂ ≠ 0`, `z₂₅, z₂₆, z₂₇ ≠ 1`, `z₀, z₁ ∉ K` and
`1 − z₂₀ (1 − z₂₁) ≠ 0`. -/
theorem ansPairT_surjective (z : Fin 28 → E) (h22 : z ⟨22, by norm_num⟩ ≠ 0) (hg : grp z ≠ 0)
    (hk : 1 - z ⟨20, by norm_num⟩ * (1 - z ⟨21, by norm_num⟩) ≠ 0)
    (h0 : z 0 ∉ Set.range (algebraMap K E)) (h1 : z 1 ∉ Set.range (algebraMap K E)) :
    Function.Surjective (ansPairLin tLayout z) := by
  refine surjective_pair _ (fun e ↦ ?_) ?_
  · have m0 := memT_one ∅ (by simp) z
    have m1 := memT_one {0} (by simp) z
    have m2 := memT_one {1} (by simp) z
    have m3 := memT_one {0, 1} (by simp) z
    rw [Finset.prod_insert (by simp), Finset.prod_empty, mul_one] at m0
    rw [Finset.prod_insert (by simp), Finset.prod_singleton, mul_right_comm] at m1 m2
    rw [Finset.prod_insert (by simp), Finset.prod_pair (by simp), mul_right_comm] at m3
    have := mem_of_two _ (mul_ne_zero h22 hg) h0 h1 (mem_dir _ m0) (mem_dir _ m1) (mem_dir _ m2) (mem_dir _ m3) e
    rw [Submodule.mem_comap, LinearMap.inl_apply, LinearMap.mem_range] at this
    exact this
  · have m0 := memT_zero ∅ (by simp) z
    have m1 := memT_zero {0} (by simp) z
    have m2 := memT_zero {1} (by simp) z
    have m3 := memT_zero {0, 1} (by simp) z
    rw [Finset.prod_empty, one_mul] at m0
    rw [Finset.prod_singleton, mul_comm] at m1 m2
    rw [Finset.prod_pair (by simp), mul_comm] at m3
    exact surjective_of_two _ (mul_ne_zero hg hk) h0 h1 m0 m1 m2 m3

/-! ### The first message's constant coefficient on the answer's fibre -/

theorem eval_add {n : ℕ} (t t' : Table n) (p : Fin n → E) : (t + t').eval p = t.eval p + t'.eval p := by
  rw [← tableEval_ofFn, ← tableEval_ofFn, ← tableEval_ofFn, V5z.Solve.tableEval_add]

theorem one_add_ne_zero {x : E} (h : x ≠ 1) : 1 + x ≠ 0 := fun h' ↦ by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h'
  exact h h'.symm

/-- **`c₀` on the table of data `D` and mask `r`**: a constant plus `(1 + z_a) m_r(z[a ↦ 0])`, at a claim point
with `P_a = 0` where the masks vanish, for every `λ`. -/
theorem firstC0_table (L : V5zCore.Layout) (hn : 6 ≤ L.n) (D : Fin L.dataDim → K) (r : Fin L.maskDim → K)
    (z P : Fin L.n → E) (hPa : P ⟨L.n - 6, by omega⟩ = 0) (hinv : ∀ r, (L.maskOf r).eval P = 0) (lam : E) :
    firstC0 L.n (List.ofFn z) (List.ofFn P) lam (L.table D r).toArray =
      ((1 + z ⟨L.n - 6, by omega⟩) * (L.dataOf D).eval (setA z 0) + lam * (L.dataOf D).eval P) +
        (1 + z ⟨L.n - 6, by omega⟩) * (L.maskOf r).eval (setA z 0) := by
  have hP : setA P 0 = P := funext fun k ↦ by
    unfold setA
    split_ifs with h
    · rw [← hPa]; congr 1; exact Fin.ext h.symm
    · rfl
  rw [firstC0_eq hn z P lam, hP, hPa, Layout.table, eval_add, eval_add, hinv]
  ring

/-- **The answer and `c₀` as an affine map of the mask**, onto `E²` when the two answers are and `z_a ≠ 1`. -/
def ansC0Lin (L : V5zCore.Layout) (z : Fin L.n → E) (c : E) : (Fin L.maskDim → K) →ₗ[K] E × E :=
  LinearMap.prod (ansLin L (List.ofFn z)) (c • ansLin L (List.ofFn (setA z 0)))

theorem ansC0Lin_surjective (L : V5zCore.Layout) (z : Fin L.n → E) {c : E} (hc : c ≠ 0)
    (hs : Function.Surjective (ansPairLin L z)) : Function.Surjective (ansC0Lin L z c) := by
  rintro ⟨u, w⟩
  obtain ⟨r, hr⟩ := hs (u, c⁻¹ * w)
  have h1 : ansLin L (List.ofFn z) r = u := congrArg Prod.fst hr
  have h2 : ansLin L (List.ofFn (setA z 0)) r = c⁻¹ * w := congrArg Prod.snd hr
  refine ⟨r, Prod.ext h1 ?_⟩
  show (c • ansLin L (List.ofFn (setA z 0))) r = w
  rw [LinearMap.smul_apply, h2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

theorem card_eq_sum_fibres {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α) (f : α → β) :
    s.card = ∑ w : β, (s.filter fun a ↦ f a = w).card :=
  Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)

open Classical in
/-- **`rank_firstMsg`, generic, any opened table affine in the mask**: on the answer's fibre `{r : t_r(z) = o}` (the
table of data `D`), the first message's constant coefficient of the table of data `D₁` and mask `r + s` takes each
value on exactly `1/|E|` of the fibre, for every `λ`: at a claim point with `P_a = 0` where the masks vanish,
`z_a ≠ 1`, and the mask's two answers (at `z`, `z[a ↦ 0]`) onto `E²`. -/
theorem card_fib_c0_gen (L : V5zCore.Layout) (hn : 6 ≤ L.n) (D D₁ : Fin L.dataDim → K) (sh : Fin L.maskDim → K)
    (z P : Fin L.n → E) (hPa : P ⟨L.n - 6, by omega⟩ = 0) (hinv : ∀ r, (L.maskOf r).eval P = 0)
    (hza : z ⟨L.n - 6, by omega⟩ ≠ 1) (hs : Function.Surjective (ansPairLin L z)) (lam o v : E) :
    ((fib L D (List.ofFn z) o).filter
        (fun r ↦ firstC0 L.n (List.ofFn z) (List.ofFn P) lam (L.table D₁ (r + sh)).toArray = v)).card *
      Fintype.card E = (fib L D (List.ofFn z) o).card := by
  obtain ⟨c, hc⟩ : ∃ c : E, c = 1 + z ⟨L.n - 6, by omega⟩ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ one_add_ne_zero hza
  have hΦs := ansC0Lin_surjective L z hc0 hs
  set Φ := ansC0Lin L z c with hΦ
  set e0 : E × E := (tableEval (L.dataOf D).toArray (List.ofFn z),
    c * (L.dataOf D₁).eval (setA z 0) + lam * (L.dataOf D₁).eval P + c * (L.maskOf sh).eval (setA z 0)) with he0
  have hpair : ∀ r, (ansOf L D r (List.ofFn z),
      firstC0 L.n (List.ofFn z) (List.ofFn P) lam (L.table D₁ (r + sh)).toArray) = e0 + Φ r := by
    intro r
    rw [firstC0_table L hn D₁ (r + sh) z P hPa hinv lam, ansOf_eq, ← hc, map_add, eval_add]
    refine Prod.ext ?_ ?_
    · show _ = tableEval (L.dataOf D).toArray (List.ofFn z) + ansLin L (List.ofFn z) r
      rw [ansLin_apply]
    · show _ = c * (L.dataOf D₁).eval (setA z 0) + lam * (L.dataOf D₁).eval P + c * (L.maskOf sh).eval (setA z 0) +
        (c • ansLin L (List.ofFn (setA z 0))) r
      rw [LinearMap.smul_apply, ansLin_apply, smul_eq_mul]
      simp only [tableEval_ofFn]
      ring
  have hcard : ∀ w : E, ((fib L D (List.ofFn z) o).filter
      (fun r ↦ firstC0 L.n (List.ofFn z) (List.ofFn P) lam (L.table D₁ (r + sh)).toArray = w)).card =
      (Finset.univ.filter fun r ↦ Φ.toAddMonoidHom r = 0).card := by
    intro w
    have hset : (fib L D (List.ofFn z) o).filter
        (fun r ↦ firstC0 L.n (List.ofFn z) (List.ofFn P) lam (L.table D₁ (r + sh)).toArray = w) =
        Finset.univ.filter (fun r ↦ e0 + Φ.toAddMonoidHom r = (o, w)) := by
      ext r
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show Φ.toAddMonoidHom r = Φ r from rfl, ← hpair r, Prod.mk.injEq]
    rw [hset, Zk5Reveal.card_fiber_affine Φ.toAddMonoidHom hΦs e0 (o, w)]
  have hsum : (fib L D (List.ofFn z) o).card = ∑ w : E, ((fib L D (List.ofFn z) o).filter
      (fun r ↦ firstC0 L.n (List.ofFn z) (List.ofFn P) lam (L.table D₁ (r + sh)).toArray = w)).card :=
    card_eq_sum_fibres _ _
  rw [hsum, Finset.sum_congr rfl (fun w _ ↦ hcard w), Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard v,
    mul_comm]

open Classical in
/-- **`rank_firstMsg`, generic**: the table of the fibre's own data and mask. -/
theorem card_fib_c0 (L : V5zCore.Layout) (hn : 6 ≤ L.n) (D : Fin L.dataDim → K) (z P : Fin L.n → E)
    (hPa : P ⟨L.n - 6, by omega⟩ = 0) (hinv : ∀ r, (L.maskOf r).eval P = 0) (hza : z ⟨L.n - 6, by omega⟩ ≠ 1)
    (hs : Function.Surjective (ansPairLin L z)) (lam o v : E) :
    ((fib L D (List.ofFn z) o).filter
        (fun r ↦ firstC0 L.n (List.ofFn z) (List.ofFn P) lam (L.table D r).toArray = v)).card *
      Fintype.card E = (fib L D (List.ofFn z) o).card := by
  have h := card_fib_c0_gen L hn D D 0 z P hPa hinv hza hs lam o v
  simp only [add_zero] at h
  exact h

open Classical in
/-- **`rank_firstMsg`, the hybrid's table**: on the fibre of the real data `D`, the table the hybrid opens
(`hybTable`: the real table, or the fake data at the claim with the mask moved onto the answer by `fixMask`), for
every `λ`. -/
theorem card_fib_c0_hyb (L : V5zCore.Layout) (hn : 6 ≤ L.n) (fake : Bool) (D : Fin L.dataDim → K)
    (z P : Fin L.n → E) (hPa : P ⟨L.n - 6, by omega⟩ = 0) (hinv : ∀ r, (L.maskOf r).eval P = 0)
    (hza : z ⟨L.n - 6, by omega⟩ ≠ 1) (hs : Function.Surjective (ansPairLin L z)) (claim : Claim) (lam o v : E) :
    ((fib L D (List.ofFn z) o).filter
        (fun r ↦ firstC0 L.n (List.ofFn z) (List.ofFn P) lam (hybTable L fake D r (List.ofFn z) o claim) = v)).card *
      Fintype.card E = (fib L D (List.ofFn z) o).card := by
  cases fake
  · exact card_fib_c0 L hn D z P hPa hinv hza hs lam o v
  · set D' := fakeData L claim.point claim.value
    have h := card_fib_c0_gen L hn D D' (shift0 L D D' (List.ofFn z)) z P hPa hinv hza hs lam o v
    have hset : (fib L D (List.ofFn z) o).filter
        (fun r ↦ firstC0 L.n (List.ofFn z) (List.ofFn P) lam (hybTable L true D r (List.ofFn z) o claim) = v) =
        (fib L D (List.ofFn z) o).filter
        (fun r ↦ firstC0 L.n (List.ofFn z) (List.ofFn P) lam
          (L.table D' (r + shift0 L D D' (List.ofFn z))).toArray = v) :=
      Finset.filter_congr fun r hr ↦ by
        rw [hybTable, if_pos rfl, fixMask_eq_add L D D' (List.ofFn z) o r hr]
    rw [hset]
    exact h

/-! ### At `W` and `T` -/

/-- **`W`'s points for the rank**: `|z| = 26`, `z₂₀ ∉ {0, 1}` (`a`), `z₁₉ ≠ 1` (`h`), `z₀, z₁ ∉ K`. -/
def GW2 (z : List E) : Prop :=
  z.length = 26 ∧ z.getD 20 0 ≠ 0 ∧ z.getD 20 0 ≠ 1 ∧ z.getD 19 0 ≠ 1 ∧
    z.getD 0 0 ∉ Set.range (algebraMap K E) ∧ z.getD 1 0 ∉ Set.range (algebraMap K E)

/-- **`T`'s points for the rank**: `|z| = 28`, `z₂₂ ∉ {0, 1}` (`a`), `z₂₅, z₂₆, z₂₇ ≠ 1` (the groups `g < 4`),
`1 − z₂₀ (1 − z₂₁) ≠ 0` (`κ` seen at the slot coordinates), `z₀, z₁ ∉ K`. -/
def GT2 (z : List E) : Prop :=
  z.length = 28 ∧ z.getD 22 0 ≠ 0 ∧ z.getD 22 0 ≠ 1 ∧ z.getD 25 0 ≠ 1 ∧ z.getD 26 0 ≠ 1 ∧ z.getD 27 0 ≠ 1 ∧
    1 - z.getD 20 0 * (1 - z.getD 21 0) ≠ 0 ∧
    z.getD 0 0 ∉ Set.range (algebraMap K E) ∧ z.getD 1 0 ∉ Set.range (algebraMap K E)

open Classical in
/-- **`rank_firstMsg_W`**: at `W`'s good claim points and `z ∈ GW2`, for every data `D`, answer `o`, `λ` and value
`v`, the first message's constant coefficient is `v` on exactly `1/|E|` of the answer's fibre. -/
theorem rank_firstMsg_W (D : Fin wLayout.dataDim → K) {z : List E} (hz : GW2 z) {pt : List E} (hpt : goodW pt)
    (lam o v : E) :
    ((fib wLayout D z o).filter (fun r ↦ firstC0 26 z pt lam (wLayout.table D r).toArray = v)).card *
      Fintype.card E = (fib wLayout D z o).card := by
  obtain ⟨hl, h20, h20', h19, h0, h1⟩ := hz
  obtain ⟨p, -, rfl⟩ := hpt
  set zf : Fin 26 → E := fun b ↦ z.getD b 0 with hzf
  have hzz : List.ofFn zf = z := ofFn_getD z hl
  rw [← hzz]
  have hPa : wLayout.point p ⟨26 - 6, by decide⟩ = 0 := by
    show haPoint 26 p ⟨20, by decide⟩ = 0
    simp [haPoint]
  exact card_fib_c0 wLayout (by decide) D zf (wLayout.point p) hPa (fun r ↦ MaskHA.wLayout_masksInvisible r p)
    h20' (ansPairW_surjective zf h20 h19 h0 h1) lam o v

open Classical in
/-- **`rank_firstMsg_T`**: the same at `T`'s good claim points and `z ∈ GT2`. -/
theorem rank_firstMsg_T (D : Fin tLayout.dataDim → K) {z : List E} (hz : GT2 z) {pt : List E} (hpt : goodT pt)
    (lam o v : E) :
    ((fib tLayout D z o).filter (fun r ↦ firstC0 28 z pt lam (tLayout.table D r).toArray = v)).card *
      Fintype.card E = (fib tLayout D z o).card := by
  obtain ⟨hl, h22, h22', h25, h26, h27, hk, h0, h1⟩ := hz
  obtain ⟨p, -, rfl⟩ := hpt
  set zf : Fin 28 → E := fun b ↦ z.getD b 0 with hzf
  have hzz : List.ofFn zf = z := ofFn_getD z hl
  rw [← hzz]
  have hPa : tLayout.point p ⟨28 - 6, by decide⟩ = 0 := by
    show kerPoint p ⟨22, by decide⟩ = 0
    simp [kerPoint]
  have hg : grp zf ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm h25)) (mul_ne_zero (sub_ne_zero.2 (Ne.symm h26)) (sub_ne_zero.2 (Ne.symm h27)))
  exact card_fib_c0 tLayout (by decide) D zf (tLayout.point p) hPa (fun r ↦ V5zCore.MaskKer.masksInvisible r p)
    h22' (ansPairT_surjective zf h22 hg hk h0 h1) lam o v

open Classical in
/-- **`rank_firstMsg_hyb_W`**: `rank_firstMsg_W` for the table the hybrid opens (`hybTable`, either world). -/
theorem rank_firstMsg_hyb_W (fake : Bool) (D : Fin wLayout.dataDim → K) {z : List E} (hz : GW2 z) {pt : List E}
    (hpt : goodW pt) (claim : Claim) (lam o v : E) :
    ((fib wLayout D z o).filter (fun r ↦ firstC0 26 z pt lam (hybTable wLayout fake D r z o claim) = v)).card *
      Fintype.card E = (fib wLayout D z o).card := by
  obtain ⟨hl, h20, h20', h19, h0, h1⟩ := hz
  obtain ⟨p, -, rfl⟩ := hpt
  set zf : Fin 26 → E := fun b ↦ z.getD b 0 with hzf
  have hzz : List.ofFn zf = z := ofFn_getD z hl
  rw [← hzz]
  have hPa : wLayout.point p ⟨26 - 6, by decide⟩ = 0 := by
    show haPoint 26 p ⟨20, by decide⟩ = 0
    simp [haPoint]
  exact card_fib_c0_hyb wLayout (by decide) fake D zf (wLayout.point p) hPa
    (fun r ↦ MaskHA.wLayout_masksInvisible r p) h20' (ansPairW_surjective zf h20 h19 h0 h1) claim lam o v

open Classical in
/-- **`rank_firstMsg_hyb_T`**: `rank_firstMsg_T` for the table the hybrid opens (`hybTable`, either world). -/
theorem rank_firstMsg_hyb_T (fake : Bool) (D : Fin tLayout.dataDim → K) {z : List E} (hz : GT2 z) {pt : List E}
    (hpt : goodT pt) (claim : Claim) (lam o v : E) :
    ((fib tLayout D z o).filter (fun r ↦ firstC0 28 z pt lam (hybTable tLayout fake D r z o claim) = v)).card *
      Fintype.card E = (fib tLayout D z o).card := by
  obtain ⟨hl, h22, h22', h25, h26, h27, hk, h0, h1⟩ := hz
  obtain ⟨p, -, rfl⟩ := hpt
  set zf : Fin 28 → E := fun b ↦ z.getD b 0 with hzf
  have hzz : List.ofFn zf = z := ofFn_getD z hl
  rw [← hzz]
  have hPa : tLayout.point p ⟨28 - 6, by decide⟩ = 0 := by
    show kerPoint p ⟨22, by decide⟩ = 0
    simp [kerPoint]
  have hg : grp zf ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm h25)) (mul_ne_zero (sub_ne_zero.2 (Ne.symm h26)) (sub_ne_zero.2 (Ne.symm h27)))
  exact card_fib_c0_hyb tLayout (by decide) fake D zf (tLayout.point p) hPa
    (fun r ↦ V5zCore.MaskKer.masksInvisible r p) h22' (ansPairT_surjective zf h22 hg hk h0 h1) claim lam o v

end

end V5z.StepWT

/-- info: 'V5z.StepWT.rank_firstMsg_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.rank_firstMsg_W

/-- info: 'V5z.StepWT.rank_firstMsg_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.rank_firstMsg_T

/-- info: 'V5z.StepWT.firstC0_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.firstC0_eq

/-- info: 'V5z.StepWT.rank_firstMsg_hyb_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.rank_firstMsg_hyb_W

/-- info: 'V5z.StepWT.rank_firstMsg_hyb_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.rank_firstMsg_hyb_T
