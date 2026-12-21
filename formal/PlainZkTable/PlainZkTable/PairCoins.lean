-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I with WP-E's counting; `docs/ZK_PLAIN_WHIR.md` §3, "(V5)").
import PlainZkTable.Theorems
import N2Claims

/-!
# `PairCoinsW`, `PairCoinsT` from WP-E's counting

Theorems 1 and 5 (`theorem1`, `theorem5`) take, for every pair of leaves `j < i`, some coins opening `j` and not
`i` at which (V5)'s construction holds for `i` (`PairCoinsW`, `PairCoinsT`). WP-E's counting gives them:

* **the bad coins are few**: `#{¬ GoodW} · |E| ≤ 9 · 2^64 · |coins|` (`card_not_goodW`, `badA_wShape1`), and the same
  for `GoodT` (`card_not_goodT`, `badAT_tShape1`): a share of at most `9 / 2^128`;
* **the coins with `Q = (j)` are many**: one query (`nq = 1`), the share of `Q = (j)` is `2^-21` (`W`) or `2^-23`
  (`T`), far above `9 / 2^128`; so some good coins open `j` (`exists_good_Q`), and not `i ≠ j`;
* **the claim point**: any data point meeting (N2), here the deployed points `wData s 0 0`, `tData s 0 0` at an
  `s ∉ K` (`N2Claims.wN2`, `tN2`);
* at good coins, WP-E's `nCondsAt_of_goodW` (with `i`'s domain point, `o = some i`) and `blockSpan_of_good` give
  `PairCoinsW`'s conditions, and `kConds_of_goodT` gives `KCondsBlock`.

**`pairCoinsW`**, **`pairCoinsT`**: the two hypotheses, unconditionally. **`theorem1'`**, **`theorem5'`**: Theorems 1
and 5 with only the game's soundness as hypothesis.
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable

open Finset LeanVM.Parameters LeanVM.Protocol MaskBad MaskHA
open scoped ENNReal

noncomputable section

/-- **Some coins with the query positions `q` are good**: if the bad coins number at most `A / |E|` of all and
`A · |{Q}| < |E|`, the good coins meet every fibre `Q = q`. -/
theorem exists_good_Q {n nq : ℕ} (G : OpenCoins n 1 nq → Prop) (A : ℕ)
    (hA : (open scoped Classical in (univ.filter fun c ↦ ¬ G c).card) * Fintype.card E ≤
      A * Fintype.card (OpenCoins n 1 nq))
    (hlt : A * Fintype.card (Fin nq → Fin (2 ^ (n - 5))) < Fintype.card E) (q : Fin nq → Fin (2 ^ (n - 5))) :
    ∃ c : OpenCoins n 1 nq, c.Q = q ∧ G c := by
  classical
  by_contra hne'
  have hne : ∀ c : OpenCoins n 1 nq, c.Q = q → ¬ G c := fun c hq hg ↦ hne' ⟨c, hq, hg⟩
  set X := Fintype.card (CoinIdx n 1 → E)
  set Y := Fintype.card (Fin nq → Fin (2 ^ (n - 5)))
  have hinj : X ≤ (univ.filter fun c ↦ ¬ G c).card := by
    show Fintype.card _ ≤ _
    rw [← card_univ]
    refine card_le_card_of_injOn (fun x ↦ (coinsEquiv n 1 nq).symm (x, q)) (fun x _ ↦ ?_) (fun x _ y _ hxy ↦ ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact hne _ (coinsEquiv_symm_Q _)
    · have := congrArg (coinsEquiv n 1 nq) hxy
      simp only [Equiv.apply_symm_apply, Prod.mk.injEq, and_true] at this
      exact this
  have hcard : Fintype.card (OpenCoins n 1 nq) = X * Y := by
    rw [Fintype.card_congr (coinsEquiv n 1 nq), Fintype.card_prod]
  have hpos : 0 < X := Fintype.card_pos
  have h1 : X * Fintype.card E ≤ X * (A * Y) := by
    calc X * Fintype.card E ≤ (univ.filter fun c ↦ ¬ G c).card * Fintype.card E := Nat.mul_le_mul_right _ hinj
      _ ≤ A * Fintype.card (OpenCoins n 1 nq) := by convert hA
      _ = X * (A * Y) := by rw [hcard]; ring
  have := Nat.le_of_mul_le_mul_left h1 hpos
  omega

/-- Some `s ∉ K` (`|K| = 2^64 < 2^192 = |E|`). -/
theorem exists_notInK : ∃ s : E, ¬ InK K s := by
  classical
  by_contra h'
  have h : ∀ s : E, InK K s := fun s ↦ by_contra fun hs ↦ h' ⟨s, hs⟩
  have h1 := N2Claims.card_s_inK
  rw [filter_true_of_mem fun s _ ↦ h s, card_univ, card_E] at h1
  norm_num at h1

/-! ## `W` -/

/-- **`PairCoinsW` holds**: for every pair of `W`'s leaves `j < i`, coins of one query, at `j`, meeting WP-C's
conditions with `i`'s domain point added and `BlockSpan` (WP-E's counting: all but `9 / 2^128` of the coins are
good, `2^-21` of them query `j`). -/
theorem pairCoinsW : PairCoinsW := by
  intro i j hji
  obtain ⟨s, hs⟩ := exists_notInK
  set p : Fin wLayout.dv → E := N2Claims.wData s 0 0
  have hA := (card_not_goodW (m := 1) (nq := 1) wShape1 (by decide) wLoW leafPtW p).trans
    (Nat.mul_le_mul_right _ badA_wShape1)
  obtain ⟨c, hcQ, hc⟩ := exists_good_Q (n := 26) (nq := 1) (GoodW wShape1 wLoW leafPtW p) _ hA
    (by rw [card_E]; simp only [Fintype.card_fun, Fintype.card_fin]; norm_num) (fun _ ↦ j)
  have hY : Qset (e := 19) c ∪ {K.ofBits i.val} ⊆ ↑(pts leafPtW c.Q (some i)) := by
    rintro y (hy | hy)
    · exact qset_sub_pts c (some i) hy
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      unfold pts
      exact mem_coe.2 (mem_union_right _ (mem_singleton_self _))
  refine ⟨1, c, p, 0, ?_, blockSpan_of_good hc, by rw [hcQ], fun k' ↦ ?_⟩
  · exact nCondsAt_of_goodW le_rfl hc (N2Claims.wN2 hs 0 0) (some i) _ hY
      (qset_insert_interp (e := 19) (by norm_num) c i.val (by norm_num))
  · rw [hcQ]
    exact fun h ↦ (ne_of_lt hji) (Fin.ext h)

/-! ## `T` -/

/-- **`PairCoinsT` holds**: for every pair of `T`'s leaves `j < i`, coins of one query, at `j`, meeting WP-D's
conditions with `i` added (`KCondsBlock`; WP-E's counting: all but `9 / 2^128` of the coins are good, `2^-23` of
them query `j`). -/
theorem pairCoinsT : PairCoinsT := by
  intro i j hji
  obtain ⟨s, hs⟩ := exists_notInK
  set p : Fin tLayout.dv → E := N2Claims.tData s 0 0
  have hA := (card_not_goodT (m := 1) (nq := 1) tShape1 (by decide) wLo leafPt Polynomial.X
    Polynomial.X_ne_zero (by rw [Polynomial.natDegree_X]; norm_num) p).trans
    (Nat.mul_le_mul_right _ badAT_tShape1)
  obtain ⟨c, hcQ, hc⟩ := exists_good_Q (n := 28) (nq := 1) (GoodT tShape1 wLo leafPt Polynomial.X p) _ hA
    (by rw [card_E]; simp only [Fintype.card_fun, Fintype.card_fin]; norm_num) (fun _ ↦ j)
  refine ⟨1, c, p, 0, ?_, by rw [hcQ], fun k' ↦ ?_⟩
  · refine kConds_of_goodT le_rfl hc (N2Claims.tN2 hs 0 0) (interp_of_le (N := 1 + 1) (by norm_num)) (some i)
      le_rfl _ fun k ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) k
    · rw [Fin.snoc_last]
      unfold pts
      exact mem_union_right _ (mem_singleton_self _)
    · rw [Fin.snoc_castSucc]
      exact ofBits_mem_pts c.Q (some i) k
  · rw [hcQ]
    exact fun h ↦ (ne_of_lt hji) (Fin.ext h)

/-! ## Theorems 1 and 5 with the pairs discharged -/

/-- **Theorem 1** for `W`'s layout, the pairs' coins discharged (`pairCoinsW`): only the game's soundness. -/
theorem theorem1' [Fintype Digest] [SampleableType (Fin wLayout.maskDim → K)] {Γ : Game wLayout} {Qp : ℕ}
    {εc : ℕ → ℝ≥0∞} (hΓ : Γ.Sound N2W ($ᵗ (Fin wLayout.maskDim → K)) Qp pBlock εc) :
    Theorem1 N2W fun Q ↦ 2 * merkleTerm wLayout (leafBound (2 ^ 21)) pBlock Qp Q + εc Q :=
  theorem1 hΓ pairCoinsW

/-- **Theorem 5** for `T`'s layout, the pairs' coins discharged (`pairCoinsT`): only the game's soundness. -/
theorem theorem5' [Fintype Digest] [SampleableType (Fin tLayout.maskDim → K)] {Γ : Game tLayout} {Qp : ℕ}
    {εc : ℕ → ℝ≥0∞} (hΓ : Γ.Sound N2T ($ᵗ (Fin tLayout.maskDim → K)) Qp pBlock εc) :
    Theorem5 N2T fun Q ↦ 2 * merkleTerm tLayout (leafBound (2 ^ 23)) pBlock Qp Q + εc Q :=
  theorem5 hΓ pairCoinsT

end

end V5zCore.PlainZkTable

/-- info: 'V5zCore.PlainZkTable.pairCoinsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.pairCoinsW

/-- info: 'V5zCore.PlainZkTable.pairCoinsT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.pairCoinsT

/-- info: 'V5zCore.PlainZkTable.theorem1'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.theorem1'

/-- info: 'V5zCore.PlainZkTable.theorem5'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.theorem5'
