-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E with an adaptive claim point; `docs/ZK_PLAIN_WHIR.md` §3 "The bad set").
import MaskBad.Ha
import MaskBad.Ker

/-!
# The bad set split: point-free conditions and the claim point's

`Good S U P c` involves the claim point's lane coordinates `P` only through `alpha_P` (no `α_i` a conjugate of `P_i`).
With the claim point chosen after the out-of-domain point (the adaptive game), `BadBound … p` at one fixed `p` does
not bound the bad coins: the split is

* **`GoodFree S U c`**: every condition but `alpha_P` (`¬ InK α_i`, `alpha_z`, the high bits, `z ≠ 1`, (N4)'s `U`),
  a function of the coins alone; **`PointBad P c`**: some `α_i` a conjugate of `P_i`.
  `good_iff`: `Good S U P c ↔ GoodFree S U c ∧ ¬ PointBad P c`.
* **The counts**: `card_not_goodFree`: `#{¬ GoodFree} · |E| ≤ badA · |coins|`; `card_pointBad`:
  `#{PointBad P} · |E| ≤ 18 · |coins|` for every `P` (`α` is drawn after the point: `18 / |E|` at uniform `α`).
* **The layouts**: `GoodWFree`, `GoodTFree` (`T`'s adds `⟨e_z, κ⟩ ≠ 0` and (K2'), both point-free), and
  `layoutGood_W`, `layoutGood_T`: at an (N2) point, point-free good coins with no conjugate of the point make Lemma 3's
  (Lemma 6's) construction and (V5) work: `Cancels` and `BlockFree` off the queries.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MaskBad

open Finset V5zCore ZkAlg LeanVM.Parameters LeanVM.Protocol MaskHA
open scoped ENNReal

noncomputable section

section Split

variable {n m nq : ℕ} (S : Shape n)
  (U : (Fin nq → Fin (2 ^ (n - 5))) → Option (Fin (2 ^ (n - 5))) → (Fin S.r → Bool) → K)

/-- **The point-free conditions**: `Good` but `alpha_P`. -/
structure GoodFree (c : OpenCoins n m nq) : Prop where
  alpha_notK : ∀ i, ¬ InK K (c.α i)
  alpha_z : ∀ k i, ¬ Conj K (c.α i) (c.z k (S.lane i))
  hi_notK : ∀ k, ∀ b ∈ S.hi, ¬ InK K (c.z k b)
  hi_dist : ∀ k k', k ≠ k' → ∀ b ∈ S.hi, ¬ Conj K (c.z k b) (c.z k' b)
  one : ∀ k, ∀ b ∈ S.one, c.z k b ≠ 1
  lo : ∀ o k, mleK (U c.Q o) (fun j ↦ c.z k (S.lo j)) ≠ 0

/-- **The claim point's bad coins**: some `α_i` a conjugate of `P_i`. -/
def PointBad (P : Fin 6 → E) (c : OpenCoins n m nq) : Prop := ∃ i, Conj K (c.α i) (P i)

variable {S U}

theorem good_iff {P : Fin 6 → E} {c : OpenCoins n m nq} :
    Good S U P c ↔ GoodFree S U c ∧ ¬ PointBad P c := by
  constructor
  · intro h
    exact ⟨⟨h.alpha_notK, h.alpha_z, h.hi_notK, h.hi_dist, h.one, h.lo⟩, fun ⟨i, hi⟩ ↦ h.alpha_P i hi⟩
  · rintro ⟨h, hP⟩
    exact ⟨h.alpha_notK, fun i hi ↦ hP ⟨i, hi⟩, h.alpha_z, h.hi_notK, h.hi_dist, h.one, h.lo⟩

theorem good_of_free {P : Fin 6 → E} {c : OpenCoins n m nq} (h : GoodFree S U c) (hP : ¬ PointBad P c) :
    Good S U P c := good_iff.2 ⟨h, hP⟩

end Split

section Count

open scoped Classical

variable {n m nq : ℕ} (S : Shape n)

/-- **The point-free bad share**: `#{¬ GoodFree} · |E| ≤ badA · |coins|`. -/
theorem card_not_goodFree (U : (Fin nq → Fin (2 ^ (n - 5))) → Option (Fin (2 ^ (n - 5))) → (Fin S.r → Bool) → K)
    (hU : ∀ Q o, U Q o ≠ 0) :
    (univ.filter fun c : OpenCoins n m nq ↦ ¬ GoodFree S U c).card * Fintype.card E ≤
      badA S m * Fintype.card (OpenCoins n m nq) :=
  le_trans (Nat.mul_le_mul_right _ (card_le_card fun c hc ↦ by
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact fun hg ↦ hc (good_iff.1 hg).1)) (card_not_good S U hU 0)

/-- **The claim point's bad share**: `#{PointBad P} · |E| ≤ 18 · |coins|`, for every `P`. -/
theorem card_pointBad (P : Fin 6 → E) :
    (univ.filter fun c : OpenCoins n m nq ↦ PointBad P c).card * Fintype.card E ≤
      18 * Fintype.card (OpenCoins n m nq) := by
  have := card_filter_exists_mul_le univ (fun (i : Fin 6) (c : OpenCoins n m nq) ↦ Conj K (c.α i) (P i))
    (Fintype.card E) (fun _ ↦ 3) fun i _ ↦ card_coins_update (αIdx i) _ _ fun f q ↦
      (card_filter_le_of_imp fun x hx ↦ by
        rw [coinsEquiv_symm_α] at hx; dsimp only at hx; rwa [Function.update_self] at hx).trans
          (card_conj_le (P i))
  refine card_filter_mul_le_of_imp' (fun c h ↦ ?_) (this.trans_eq (by
    simp only [Finset.sum_const, smul_eq_mul, card_univ, Fintype.card_fin]))
  obtain ⟨i, hi⟩ := h
  exact ⟨i, mem_univ _, hi⟩

end Count

/-! ## The layouts -/

section Layouts

variable {m nq : ℕ}

/-- **`W`'s point-free conditions.** -/
def GoodWFree (S : Shape 26) (Wlo : Fin S.r → K → K) (ys : Fin (2 ^ 21) → K) (c : OpenCoins wLayout.n m nq) :
    Prop :=
  GoodFree (m := m) (nq := nq) S (Uof Wlo ys) c

/-- **`T`'s point-free conditions**: the shape's, `⟨e_{z_k}, κ⟩ ≠ 0` and (K2'). -/
def GoodTFree (S : Shape 28) (Wlo : Fin S.r → K → K) (ys : Fin (2 ^ 23) → K) (k2 : Polynomial E)
    (c : OpenCoins 28 m nq) : Prop :=
  GoodFree (m := m) (nq := nq) S (Uof Wlo ys) c ∧ (∀ k, kappaPair (c.z k 20) (c.z k 21) ≠ 0) ∧ k2.eval (c.α 0) ≠ 0

/-- `W`'s claim point's lane coordinates. -/
def wP (S : Shape 26) (p : Fin wLayout.dv → E) : Fin 6 → E := fun i ↦ wLayout.point p (S.lane i)

/-- `T`'s claim point's lane coordinates. -/
def tP (S : Shape 28) (p : Fin tLayout.dv → E) : Fin 6 → E := fun i ↦ tLayout.point p (S.lane i)

theorem goodW_of_free {S : Shape 26} {Wlo : Fin S.r → K → K} {ys : Fin (2 ^ 21) → K} {p : Fin wLayout.dv → E}
    {c : OpenCoins wLayout.n m nq} (h : GoodWFree S Wlo ys c) (hP : ¬ PointBad (wP S p) c) : GoodW S Wlo ys p c :=
  good_of_free h hP

theorem goodT_of_free {S : Shape 28} {Wlo : Fin S.r → K → K} {ys : Fin (2 ^ 23) → K} {k2 : Polynomial E}
    {p : Fin tLayout.dv → E} {c : OpenCoins 28 m nq} (h : GoodTFree S Wlo ys k2 c) (hP : ¬ PointBad (tP S p) c) :
    GoodT S Wlo ys k2 p c :=
  ⟨good_of_free h.1 hP, h.2⟩

open scoped Classical in
/-- **`W`'s point-free bad share**: `#{¬ GoodWFree} · |E| ≤ badA · |coins|`. -/
theorem card_not_goodWFree (S : Shape 26) (hq : nq + 1 < 2 ^ S.r) (Wlo : Fin S.r → K → K) (ys : Fin (2 ^ 21) → K) :
    (univ.filter fun c : OpenCoins wLayout.n m nq ↦ ¬ GoodWFree S Wlo ys c).card * Fintype.card E ≤
      badA S m * Fintype.card (OpenCoins wLayout.n m nq) :=
  card_not_goodFree S (Uof Wlo ys) (fun Q o ↦ Uof_ne_zero hq Wlo ys Q o)

open scoped Classical in
/-- **`T`'s point-free bad share**: `#{¬ GoodTFree} · |E| ≤ (badA + m + 3) · |coins|`. -/
theorem card_not_goodTFree (S : Shape 28) (hq : nq + 1 < 2 ^ S.r) (Wlo : Fin S.r → K → K) (ys : Fin (2 ^ 23) → K)
    (k2 : Polynomial E) (hk2 : k2 ≠ 0) (hdeg : k2.natDegree ≤ 3) :
    (univ.filter fun c : OpenCoins 28 m nq ↦ ¬ GoodTFree S Wlo ys k2 c).card * Fintype.card E ≤
      (badA S m + (m + 3)) * Fintype.card (OpenCoins 28 m nq) :=
  le_trans (Nat.mul_le_mul_right _ (card_le_card fun c hc ↦ by
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    intro hg
    exact hc ⟨(good_iff.1 hg.1).1, hg.2⟩))
    (card_not_goodT (p := fun _ ↦ 0) S hq Wlo ys k2 hk2 hdeg)

/-- **`W`'s construction from the split conditions**: at an (N2) point, `Cancels` and `BlockFree` off the
queries. -/
theorem layoutGood_W {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (p : Fin wLayout.dv → E)
    (hN2 : Function.Surjective (fun H : (Fin 19 → Bool) → K ↦ mleK H (pLo (e := 19) p)))
    (c : OpenCoins wLayout.n 1 nq) (hf : GoodWFree wShape1 wLoW leafPtW c) (hP : ¬ PointBad (wP wShape1 p) c) :
    wLayout.Cancels c p ∧ ∀ π : Fin (2 ^ (wLayout.n - 5)), (∀ j, c.Q j ≠ π) → wLayout.BlockFree c p π := by
  have hc : GoodW wShape1 wLoW leafPtW p c := goodW_of_free hf hP
  refine ⟨?_, fun π hπ ↦ ?_⟩
  · exact wLayout_cancels c p (nCondsAt_of_goodW le_rfl hc hN2 none (Qset c) (qset_sub_pts c none)
      (qset_interp (e := 19) (by norm_num) c (by norm_num; omega)))
  · refine blockFree (e := 19) (by norm_num) c p π (nCondsAt_of_goodW le_rfl hc hN2 (some π) _ ?_
      (qset_insert_interp (e := 19) (by norm_num) c π (by norm_num; omega))) (blockSpan_of_good hc)
      (lt_of_lt_of_le π.isLt (by show (2 : ℕ) ^ 21 ≤ _; norm_num)) (fun j h ↦ hπ j (Fin.ext h))
    classical
    rintro y (hy | hy)
    · exact qset_sub_pts c (some π) hy
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      unfold pts
      exact mem_coe.2 (mem_union_right _ (mem_singleton_self _))

/-- **`T`'s construction from the split conditions**: at an (N2) point, `Cancels` and `BlockFree` off the
queries. -/
theorem layoutGood_T {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (p : Fin 25 → E) (hN2 : N2At p)
    (c : OpenCoins tLayout.n 1 nq) (hf : GoodTFree tShape1 wLo leafPt Polynomial.X c)
    (hP : ¬ PointBad (tP tShape1 p) c) :
    tLayout.Cancels c p ∧ ∀ π : Fin (2 ^ (tLayout.n - 5)), (∀ j, c.Q j ≠ π) → tLayout.BlockFree c p π := by
  have hc : GoodT tShape1 wLo leafPt Polynomial.X p c := goodT_of_free hf hP
  have hI : Interp (nq + 1) := interp_of_le (by omega)
  refine ⟨?_, fun π hπ ↦ ?_⟩
  · exact V5zCore.MaskKer.cancels c p (kConds_of_goodT le_rfl hc hN2 hI none (Nat.le_succ nq) _
      fun j ↦ ofBits_mem_pts c.Q none j)
  · refine V5zCore.MaskKer.blockFree c p π (kConds_of_goodT le_rfl hc hN2 hI (some π) le_rfl _ fun j ↦ ?_) π.isLt
      fun j h ↦ hπ j (Fin.ext h)
    classical
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [Fin.snoc_last]
      unfold pts
      exact mem_union_right _ (mem_singleton_self _)
    · rw [Fin.snoc_castSucc]
      exact ofBits_mem_pts c.Q (some π) j

end Layouts

end

end MaskBad

/-- info: 'MaskBad.card_pointBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.card_pointBad

/-- info: 'MaskBad.layoutGood_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.layoutGood_W

/-- info: 'MaskBad.layoutGood_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MaskBad.layoutGood_T
