-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I: `badProb ≤ εbad` with the claim point chosen after the out-of-domain
-- point; `docs/ZK_PLAIN_WHIR.md` §3, "The bad set").
import PlainZkTable.BadProb
import MaskBad.Split

/-!
# The bad steps' probability, the bad set split

`BadProb.lean` bounds `badProb` at a **fixed** claim point `p`: the prefix-bad set `BadStar L p` (bad coins at `p`, or
scalars bad at `p` for some leaf) and its share from `BadBound … p`. With the point chosen after the out-of-domain
point, a set that depends on `p` cannot be fed to `CoinsUniform`. The split (`MaskBad.Split`):

* **`BadStarG G`**: the prefix-bad set of any condition `G` on the coins (`¬ G`, or for some leaf every query vector
  missing it fails `G`); **`card_badStarG`**: `#BadStarG · (N − 1)^nq ≤ #¬G · N^nq` (`BadProb.card_badStar`'s
  count, for any `G`); **`card_badStarG_ten`**: `10 / 2^128` of the coins when `#¬G · |E| ≤ 9 · 2^64 · |coins|`.
* **`badStar_split_W`**, **`badStar_split_T`**: at an (N2) point, `BadStar L p c → BadStarG Free c ∨ PointBad p c`,
  with `Free` the layout's **point-free** conditions (`GoodWFree`, `GoodTFree`): `BadStarG Free` does not depend on
  the point, and `PointBad p` (some `α_i` a conjugate of the point's lane coordinate `i`) depends on it only through
  `α`, drawn after it. Shares: `badStarFree_W`, `badStarFree_T` (`10 / 2^128`), `pointBad_share_W`, `_T`
  (`18 / 2^192`).
* **`badProb_le_split`**: if a flagged run ends with coins in `B₁ ∪ B₂`, the coins are uniform up to `εfs` and the
  run's coins fall in `B₂` with probability at most `εpt`, then `badProb ≤ |B₁| / |coins| + εfs + εpt`.
  **`badProb_split_W`**, **`badProb_split_T`**: `badProb ≤ 10 / 2^128 + εfs + εpt` from `hflag` (as before), `hfresh`
  (`CoinsUniform`, now only used at the point-free set) and `hpt` (the point's bad `α`).
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics
open OracleComp OracleSpec Common MerkleHide
open Finset
open scoped ENNReal

noncomputable section

namespace BadSplit

open BadProb

/-! ## The prefix-bad set of any condition -/

variable {n m nq : ℕ}

/-- **The prefix-bad set of a condition `G`**: `¬ G`, or for some leaf `i` no query vector missing `i` meets `G`. -/
def BadStarG (G : OpenCoins n m nq → Prop) (c : OpenCoins n m nq) : Prop :=
  ¬ G c ∨ ∃ i : Fin (2 ^ (n - 5)), ∀ Q : Fin nq → Fin (2 ^ (n - 5)), (∀ j, Q j ≠ i) → ¬ G (withQ c Q)

open scoped Classical in
/-- **The prefix-bad share**: `#BadStarG · (N − 1)^nq ≤ #¬G · N^nq`, `N = 2^(n − 5)` the leaves. -/
theorem card_badStarG (G : OpenCoins n m nq → Prop) :
    (univ.filter fun c : OpenCoins n m nq ↦ BadStarG G c).card * (2 ^ (n - 5) - 1) ^ nq ≤
      (univ.filter fun c : OpenCoins n m nq ↦ ¬ G c).card * (2 ^ (n - 5)) ^ nq := by
  set N := 2 ^ (n - 5)
  have hsum := MaskBad.card_filter_eq_sum (splitQ n m nq) (fun c ↦ BadStarG G c)
  have hsum' := MaskBad.card_filter_eq_sum (splitQ n m nq) (fun c ↦ ¬ G c)
  rw [hsum, hsum', sum_mul, sum_mul]
  refine sum_le_sum fun y _ ↦ ?_
  set c₀ := (splitQ n m nq).symm (fun _ ↦ ⟨0, by positivity⟩, y)
  have hfib : ∀ Q, (splitQ n m nq).symm (Q, y) = withQ c₀ Q := fun _ ↦ rfl
  simp_rw [hfib]
  by_cases hs : ∃ i : Fin N, ∀ Q : Fin nq → Fin N, (∀ j, Q j ≠ i) → ¬ G (withQ c₀ Q)
  · obtain ⟨i, hi⟩ := hs
    have h₁ : (univ.filter fun Q : Fin nq → Fin N ↦ BadStarG G (withQ c₀ Q)).card ≤ N ^ nq := by
      refine (card_filter_le _ _).trans_eq ?_
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h₂ : (N - 1) ^ nq ≤ (univ.filter fun Q : Fin nq → Fin N ↦ ¬ G (withQ c₀ Q)).card := by
      rw [← card_missing nq i]
      exact card_le_card fun Q hQ ↦ by
        simp only [mem_filter, mem_univ, true_and] at hQ ⊢
        exact hi Q hQ
    calc _ ≤ N ^ nq * (N - 1) ^ nq := Nat.mul_le_mul_right _ h₁
      _ = (N - 1) ^ nq * N ^ nq := mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_right _ h₂
  · have e : (univ.filter fun Q : Fin nq → Fin N ↦ BadStarG G (withQ c₀ Q)) =
        univ.filter fun Q : Fin nq → Fin N ↦ ¬ G (withQ c₀ Q) := by
      refine filter_congr fun Q _ ↦ ?_
      unfold BadStarG
      simp only [withQ_withQ]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd h hs
      · exact Or.inl
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

open scoped Classical in
/-- **`10 / 2^128` of the coins** from `#¬G · |E| ≤ 9 · 2^64 · |coins|` and `9 N^nq ≤ 10 (N − 1)^nq`. -/
theorem card_badStarG_ten (G : OpenCoins n m nq → Prop) {A cE : ℕ} (hcE : cE = 2 ^ 192)
    (hG : (univ.filter fun c : OpenCoins n m nq ↦ ¬ G c).card * cE ≤
      A * Fintype.card (OpenCoins n m nq)) (hA : A ≤ 9 * 2 ^ 64)
    (h9 : 9 * (2 ^ (n - 5)) ^ nq ≤ 10 * (2 ^ (n - 5) - 1) ^ nq) :
    ((univ.filter fun c : OpenCoins n m nq ↦ BadStarG G c).card : ℝ≥0∞) ≤
      10 / 2 ^ 128 * Fintype.card (OpenCoins n m nq) := by
  set a := (univ.filter fun c : OpenCoins n m nq ↦ BadStarG G c).card
  set b := (univ.filter fun c : OpenCoins n m nq ↦ ¬ G c).card
  set C := Fintype.card (OpenCoins n m nq)
  set M := (2 ^ (n - 5)) ^ nq
  set M' := (2 ^ (n - 5) - 1) ^ nq
  have h1 : a * M' ≤ b * M := card_badStarG G
  rw [hcE] at hG
  have hM : 0 < M := by positivity
  have hM' : 0 < M' := by
    rcases Nat.eq_zero_or_pos M' with h | h
    · rw [h] at h9; omega
    · exact h
  have hb : b * 2 ^ 192 ≤ 9 * 2 ^ 64 * C := hG.trans (Nat.mul_le_mul_right _ hA)
  have key : a * 2 ^ 192 * M' ≤ 10 * 2 ^ 64 * C * M' :=
    calc a * 2 ^ 192 * M' = a * M' * 2 ^ 192 := by ring
      _ ≤ b * M * 2 ^ 192 := Nat.mul_le_mul_right _ h1
      _ = b * 2 ^ 192 * M := by ring
      _ ≤ 9 * 2 ^ 64 * C * M := Nat.mul_le_mul_right _ hb
      _ = 2 ^ 64 * C * (9 * M) := by ring
      _ ≤ 2 ^ 64 * C * (10 * M') := Nat.mul_le_mul_left _ h9
      _ = 10 * 2 ^ 64 * C * M' := by ring
  have k2 : a * 2 ^ 192 ≤ 10 * 2 ^ 64 * C := Nat.le_of_mul_le_mul_right key hM'
  have k3 : a * 2 ^ 128 ≤ 10 * C := by
    have : a * 2 ^ 128 * 2 ^ 64 ≤ 10 * C * 2 ^ 64 := by
      calc a * 2 ^ 128 * 2 ^ 64 = a * 2 ^ 192 := by ring
        _ ≤ 10 * 2 ^ 64 * C := k2
        _ = 10 * C * 2 ^ 64 := by ring
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  have k4 : (a : ℝ≥0∞) * 2 ^ 128 ≤ 10 * C := by exact_mod_cast k3
  calc (a : ℝ≥0∞) ≤ 10 * C / 2 ^ 128 := (ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))).2 k4
    _ = 10 / 2 ^ 128 * C := by rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring

/-- A count over `|E|` as a share. -/
theorem share_of_count {k A C cE : ℕ} (hcE : cE = 2 ^ 192) (h : k * cE ≤ A * C) :
    (k : ℝ≥0∞) ≤ A / 2 ^ 192 * C := by
  rw [hcE] at h
  have h' : (k : ℝ≥0∞) * 2 ^ 192 ≤ A * C := by exact_mod_cast h
  calc (k : ℝ≥0∞) ≤ A * C / 2 ^ 192 := (ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))).2 h'
    _ = A / 2 ^ 192 * C := by rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring

/-! ## The split at the deployed layouts -/

/-- `W`'s point-free conditions (`MaskBad.GoodWFree` at the deployed shape). -/
abbrev FreeW {nq : ℕ} : OpenCoins wLayout.n 1 nq → Prop := MaskBad.GoodWFree MaskBad.wShape1 MaskBad.wLoW MaskBad.leafPtW

/-- `T`'s point-free conditions (`MaskBad.GoodTFree` at the deployed shape). -/
abbrev FreeT {nq : ℕ} : OpenCoins tLayout.n 1 nq → Prop :=
  MaskBad.GoodTFree MaskBad.tShape1 MaskBad.wLo MaskBad.leafPt Polynomial.X

/-- **`W`'s prefix-bad set, split**: at an (N2) point, point-free prefix-bad coins or a bad `α` at the point. -/
theorem badStar_split_W {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (p : Fin wLayout.dv → E) (hN : N2W p)
    (c : OpenCoins wLayout.n 1 nq) (h : BadStar wLayout p c) :
    BadStarG FreeW c ∨ MaskBad.PointBad (MaskBad.wP MaskBad.wShape1 p) c := by
  by_cases hP : MaskBad.PointBad (MaskBad.wP MaskBad.wShape1 p) c
  · exact Or.inr hP
  · left
    rcases h with h | ⟨i, hi⟩
    · exact Or.inl fun hf ↦ h (MaskBad.layoutGood_W hq p hN c hf hP)
    · exact Or.inr ⟨i, fun Q hQ hf ↦ hi Q hQ (MaskBad.layoutGood_W hq p hN (withQ c Q) hf hP)⟩

/-- **`T`'s prefix-bad set, split**. -/
theorem badStar_split_T {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (p : Fin tLayout.dv → E) (hN : N2T p)
    (c : OpenCoins tLayout.n 1 nq) (h : BadStar tLayout p c) :
    BadStarG FreeT c ∨ MaskBad.PointBad (MaskBad.tP MaskBad.tShape1 p) c := by
  by_cases hP : MaskBad.PointBad (MaskBad.tP MaskBad.tShape1 p) c
  · exact Or.inr hP
  · left
    rcases h with h | ⟨i, hi⟩
    · exact Or.inl fun hf ↦ h (MaskBad.layoutGood_T hq p hN c hf hP)
    · exact Or.inr ⟨i, fun Q hQ hf ↦ hi Q hQ (MaskBad.layoutGood_T hq p hN (withQ c Q) hf hP)⟩

open scoped Classical in
/-- **`W`'s point-free prefix-bad share**: `10 / 2^128`. -/
theorem badStarFree_W {nq : ℕ} (hq : nq + 1 < 2 ^ 8) :
    ((univ.filter fun c : OpenCoins wLayout.n 1 nq ↦ BadStarG FreeW c).card : ℝ≥0∞) ≤
      10 / 2 ^ 128 * Fintype.card (OpenCoins wLayout.n 1 nq) :=
  card_badStarG_ten _ (by convert LeanVM.Protocol.card_E) (MaskBad.card_not_goodWFree MaskBad.wShape1 hq MaskBad.wLoW MaskBad.leafPtW)
    MaskBad.badA_wShape1 (nine_le_ten (N := 2 ^ 21) (by norm_num) (by omega) nine_le_ten_21)

open scoped Classical in
/-- **`T`'s point-free prefix-bad share**: `10 / 2^128`. -/
theorem badStarFree_T {nq : ℕ} (hq : nq + 1 < 2 ^ 8) :
    ((univ.filter fun c : OpenCoins tLayout.n 1 nq ↦ BadStarG FreeT c).card : ℝ≥0∞) ≤
      10 / 2 ^ 128 * Fintype.card (OpenCoins tLayout.n 1 nq) :=
  card_badStarG_ten _ (by convert LeanVM.Protocol.card_E) (MaskBad.card_not_goodTFree MaskBad.tShape1 hq MaskBad.wLo MaskBad.leafPt Polynomial.X
    Polynomial.X_ne_zero (by rw [Polynomial.natDegree_X]; norm_num))
    MaskBad.badAT_tShape1 (nine_le_ten (N := 2 ^ 23) (by norm_num) (by omega) nine_le_ten_23)

open scoped Classical in
/-- **The point's bad share**: `18 / 2^192`, at every point. -/
theorem pointBad_share {n nq : ℕ} (P : Fin 6 → E) :
    ((univ.filter fun c : OpenCoins n 1 nq ↦ MaskBad.PointBad P c).card : ℝ≥0∞) ≤
      18 / 2 ^ 192 * Fintype.card (OpenCoins n 1 nq) :=
  share_of_count (by convert LeanVM.Protocol.card_E) (MaskBad.card_pointBad P)

end BadSplit

/-! ## The run -/

namespace TGame

variable {L : Layout} (Γ : TGame L) (bad : (Fin L.dv → E) → Γ.DS → Γ.DQ → Prop)
  [SampleableType (Fin L.maskDim → K)]

open scoped Classical in
/-- **`badProb` from a split**: a flagged run ends with coins in `B₁ ∪ B₂`; the coins are uniform up to `εfs`
(used at `B₁` only), and fall in `B₂` with probability at most `εpt`: `badProb ≤ |B₁| / |coins| + εfs + εpt`. -/
theorem badProb_le_split (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    {C : Type} [Fintype C] (coinsOf : Bool × Γ.FState → C) (B₁ B₂ : C → Prop) {β εfs εpt : ℝ≥0∞}
    (hβ : ((univ.filter B₁).card : ℝ≥0∞) ≤ β * Fintype.card C)
    (hflag : ∀ z ∈ support (Γ.flagExp bad D p A), Γ.Flagged z.2 → B₁ (coinsOf z) ∨ B₂ (coinsOf z))
    (hfresh : Γ.CoinsUniform bad D p A coinsOf εfs)
    (hpt : Pr{let z ← Γ.flagExp bad D p A}[B₂ (coinsOf z)] ≤ εpt) :
    Γ.badProb bad D p A ≤ β + εfs + εpt :=
  (prEvent_mono_of_support (Γ.flagExp bad D p A) (fun z ↦ Γ.Flagged z.2)
    (fun z ↦ B₁ (coinsOf z) ∨ B₂ (coinsOf z)) hflag).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ((hfresh B₁).trans
      (by gcongr; exact ENNReal.div_le_of_le_mul hβ)) hpt))

end TGame

/-- **`badProb` for `W`, the bad set split**: `≤ 10 / 2^128 + εfs + εpt` at an (N2) point, given that a flagged run
ends with prefix-bad coins (`hflag`), the coins are uniform up to `εfs` (`hfresh`, used only at the point-free set)
and the run's `α` is bad at the point with probability at most `εpt` (`hpt`). -/
theorem badProb_split_W {Γ : TGame wLayout} (bad : (Fin wLayout.dv → E) → Γ.DS → Γ.DQ → Prop)
    [SampleableType (Fin wLayout.maskDim → K)] {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (D : Fin wLayout.dataDim → K)
    (p : Fin wLayout.dv → E) (A : Layout.OpeningDistinguisher) (hN : N2W p)
    (coinsOf : Bool × Γ.FState → OpenCoins wLayout.n 1 nq) {εfs εpt : ℝ≥0∞}
    (hflag : ∀ z ∈ support (Γ.flagExp bad D p A), TGame.Flagged _ z.2 → BadProb.BadStar wLayout p (coinsOf z))
    (hfresh : Γ.CoinsUniform bad D p A coinsOf εfs)
    (hpt : Pr{let z ← Γ.flagExp bad D p A}[MaskBad.PointBad (MaskBad.wP MaskBad.wShape1 p) (coinsOf z)] ≤ εpt) :
    Γ.badProb bad D p A ≤ 10 / 2 ^ 128 + εfs + εpt :=
  Γ.badProb_le_split bad D p A coinsOf _ _ (BadSplit.badStarFree_W hq)
    (fun z hz hf ↦ BadSplit.badStar_split_W hq p hN _ (hflag z hz hf)) hfresh hpt

/-- **`badProb` for `T`, the bad set split**: `≤ 10 / 2^128 + εfs + εpt`. -/
theorem badProb_split_T {Γ : TGame tLayout} (bad : (Fin tLayout.dv → E) → Γ.DS → Γ.DQ → Prop)
    [SampleableType (Fin tLayout.maskDim → K)] {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (D : Fin tLayout.dataDim → K)
    (p : Fin tLayout.dv → E) (A : Layout.OpeningDistinguisher) (hN : N2T p)
    (coinsOf : Bool × Γ.FState → OpenCoins tLayout.n 1 nq) {εfs εpt : ℝ≥0∞}
    (hflag : ∀ z ∈ support (Γ.flagExp bad D p A), TGame.Flagged _ z.2 → BadProb.BadStar tLayout p (coinsOf z))
    (hfresh : Γ.CoinsUniform bad D p A coinsOf εfs)
    (hpt : Pr{let z ← Γ.flagExp bad D p A}[MaskBad.PointBad (MaskBad.tP MaskBad.tShape1 p) (coinsOf z)] ≤ εpt) :
    Γ.badProb bad D p A ≤ 10 / 2 ^ 128 + εfs + εpt :=
  Γ.badProb_le_split bad D p A coinsOf _ _ (BadSplit.badStarFree_T hq)
    (fun z hz hf ↦ BadSplit.badStar_split_T hq p hN _ (hflag z hz hf)) hfresh hpt

/-- **At a fixed point** the point's part is `CoinsUniform`'s too: `badProb ≤ 10 / 2^128 + 18 / 2^192 + 2 εfs`
(`W`). -/
theorem badProb_split_W_fixed {Γ : TGame wLayout} (bad : (Fin wLayout.dv → E) → Γ.DS → Γ.DQ → Prop)
    [SampleableType (Fin wLayout.maskDim → K)] {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (D : Fin wLayout.dataDim → K)
    (p : Fin wLayout.dv → E) (A : Layout.OpeningDistinguisher) (hN : N2W p)
    (coinsOf : Bool × Γ.FState → OpenCoins wLayout.n 1 nq) {εfs : ℝ≥0∞}
    (hflag : ∀ z ∈ support (Γ.flagExp bad D p A), TGame.Flagged _ z.2 → BadProb.BadStar wLayout p (coinsOf z))
    (hfresh : Γ.CoinsUniform bad D p A coinsOf εfs) :
    Γ.badProb bad D p A ≤ 10 / 2 ^ 128 + εfs + (18 / 2 ^ 192 + εfs) :=
  badProb_split_W bad hq D p A hN coinsOf hflag hfresh ((hfresh _).trans
    (add_le_add (ENNReal.div_le_of_le_mul (BadSplit.pointBad_share _)) le_rfl))

/-- **At a fixed point**, `T`: `badProb ≤ 10 / 2^128 + 18 / 2^192 + 2 εfs`. -/
theorem badProb_split_T_fixed {Γ : TGame tLayout} (bad : (Fin tLayout.dv → E) → Γ.DS → Γ.DQ → Prop)
    [SampleableType (Fin tLayout.maskDim → K)] {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (D : Fin tLayout.dataDim → K)
    (p : Fin tLayout.dv → E) (A : Layout.OpeningDistinguisher) (hN : N2T p)
    (coinsOf : Bool × Γ.FState → OpenCoins tLayout.n 1 nq) {εfs : ℝ≥0∞}
    (hflag : ∀ z ∈ support (Γ.flagExp bad D p A), TGame.Flagged _ z.2 → BadProb.BadStar tLayout p (coinsOf z))
    (hfresh : Γ.CoinsUniform bad D p A coinsOf εfs) :
    Γ.badProb bad D p A ≤ 10 / 2 ^ 128 + εfs + (18 / 2 ^ 192 + εfs) :=
  badProb_split_T bad hq D p A hN coinsOf hflag hfresh ((hfresh _).trans
    (add_le_add (ENNReal.div_le_of_le_mul (BadSplit.pointBad_share _)) le_rfl))

end

/-- info: 'V5zCore.PlainZkTable.badProb_split_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badProb_split_W

/-- info: 'V5zCore.PlainZkTable.badProb_split_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badProb_split_T

/-- info: 'V5zCore.PlainZkTable.badProb_split_W_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badProb_split_W_fixed

/-- info: 'V5zCore.PlainZkTable.badProb_split_T_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms badProb_split_T_fixed

end V5zCore.PlainZkTable
