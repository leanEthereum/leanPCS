-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E; `docs/ZK_PLAIN_WHIR.md` §3, §9.3).
import MaskBad.Bound
import V5zCore.Hiding

/-!
# `W`'s and `T`'s bad sets: the conditions, their consequences, the proved bounds, `BadBound`

* **The shapes.** Deployed, one out-of-domain point (`pcs_claim`): `wShape1` (`W`, `haLayout 26`, `d = 20`): lane
  bit `i` is coordinate `20 + i`; (N4)'s `U` on the in-lane bits `0–7` (`r = 8`, `2^8 > |Q| + 1` for `|Q| ≤ 254`),
  `V`'s separating bits `8, 9` (`3m − 1 = 2`), `z ≠ 1` at the bits `10–19` (`19` is `h`: the factor `1 + z^h`; the
  others: `V` zero there). `tShape1` (`T`, `kerLayout`, `d = 22`): lane bit `i` is coordinate `22 + i`, the same
  bits (all inside `M`'s sparse support `x'' < 2^11`). For two points (the EIP draft): `wShape2`, `tShape2`, `V`'s
  separating bits `8–12`, `z ≠ 1` at `13–19`; for `T` this needs the support `x'' < 2^13` (`mask.rs`'s `2^(r+5)`),
  which the deployed `kerLayout` does not have. `T`'s own conditions: `⟨e_{z_k}, κ⟩ ≠ 0` (`kappaPair` of the limb
  coordinates `20`, `21`) and (K2') (a nonzero polynomial of degree `≤ 3` in `α_1`, here any such `k2`; at the
  partner constants it is `c α_1³`, so `α_1 ∉ K` already gives it).
* **The consequences** (`Good.n1`, `Good.n3`, `Good.n5`, `Good.n4hi`, `Good.groups`, `Good.line_P`, `Good.line_z`):
  the rank conditions of Lemmas 3 and 6 in Lemma 4's forms, for WP-C and WP-D.
* **The bounds** (`card_not_goodW`, `card_not_goodT`, any shape): deployed (`m = 1`), `W`'s numerator
  `8 · 2^64 + 2^24 + 54` and `T`'s `8 · 2^64 + 2^26 + 58`, each `≤ 9 · 2^64`, so each share `≤ 9 / 2^128`
  (`≈ 2^-124.8`); at `m = 2`, `16 · 2^64 + 2^25 + 114` and `16 · 2^64 + 2^27 + 119`, each share `≤ 17 / 2^128`.
* **`BadBound`** (`wLayout_badBound`, `tLayout_badBound`; `₂` for `m ≤ 2`): `V5zCore`'s statement, given that the
  conditions make the construction work (WP-C's and WP-D's lemmas, the hypothesis `hC`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MaskBad

open Finset V5zCore ZkAlg LeanVM.Parameters
open scoped ENNReal

noncomputable section

/-! ## The shapes -/

/-- **`W`'s deployed shape** (`haLayout 26`, one out-of-domain point): `U` on bits `0–7`, `V`'s separating bits
`8, 9` (`3m − 1 = 2`), `z ≠ 1` at `10–19` (`19` is `h`). -/
def wShape1 : Shape 26 where
  lane i := ⟨20 + i.val, by omega⟩
  r := 8
  lo := Fin.castLEEmb (by norm_num)
  hi := univ.filter fun b : Fin 26 ↦ 8 ≤ b.val ∧ b.val < 10
  one := univ.filter fun b : Fin 26 ↦ 10 ≤ b.val ∧ b.val < 20

/-- **`T`'s deployed shape** (`kerLayout`, one out-of-domain point; `M`'s sparse support `x'' < 2^11` holds `U` and
`V` on bits `0–9`): `z ≠ 1` at `10–19`. -/
def tShape1 : Shape 28 where
  lane i := ⟨22 + i.val, by omega⟩
  r := 8
  lo := Fin.castLEEmb (by norm_num)
  hi := univ.filter fun b : Fin 28 ↦ 8 ≤ b.val ∧ b.val < 10
  one := univ.filter fun b : Fin 28 ↦ 10 ≤ b.val ∧ b.val < 20

/-- **`W`'s shape for two out-of-domain points**: `V`'s separating bits `8–12` (`3m − 1 = 5`), `z ≠ 1` at `13–19`. -/
def wShape2 : Shape 26 where
  lane i := ⟨20 + i.val, by omega⟩
  r := 8
  lo := Fin.castLEEmb (by norm_num)
  hi := univ.filter fun b : Fin 26 ↦ 8 ≤ b.val ∧ b.val < 13
  one := univ.filter fun b : Fin 26 ↦ 13 ≤ b.val ∧ b.val < 20

/-- **`T`'s shape for two out-of-domain points**: as `wShape2`. It needs `M`'s sparse support at `x'' < 2^13`
(`2^(r+5)`, as `mask.rs`), not the deployed `2^11`. -/
def tShape2 : Shape 28 where
  lane i := ⟨22 + i.val, by omega⟩
  r := 8
  lo := Fin.castLEEmb (by norm_num)
  hi := univ.filter fun b : Fin 28 ↦ 8 ≤ b.val ∧ b.val < 13
  one := univ.filter fun b : Fin 28 ↦ 13 ≤ b.val ∧ b.val < 20

theorem wShape1_hi_card : wShape1.hi.card = 2 := by decide
theorem wShape1_one_card : wShape1.one.card = 10 := by decide
theorem tShape1_hi_card : tShape1.hi.card = 2 := by decide
theorem tShape1_one_card : tShape1.one.card = 10 := by decide
theorem wShape2_hi_card : wShape2.hi.card = 5 := by decide
theorem wShape2_one_card : wShape2.one.card = 7 := by decide
theorem tShape2_hi_card : tShape2.hi.card = 5 := by decide
theorem tShape2_one_card : tShape2.one.card = 7 := by decide

/-- **`⟨e_z, κ⟩`** for `T`'s limb coordinates `(x, y) = (z_20, z_21)`: `κ = 1` on the slots `(0,0), (0,1), (1,1)`. -/
def kappaPair (x y : E) : E := (1 - x) * (1 - y) + (1 - x) * y + x * y

theorem kappaPair_eq_cubeEq (x y : E) :
    kappaPair x y = cubeEq ![x, y] ![false, false] + cubeEq ![x, y] ![false, true] +
      cubeEq ![x, y] ![true, true] := by
  simp [kappaPair, cubeEq, Fin.prod_univ_two]

theorem kappaPair_eq (x y : E) : kappaPair x y = 1 + x * (y - 1) := by unfold kappaPair; ring

/-! ## The conditions -/

section Conds

variable {m nq : ℕ}

/-- **`W`'s conditions** at the claim's data point `p`, `U` from mumbai's low digits `Wlo` and leaf points `ys`. -/
def GoodW (S : Shape 26) (Wlo : Fin S.r → K → K) (ys : Fin (2 ^ 21) → K) (p : Fin wLayout.dv → E)
    (c : OpenCoins wLayout.n m nq) : Prop :=
  Good (m := m) (nq := nq) S (Uof Wlo ys) (fun i ↦ wLayout.point p (S.lane i)) c

/-- **`T`'s conditions**: the shape's, `⟨e_{z_k}, κ⟩ ≠ 0` and (K2'). -/
def GoodT (S : Shape 28) (Wlo : Fin S.r → K → K) (ys : Fin (2 ^ 23) → K) (k2 : Polynomial E)
    (p : Fin tLayout.dv → E) (c : OpenCoins 28 m nq) : Prop :=
  Good (m := m) (nq := nq) S (Uof Wlo ys) (fun i ↦ tLayout.point p (S.lane i)) c ∧
    (∀ k, kappaPair (c.z k 20) (c.z k 21) ≠ 0) ∧ k2.eval (c.α 0) ≠ 0

end Conds

/-! ## The consequences: Lemma 4's forms of (N1), (N3)–(N5) -/

section Conseq

variable {n m nq : ℕ} {S : Shape n} {U : (Fin nq → Fin (2 ^ (n - 5))) → Option (Fin (2 ^ (n - 5))) →
  (Fin S.r → Bool) → K} {P : Fin 6 → E} {c : OpenCoins n m nq}

theorem not_conj_ne {x y : E} (h : ¬ Conj K x y) : x ≠ y := fun he ↦ h ⟨0, by simpa using he⟩

/-- The claim's lines have two points: `α_i ≠ P_i`. -/
theorem Good.line_P (hc : Good S U P c) (i : Fin 6) : c.α i ≠ P i := not_conj_ne (hc.alpha_P i)

/-- The out-of-domain points' lines have two points: `α_i ≠ z_k`'s lane coordinate `i`. -/
theorem Good.line_z (hc : Good S U P c) (k : Fin m) (i : Fin 6) : c.α i ≠ c.z k (S.lane i) :=
  not_conj_ne (hc.alpha_z k i)

/-- **(N1)**: `V ↦ V(α_B)` maps `K^32` onto `E` (the weights `eq(α_B, ·)` span `E` over `K`). -/
theorem Good.n1 (hc : Good S U P c) :
    Function.Surjective (fun V : (Fin 5 → Bool) → K ↦ mleK V (fun b ↦ c.α b.succ)) :=
  mleK_surjective_of_two _ (show (0 : Fin 5) ≠ 1 by decide) (hc.alpha_notK _) (hc.alpha_notK _)

/-- **(N3)**: `R'_0 … R'_4, α_B, φ(α_B), φ²(α_B)` have independent `eq` vectors. -/
theorem Good.n3 (hc : Good S U P c) :
    LinearIndependent E (fun i ↦ cubeEq (linePts K (fun b : Fin 5 ↦ P b.succ) (fun b ↦ c.α b.succ) i)) :=
  linearIndependent_linePts (by norm_num) _ _ (fun b ↦ hc.alpha_notK _) (fun b ↦ hc.alpha_P _)

/-- **(N5)**: for each out-of-domain point, `R^z_0 … R^z_5, α, φ(α), φ²(α)` have independent `eq` vectors. -/
theorem Good.n5 (hc : Good S U P c) (k : Fin m) :
    LinearIndependent E (fun i ↦ cubeEq (linePts K (fun b : Fin 6 ↦ c.z k (S.lane b)) c.α i)) :=
  linearIndependent_linePts (by norm_num) _ _ hc.alpha_notK (fun b ↦ hc.alpha_z k b)

/-- **(N4)'s high bits**: for any choice `hi` of `V`'s bits among which `3m − 1` are separating, the `3m`
conjugates of the out-of-domain points' high parts are separated (so `V ↦ (V(z_{k,hi}))_k` is onto `E^m`,
`ZkAlg.exists_GQ_values_of_separated`). -/
theorem Good.n4hi (hc : Good S U P c) {s : ℕ} (hi : Fin s → Fin n) (C : Finset (Fin s))
    (hC : 3 * m ≤ C.card + 1) (hCS : ∀ b ∈ C, hi b ∈ S.hi) :
    Separated (fun q : Fin m × Fin 3 ↦ fun b ↦ (frob K E)^[q.2] (c.z q.1 (hi b))) :=
  separated_conjPts (fun k b ↦ c.z k (hi b)) C (by rw [Fintype.card_fin]; exact hC)
    (fun b hb k ↦ hc.hi_notK k _ (hCS b hb)) (fun b hb k k' hk ↦ hc.hi_dist k k' hk _ (hCS b hb))

theorem one_inK : InK K (1 : E) := ⟨1, map_one _⟩

/-- **Lemma 6's dense groups** `0–3`: `eq(α_{2..6}, g)`, `g < 4`, span `E` over `K`. -/
theorem Good.groups (hc : Good S U P c) :
    Function.Surjective (fun V : (Fin 2 → Bool) → K ↦
      ∑ x, algebraMap K E (V x) * cubeEq (Fin.append ![c.α 1, c.α 2] ![c.α 3, c.α 4, c.α 5])
        (Fin.append x (fun _ ↦ false))) :=
  groups_span _ _ (fun b ↦ by fin_cases b <;> exact hc.alpha_notK _)
    (fun b ↦ by
      fin_cases b
      · intro h; exact hc.alpha_notK 3 (by simp at h; rw [h]; exact one_inK)
      · intro h; exact hc.alpha_notK 4 (by simp at h; rw [h]; exact one_inK)
      · intro h; exact hc.alpha_notK 5 (by simp at h; rw [h]; exact one_inK))

end Conseq

/-! ## The counts -/

section Counts

open scoped Classical

variable {m nq : ℕ}

theorem card_K : Fintype.card K = 2 ^ 64 := BF64.card_bf64

/-- **`W`'s bad share**: `#{¬ GoodW} · |E| ≤ badA wShape m · |coins|`, given `|Q| + 1 < 2^8`. -/
theorem card_not_goodW (S : Shape 26) (hq : nq + 1 < 2 ^ S.r) (Wlo : Fin S.r → K → K) (ys : Fin (2 ^ 21) → K)
    (p : Fin wLayout.dv → E) :
    (univ.filter fun c : OpenCoins wLayout.n m nq ↦ ¬ GoodW S Wlo ys p c).card * Fintype.card E ≤
      badA S m * Fintype.card (OpenCoins wLayout.n m nq) :=
  card_not_good S (Uof Wlo ys) (fun Q o ↦ Uof_ne_zero hq Wlo ys Q o) _

/-- **`T`'s bad share**: `#{¬ GoodT} · |E| ≤ (badA tShape m + m + 3) · |coins|`. -/
theorem card_not_goodT (S : Shape 28) (hq : nq + 1 < 2 ^ S.r) (Wlo : Fin S.r → K → K) (ys : Fin (2 ^ 23) → K)
    (k2 : Polynomial E) (hk2 : k2 ≠ 0) (hdeg : k2.natDegree ≤ 3) (p : Fin tLayout.dv → E) :
    (univ.filter fun c : OpenCoins 28 m nq ↦ ¬ GoodT S Wlo ys k2 p c).card * Fintype.card E ≤
      (badA S m + (m + 3)) * Fintype.card (OpenCoins 28 m nq) := by
  refine card_filter_mul_le_of_imp' (iT := by infer_instance) (T := fun c ↦ ¬ Good (m := m) (nq := nq) S
      (Uof Wlo ys) (fun i ↦ tLayout.point p (S.lane i)) c ∨
      (∃ k ∈ (univ : Finset (Fin m)), kappaPair (c.z k 20) (c.z k 21) = 0) ∨ k2.eval (c.α 0) = 0)
    (fun c hc ↦ by
      simp only [GoodT, not_and_or, not_forall, not_not, mem_univ, true_and] at hc ⊢
      exact hc) ?_
  refine card_filter_or_mul_le _ _ _ _ _
    (card_filter_mul_le_of_imp' (fun c h ↦ h)
      (card_not_good S (Uof Wlo ys) (fun Q o ↦ Uof_ne_zero hq Wlo ys Q o) _))
    (card_filter_or_mul_le _ _ _ _ _ ?_ ?_)
  · have := card_filter_exists_mul_le (univ : Finset (Fin m))
      (fun (k : Fin m) (c : OpenCoins 28 m nq) ↦ kappaPair (c.z k 20) (c.z k 21) = 0)
      (Fintype.card E) (fun _ ↦ 1) fun k _ ↦ card_coins_update (zIdx k 20) _ _ fun f q ↦ by
        refine (card_filter_le_of_imp (T := fun y ↦ 1 + y * (f (zIdx k 21) - 1) = 0) fun y hy ↦ ?_).trans
          ((card_affine_zero_le _ _).trans (by simp))
        rw [coinsEquiv_symm_z, coinsEquiv_symm_z] at hy
        dsimp only at hy
        rw [Function.update_self, Function.update_of_ne (by simp), kappaPair_eq] at hy
        exact hy
    exact card_filter_mul_le_of_imp' (fun ω h ↦ h) (this.trans_eq (by
      simp only [sum_const_card, card_univ, Fintype.card_fin, mul_one]))
  · refine card_coins_update (αIdx 0) _ 3 fun f q ↦ ?_
    refine (card_filter_le_of_imp (T := fun y ↦ k2.eval y = 0) fun y hy ↦ ?_).trans
      ((card_root_le k2 hk2).trans hdeg)
    rw [coinsEquiv_symm_α] at hy
    dsimp only at hy
    rwa [Function.update_self] at hy

/-- **`W`'s numerator, deployed** (`m = 1`): `8 · 2^64 + 2^24 + 54 ≤ 9 · 2^64`. -/
theorem badA_wShape1_le (hm : m ≤ 1) : badA wShape1 m ≤ 9 * 2 ^ 64 := by
  unfold badA
  rw [wShape1_hi_card, wShape1_one_card, card_K]
  show _ + _ + _ + _ + _ + (2 ^ (26 - 5) + 1) * m * 8 ≤ _
  interval_cases m <;> norm_num

theorem badA_wShape1 : badA wShape1 1 ≤ 9 * 2 ^ 64 := badA_wShape1_le le_rfl

/-- **`T`'s numerator, deployed** (`m = 1`): `8 · 2^64 + 2^26 + 58 ≤ 9 · 2^64`. -/
theorem badAT_tShape1_le (hm : m ≤ 1) : badA tShape1 m + (m + 3) ≤ 9 * 2 ^ 64 := by
  unfold badA
  rw [tShape1_hi_card, tShape1_one_card, card_K]
  show _ + _ + _ + _ + _ + (2 ^ (28 - 5) + 1) * m * 8 + _ ≤ _
  interval_cases m <;> norm_num

theorem badAT_tShape1 : badA tShape1 1 + (1 + 3) ≤ 9 * 2 ^ 64 := badAT_tShape1_le le_rfl

/-- `W`'s numerator at `m ≤ 2`: `16 · 2^64 + 2^25 + 114 ≤ 17 · 2^64` at `m = 2`. -/
theorem badA_wShape2 (hm : m ≤ 2) : badA wShape2 m ≤ 17 * 2 ^ 64 := by
  unfold badA
  rw [wShape2_hi_card, wShape2_one_card, card_K]
  show _ + _ + _ + _ + _ + (2 ^ (26 - 5) + 1) * m * 8 ≤ _
  interval_cases m <;> norm_num

/-- `T`'s numerator at `m ≤ 2`: `16 · 2^64 + 2^27 + 119 ≤ 17 · 2^64` at `m = 2`. -/
theorem badAT_tShape2 (hm : m ≤ 2) : badA tShape2 m + (m + 3) ≤ 17 * 2 ^ 64 := by
  unfold badA
  rw [tShape2_hi_card, tShape2_one_card, card_K]
  show _ + _ + _ + _ + _ + (2 ^ (28 - 5) + 1) * m * 8 + _ ≤ _
  interval_cases m <;> norm_num

end Counts

/-! ## `BadBound` -/

/-- From the multiplicative count to a share: `a · e ≤ A · Ω` gives `a ≤ (A / e) · Ω` in `ℝ≥0∞`. -/
theorem le_div_mul_of_mul_le {a A e Ω : ℕ} (he : e ≠ 0) (h : a * e ≤ A * Ω) :
    (a : ℝ≥0∞) ≤ (A / e) * Ω := by
  rw [← ENNReal.mul_div_right_comm]
  refine (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast he)) (Or.inl (ENNReal.natCast_ne_top e))).2 ?_
  exact_mod_cast h

/-- `A / 2^192 ≤ a / 2^128` for `A ≤ a · 2^64`. -/
theorem share_le {A a : ℕ} (hA : A ≤ a * 2 ^ 64) : (A : ℝ≥0∞) / (2 ^ 192 : ℕ) ≤ a / 2 ^ 128 := by
  refine ENNReal.div_le_of_le_mul ?_
  have h2 : ((2 ^ 192 : ℕ) : ℝ≥0∞) = 2 ^ 128 * 2 ^ 64 := by push_cast; ring
  rw [h2, ← mul_assoc, ENNReal.div_mul_cancel (by positivity) (by simp)]
  exact_mod_cast hA

/-- **`BadBound` from a count**: if the conditions `G` make the construction and (V5)'s construction work, and
`#{¬ G} · |E| ≤ A · |coins|`, then `L.BadBound m nq p (A / |E|)`. -/
theorem badBound_of_count (L : Layout) {m nq : ℕ} (p : Fin L.dv → E) (G : OpenCoins L.n m nq → Prop)
    (hG : ∀ c, G c → L.Cancels c p ∧ ∀ π : Fin (2 ^ (L.n - 5)), (∀ j, c.Q j ≠ π) → L.BlockFree c p π)
    (A : ℕ) (hA : (open scoped Classical in (univ.filter fun c ↦ ¬ G c).card) * Fintype.card E ≤
      A * Fintype.card (OpenCoins L.n m nq)) :
    L.BadBound m nq p (A / Fintype.card E) := by
  classical
  unfold Layout.BadBound
  refine le_trans ?_ (le_div_mul_of_mul_le (by rw [LeanVM.Protocol.card_E]; positivity) hA)
  exact_mod_cast card_le_card fun c hc ↦ by
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact fun hg ↦ hc (hG c hg)

theorem BadBound.mono {L : Layout} {m nq : ℕ} {p : Fin L.dv → E} {ε ε' : ℝ≥0∞} (h : L.BadBound m nq p ε)
    (hε : ε ≤ ε') : L.BadBound m nq p ε' :=
  h.trans (by gcongr)

/-- **`W`'s `BadBound`, deployed** (one out-of-domain point, `|Q| ≤ 254`): `9 / 2^128` (`≈ 2^-124.8`), given that
`W`'s conditions make Lemma 3's construction and (V5)'s work (WP-C). -/
theorem wLayout_badBound {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (Wlo : Fin 8 → K → K) (ys : Fin (2 ^ 21) → K)
    (p : Fin wLayout.dv → E)
    (hC : ∀ c : OpenCoins wLayout.n 1 nq, GoodW wShape1 Wlo ys p c →
      wLayout.Cancels c p ∧ ∀ π : Fin (2 ^ (wLayout.n - 5)), (∀ j, c.Q j ≠ π) → wLayout.BlockFree c p π) :
    wLayout.BadBound 1 nq p (9 / 2 ^ 128) := by
  refine BadBound.mono (badBound_of_count wLayout p _ hC _ (card_not_goodW wShape1 hq Wlo ys p)) ?_
  rw [LeanVM.Protocol.card_E]
  exact share_le badA_wShape1

/-- **`T`'s `BadBound`, deployed** (one out-of-domain point, `|Q| ≤ 254`, `M`'s support as `kerLayout`'s):
`9 / 2^128`, given that `T`'s conditions make Lemma 6's construction and (V5)'s work (WP-D). -/
theorem tLayout_badBound {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (Wlo : Fin 8 → K → K) (ys : Fin (2 ^ 23) → K)
    (k2 : Polynomial E) (hk2 : k2 ≠ 0) (hdeg : k2.natDegree ≤ 3) (p : Fin tLayout.dv → E)
    (hC : ∀ c : OpenCoins tLayout.n 1 nq, GoodT tShape1 Wlo ys k2 p c →
      tLayout.Cancels c p ∧ ∀ π : Fin (2 ^ (tLayout.n - 5)), (∀ j, c.Q j ≠ π) → tLayout.BlockFree c p π) :
    tLayout.BadBound 1 nq p (9 / 2 ^ 128) := by
  refine BadBound.mono (badBound_of_count tLayout p _ hC _
    (card_not_goodT tShape1 hq Wlo ys k2 hk2 hdeg p)) ?_
  rw [LeanVM.Protocol.card_E]
  exact share_le badAT_tShape1

/-- **`W`'s `BadBound` at `m ≤ 2`** (the EIP draft's two out-of-domain points): `17 / 2^128`. -/
theorem wLayout_badBound₂ {m nq : ℕ} (hm : m ≤ 2) (hq : nq + 1 < 2 ^ 8) (Wlo : Fin 8 → K → K)
    (ys : Fin (2 ^ 21) → K) (p : Fin wLayout.dv → E)
    (hC : ∀ c : OpenCoins wLayout.n m nq, GoodW wShape2 Wlo ys p c →
      wLayout.Cancels c p ∧ ∀ π : Fin (2 ^ (wLayout.n - 5)), (∀ j, c.Q j ≠ π) → wLayout.BlockFree c p π) :
    wLayout.BadBound m nq p (17 / 2 ^ 128) := by
  refine BadBound.mono (badBound_of_count wLayout p _ hC _ (card_not_goodW wShape2 hq Wlo ys p)) ?_
  rw [LeanVM.Protocol.card_E]
  exact share_le (badA_wShape2 hm)

/-- **`T`'s `BadBound` at `m ≤ 2`**: `17 / 2^128`, for a mask space whose sparse support reaches `x'' < 2^13`
(`tShape2`; the deployed `kerLayout` stops at `2^11`, enough for `m = 1` only). -/
theorem tLayout_badBound₂ {m nq : ℕ} (hm : m ≤ 2) (hq : nq + 1 < 2 ^ 8) (Wlo : Fin 8 → K → K)
    (ys : Fin (2 ^ 23) → K) (k2 : Polynomial E) (hk2 : k2 ≠ 0) (hdeg : k2.natDegree ≤ 3) (p : Fin tLayout.dv → E)
    (hC : ∀ c : OpenCoins tLayout.n m nq, GoodT tShape2 Wlo ys k2 p c →
      tLayout.Cancels c p ∧ ∀ π : Fin (2 ^ (tLayout.n - 5)), (∀ j, c.Q j ≠ π) → tLayout.BlockFree c p π) :
    tLayout.BadBound m nq p (17 / 2 ^ 128) := by
  refine BadBound.mono (badBound_of_count tLayout p _ hC _
    (card_not_goodT tShape2 hq Wlo ys k2 hk2 hdeg p)) ?_
  rw [LeanVM.Protocol.card_E]
  exact share_le (badAT_tShape2 hm)

end

end MaskBad
