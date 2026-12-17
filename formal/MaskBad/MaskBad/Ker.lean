-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E with WP-D's `MaskKer`; `docs/ZK_PLAIN_WHIR.md` §9.3–9.4).
import MaskBad.Layouts
import MaskKer.Lemma6
import MaskHA.Interp

/-!
# `T`'s `BadBound` with WP-D's conditions: `GoodT → KConds`, so Lemma 6 holds off `9 / 2^128`

WP-D (`MaskKer`) proves `KCondsAt c p → tLayout.Cancels c p` and `KCondsBlock c p π → tLayout.BlockFree c p π`.
Here the coordinate conditions of the deployed shape (`GoodT tShape1`, one out-of-domain point) give `KConds`:

* `n1` (three `a = 1` lanes of the groups `0–3` with `K`-independent weights): `Good.groups` and `α_0 ≠ 0`, then
  three independent ones among the four spanning weights (`exists_three_independent`);
* `n3`, `n5`: `Good.n3`, `Good.n5` reindexed (`n3Pt`, `n5Pt` are `linePts`);
* `n4` (**(N4) with `U ⊗ V ⊗ 0`**): `U = Uof` on the bits `0–7` (in `G_Q` for the queries and the extra leaf, and
  `U(z_lo) ≠ 0`), `V` on the bits `8, 9` from the separated conjugates (`ZkAlg.exists_GQ_values_of_separated`),
  and the indicator of `0` on the bits `10–19` (`z_b ≠ 1` there), so `G` lies below `2^10 ⊂ 2^11` (`lowSupp`);
* `k2` (`α_0 ∉ K`), `ez` (`kappaPair`), `lineP`, `lineZ` (`Good.line_P`, `Good.line_z`);
* `interp` holds outright (`interp_of_le`: WP-C's Lagrange interpolation in the novel basis at `11` bits);
* `n2` (the claim point's own condition) is the one hypothesis of `tLayout_badBound_deployed`: (N2) holds at v5z's
  points off `s ∈ K` (`MaskBad.ClaimPoints`).

**`tLayout_badBound_deployed`**: `tLayout.BadBound 1 nq p (9 / 2^128)` for `|Q| ≤ 254`, under (N2) at `p`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MaskBad

open Finset V5zCore V5zCore.MaskKer ZkAlg LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir
open scoped ENNReal

noncomputable section

/-! ## mumbai's digits and leaf points -/

/-- `Ŵ_0 … Ŵ_7` (the low bits of (N4)'s `U`). -/
def wLo : Fin 8 → K → K := fun b y ↦ Wx y ⟨b.val, by omega⟩

/-- `Ŵ_8`, `Ŵ_9` (`V`'s bits). -/
def wHi : Fin 2 → K → K := fun b y ↦ Wx y ⟨8 + b.val, by omega⟩

/-- `Ŵ_10 … Ŵ_19` (fixed to `0`). -/
def wRest : Fin 10 → K → K := fun b y ↦ Wx y ⟨10 + b.val, by omega⟩

/-- The domain point of leaf `π`. -/
def leafPt : Fin (2 ^ 23) → K := fun π ↦ K.ofBits π

theorem wAll : (Fin.append (Fin.append wLo wHi) wRest : Fin 20 → K → K) = fun b y ↦ Wx y b := by
  funext b y
  fin_cases b <;> rfl

theorem pX_split (q : Fin 28 → E) :
    (pX q : Fin (8 + 2 + 10) → E) = Fin.append (Fin.append (fun j : Fin 8 ↦ q ⟨j.val, by omega⟩)
      (fun j : Fin 2 ↦ q ⟨8 + j.val, by omega⟩)) (fun j : Fin 10 ↦ q ⟨10 + j.val, by omega⟩) := by
  funext b
  fin_cases b <;> rfl

theorem laneVal_eq (A : Pos → K) (y : K) : laneVal A y = laneEval (fun b y ↦ Wx y b) A y := rfl

/-! ## (N4): `U ⊗ V ⊗ 0` -/

/-- The indicator of `0`. -/
def zeroInd (s : ℕ) : (Fin s → Bool) → K := fun x ↦ if x = fun _ ↦ false then 1 else 0

theorem mleK_zeroInd {s : ℕ} (q : Fin s → E) : mleK (zeroInd s) q = cubeEq q (fun _ ↦ false) := by
  classical
  unfold mleK mle zeroInd
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp

theorem cubeEq_false_ne_zero {s : ℕ} (q : Fin s → E) (hq : ∀ b, q b ≠ 1) : cubeEq q (fun _ ↦ false) ≠ 0 := by
  unfold cubeEq
  exact Finset.prod_ne_zero_iff.2 fun b _ ↦ by simpa [sub_eq_zero] using (hq b).symm

/-- **(N4) for `T` at one out-of-domain point**: `G = U ⊗ V ⊗ 0` vanishes at the query points (those of
`pts leafPt c.Q o`), lies below `2^11`, and takes any value at `z`'s position. -/
theorem n4_of_good {m nq : ℕ} (hm : m ≤ 1) {c : OpenCoins 28 m nq} {P : Fin 6 → E}
    (hc : Good tShape1 (Uof wLo leafPt) P c) (o : Option (Fin (2 ^ 23))) {nq' : ℕ} (Qy : Fin nq' → K)
    (hQy : ∀ j, Qy j ∈ pts leafPt c.Q o) (e : Fin m → E) :
    ∃ G : Pos → K, lowSupp G ∧ (∀ j, laneVal G (Qy j) = 0) ∧ ∀ k, mleK G (pX (c.z k)) = e k := by
  classical
  have hUQ := Uof_mem wLo leafPt c.Q o
  have hsep := hc.n4hi (hi := fun j : Fin 2 ↦ (⟨8 + j.val, by omega⟩ : Fin 28)) univ
    (by rw [card_univ, Fintype.card_fin]; omega) (fun b _ ↦ by fin_cases b <;> simp [tShape1])
  let zrest : Fin m → Fin 10 → E := fun k j ↦ c.z k ⟨10 + j.val, by omega⟩
  have hrest : ∀ k, cubeEq (zrest k) (fun _ ↦ false) ≠ 0 := fun k ↦
    cubeEq_false_ne_zero _ fun j ↦ hc.one k _ (by simp [tShape1]; omega)
  obtain ⟨G0, hG0, hval⟩ := exists_GQ_values_of_separated wHi hUQ
    (fun k j ↦ c.z k (tShape1.lo j)) (fun k j ↦ c.z k ⟨8 + j.val, by omega⟩) (fun k ↦ hc.lo o k) hsep
    (fun k ↦ e k / cubeEq (zrest k) (fun _ ↦ false))
  have hGQ := tensor_mem_GQ (Whi := wRest) hG0 (zeroInd 10)
  rw [wAll] at hGQ
  refine ⟨tensor G0 (zeroInd 10), fun x hx ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨b, hb, hxb⟩ := hx
    show G0 _ * zeroInd 10 _ = 0
    have : (fun b' : Fin 10 ↦ x (Fin.natAdd (8 + 2) b')) ≠ fun _ ↦ false := by
      intro h
      have := congrFun h ⟨b.val - 10, by omega⟩
      have hb' : (Fin.natAdd (8 + 2) (⟨b.val - 10, by omega⟩ : Fin 10) : Fin 20) = b :=
        Fin.ext (by simp; omega)
      rw [hb'] at this
      rw [hxb] at this
      exact Bool.noConfusion this
    simp only [zeroInd, this, ↓reduceIte, mul_zero]
  · rw [laneVal_eq]
    exact hGQ (Qy j) (hQy j)
  · rw [pX_split, mleK_tensor, mleK_zeroInd]
    have h := hval k
    erw [h]
    exact div_mul_cancel₀ _ (hrest k)

/-! ## (N1): three independent lanes among groups `0–3` -/

/-- **Three `K`-independent vectors among a family that spans `E`** (`[E : K] = 3`). -/
theorem exists_three_independent {ι : Type*} [Fintype ι] (w : ι → E)
    (hw : ∀ e : E, ∃ V : ι → K, ∑ i, algebraMap K E (V i) * w i = e) :
    ∃ x : Fin 3 → ι, LinearIndependent K (fun i ↦ w (x i)) := by
  classical
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent K (Set.range w)
  have htop : Submodule.span K (Set.range w) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun e ↦ ?_
    obtain ⟨V, hV⟩ := hw e
    rw [← hV]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin : b.Finite := hli.setFinite
  have := hfin.fintype
  have hcard : Fintype.card b = 3 := by
    have := finrank_span_set_eq_card hli
    rw [hspan, htop, finrank_top, V5zCore.finrank_KE] at this
    rw [this, Set.toFinset_card]
  let eq3 : Fin 3 ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ i, ∃ x, w x = (eq3 i : E) := fun i ↦ hbs (eq3 i).2
  choose x hx using hmem
  refine ⟨x, ?_⟩
  have : (fun i ↦ w (x i)) = (fun v : b ↦ (v : E)) ∘ eq3 := funext fun i ↦ hx i
  rw [this]
  exact hli.comp eq3 eq3.injective

theorem inK_zero : InK K (0 : E) := ⟨0, map_zero _⟩

theorem n1_of_good {m nq : ℕ} {S : Shape 28} {U : (Fin nq → Fin (2 ^ (28 - 5))) → Option (Fin (2 ^ (28 - 5))) →
    (Fin S.r → Bool) → K} {P : Fin 6 → E} {c : OpenCoins 28 m nq} (hc : Good S U P c) :
    ∃ bl : Fin 3 → (Fin 5 → Bool), (∀ i, bl i 2 = false ∧ bl i 3 = false ∧ bl i 4 = false) ∧
      LinearIndependent K (fun i ↦ cubeEq c.α (Fin.cons true (bl i) : Lane)) := by
  let ext : (Fin 2 → Bool) → (Fin 5 → Bool) := fun x ↦ Fin.append x (fun _ : Fin 3 ↦ false)
  have ha0 : c.α 0 ≠ 0 := fun h ↦ hc.alpha_notK 0 (by rw [h]; exact inK_zero)
  have hpt : (fun b : Fin 5 ↦ c.α b.succ) = Fin.append ![c.α 1, c.α 2] ![c.α 3, c.α 4, c.α 5] := by
    funext b; fin_cases b <;> rfl
  have hw : ∀ e : E, ∃ V : (Fin 2 → Bool) → K,
      ∑ x, algebraMap K E (V x) * cubeEq c.α (Fin.cons true (ext x) : Lane) = e := by
    intro e
    obtain ⟨V, hV⟩ := hc.groups (e / c.α 0)
    refine ⟨V, ?_⟩
    simp only at hV
    simp_rw [cubeEq_cons_true, hpt]
    rw [show (∑ x, algebraMap K E (V x) * (c.α 0 * cubeEq (Fin.append ![c.α 1, c.α 2] ![c.α 3, c.α 4, c.α 5])
        (ext x))) = c.α 0 * ∑ x, algebraMap K E (V x) *
          cubeEq (Fin.append ![c.α 1, c.α 2] ![c.α 3, c.α 4, c.α 5]) (Fin.append x (fun _ ↦ false)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring]
    rw [hV, mul_div_cancel₀ _ ha0]
  obtain ⟨x, hx⟩ := exists_three_independent _ hw
  refine ⟨fun i ↦ ext (x i), fun i ↦ ⟨rfl, rfl, rfl⟩, hx⟩

/-! ## (N3), (N5) reindexed -/

theorem n3_of_good {m nq : ℕ} {S : Shape 28} {U : (Fin nq → Fin (2 ^ (28 - 5))) → Option (Fin (2 ^ (28 - 5))) →
    (Fin S.r → Bool) → K} {P : Fin 6 → E} {c : OpenCoins 28 m nq} (hc : Good S U P c) :
    LinearIndependent E (fun i : Fin 8 ↦ cubeEq (n3Pt c.α P i)) := by
  have h := hc.n3
  let e : Fin 8 → Fin 5 ⊕ Fin 3 := fun i ↦
    if hi : i.val < 5 then .inl ⟨i.val, hi⟩ else .inr ⟨i.val - 5, by omega⟩
  have he : Function.Injective e := by
    intro i j hij
    simp only [e] at hij
    split_ifs at hij with h1 h2 h2 <;> simp at hij <;> exact Fin.ext (by omega)
  have hpt : ∀ i, n3Pt c.α P i = linePts K (fun b : Fin 5 ↦ P b.succ) (fun b ↦ c.α b.succ) (e i) := by
    intro i; funext b; fin_cases i <;> rfl
  simp_rw [hpt]
  exact h.comp e he

theorem n5_of_good {m nq : ℕ} {S : Shape 28} {U : (Fin nq → Fin (2 ^ (28 - 5))) → Option (Fin (2 ^ (28 - 5))) →
    (Fin S.r → Bool) → K} {P : Fin 6 → E} {c : OpenCoins 28 m nq} (hc : Good S U P c) (k : Fin m) :
    LinearIndependent E (fun i : Fin 9 ↦ cubeEq (n5Pt c.α (fun b ↦ c.z k (S.lane b)) i)) := by
  have h := hc.n5 k
  let e : Fin 9 → Fin 6 ⊕ Fin 3 := fun i ↦
    if hi : i.val < 6 then .inl ⟨i.val, hi⟩ else .inr ⟨i.val - 6, by omega⟩
  have he : Function.Injective e := by
    intro i j hij
    simp only [e] at hij
    split_ifs at hij with h1 h2 h2 <;> simp at hij <;> exact Fin.ext (by omega)
  have hpt : ∀ i, n5Pt c.α (fun b ↦ c.z k (S.lane b)) i =
      linePts K (fun b : Fin 6 ↦ c.z k (S.lane b)) c.α (e i) := by
    intro i; funext b; fin_cases i <;> rfl
  simp_rw [hpt]
  exact h.comp e he

/-! ## `KConds` -/

theorem eκ_pF (q : Fin 28 → E) : eκ (pF q) = kappaPair (q 20) (q 21) := by
  have : pF q = ![q 20, q 21] := by funext b; fin_cases b <;> rfl
  rw [this, eκ_pair]; rfl

/-- `interp` for every list of at most `N` query points. -/
def Interp (N : ℕ) : Prop :=
  ∀ N' ≤ N, ∀ (Qy : Fin N' → K) (v : K → K), ∃ A : Pos → K, lowSupp A ∧ ∀ j, laneVal A (Qy j) = v (Qy j)

theorem wx_split11 (y : K) : (fun b : Fin (11 + 9) ↦ Wx y b) =
    Fin.append (fun b : Fin 11 ↦ MaskHA.Wlo 11 b y) (fun b : Fin 9 ↦ Wx y ⟨11 + b.val, by omega⟩) := by
  funext b
  fin_cases b <;> rfl

theorem novel_zeroInd {s : ℕ} (Wd : Fin s → K) : ZkAlg.novel Wd (zeroInd s) = 1 := by
  classical
  unfold ZkAlg.novel zeroInd
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun x _ hx ↦ by simp [hx]) (by simp)]
  simp [prodW]

/-- **`interp` holds outright** for at most `2^11` query points (WP-C's `interp_of_card` at `11` bits, extended by
`0` on the bits `11–19`). -/
theorem interp_of_le {N : ℕ} (hN : N ≤ 2 ^ 11) : Interp N := by
  classical
  intro N' hN' Qy v
  obtain ⟨A', hA'⟩ := MaskHA.interp_of_card (e := 11) (by norm_num) (Finset.univ.image Qy)
    ((Finset.card_image_le.trans (by simp)).trans (hN'.trans hN)) (Set.range Qy)
    (fun y ⟨j, hj⟩ ↦ by rw [← hj]; simp) v
  refine ⟨tensor A' (zeroInd 9), fun x hx ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨b, hb, hxb⟩ := hx
    show A' _ * zeroInd 9 _ = 0
    have : (fun b' : Fin 9 ↦ x (Fin.natAdd 11 b')) ≠ fun _ ↦ false := by
      intro h
      have := congrFun h ⟨b.val - 11, by omega⟩
      have hb' : (Fin.natAdd 11 (⟨b.val - 11, by omega⟩ : Fin 9) : Fin 20) = b := Fin.ext (by simp; omega)
      rw [hb', hxb] at this
      exact Bool.noConfusion this
    simp only [zeroInd, this, ↓reduceIte, mul_zero]
  · rw [laneVal_eq]
    show ZkAlg.novel (fun b : Fin (11 + 9) ↦ Wx (Qy j) b) (tensor A' (zeroInd 9)) = _
    rw [wx_split11, novel_tensor, novel_zeroInd, mul_one]
    exact hA' (Qy j) ⟨j, rfl⟩

/-- (N2) at the claim point. -/
def N2At (p : Fin 25 → E) : Prop := ∀ e : E, ∃ H : Pos → K, lowSupp H ∧ mleK H (pX (kerPoint p)) = e

/-- **`T`'s coordinate conditions give WP-D's `KConds`** at query points drawn from `pts leafPt c.Q o`. -/
theorem kConds_of_goodT {m nq : ℕ} (hm : m ≤ 1) {p : Fin 25 → E} {c : OpenCoins 28 m nq}
    (hc : GoodT tShape1 wLo leafPt Polynomial.X p c) (hN2 : N2At p) {N : ℕ} (hI : Interp N)
    (o : Option (Fin (2 ^ 23))) {nq' : ℕ} (hnq : nq' ≤ N) (Qy : Fin nq' → K)
    (hQy : ∀ j, Qy j ∈ pts leafPt c.Q o) : KConds c.α (kerPoint p) c.z Qy := by
  obtain ⟨hg, hk, -⟩ := hc
  exact {
    n1 := n1_of_good hg
    n2 := hN2
    n3 := n3_of_good hg
    n4 := n4_of_good hm hg o Qy hQy
    n5 := fun k ↦ n5_of_good hg k
    interp := hI nq' hnq Qy
    k2 := fun h ↦ hg.alpha_notK 0 (by rw [h]; exact inK_zero)
    ez := fun k ↦ by rw [eκ_pF]; exact hk k
    lineP := fun b ↦ hg.line_P b
    lineZ := fun k b ↦ hg.line_z k b }

theorem ofBits_mem_pts {nq : ℕ} (Q : Fin nq → Fin (2 ^ 23)) (o : Option (Fin (2 ^ 23))) (j : Fin nq) :
    K.ofBits (Q j) ∈ pts leafPt Q o := by
  classical
  unfold pts
  exact mem_union_left _ (mem_image.2 ⟨j, mem_univ _, rfl⟩)

/-- **`T`'s `BadBound`, deployed, with WP-D's Lemma 6**: one out-of-domain point, `|Q| ≤ 254`, the claim point
meeting (N2): off `9 / 2^128` of the coins, Lemma 6's construction and (V5)'s hold. -/
theorem tLayout_badBound_deployed {nq : ℕ} (hq : nq + 1 < 2 ^ 8) (p : Fin 25 → E) (hN2 : N2At p) :
    tLayout.BadBound 1 nq p (9 / 2 ^ 128) := by
  have hI : Interp (nq + 1) := interp_of_le (by omega)
  refine tLayout_badBound hq wLo leafPt Polynomial.X Polynomial.X_ne_zero
    (by rw [Polynomial.natDegree_X]; norm_num) p fun c hc ↦ ⟨?_, fun π hπ ↦ ?_⟩
  · exact cancels c p (kConds_of_goodT le_rfl hc hN2 hI none (Nat.le_succ nq) _
      fun j ↦ ofBits_mem_pts c.Q none j)
  · refine blockFree c p π (kConds_of_goodT le_rfl hc hN2 hI (some π) le_rfl _ fun j ↦ ?_) π.isLt
      fun j h ↦ hπ j (Fin.ext h)
    classical
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [Fin.snoc_last]
      unfold pts
      exact mem_union_right _ (mem_singleton_self _)
    · rw [Fin.snoc_castSucc]
      exact ofBits_mem_pts c.Q (some π) j

end

end MaskBad
