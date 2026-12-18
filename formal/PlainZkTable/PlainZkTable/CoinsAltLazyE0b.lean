-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: the coins from a start state `E₀`).
import PlainZkTable.CoinsAltLazyE0

/-!
# `coinsLazyE₀_W`, `coinsLazyE₀_T`

**`coinsLazy_gen`**: for a layout with `BlockFree` coins at every leaf, from `E₀` of at most `Qpre` edges, the coins
are in `B` with at most `B`'s share plus `δfail + (K0 n · δB + Lb 2^-1600) + εpost n Lb + 2^(n−5) Qpre 2^-1088`
(`Lb = Qpre + 2^28`), which **`εparts_le`** bounds by `(Qpre + 2^28) 2^-182 ≤ εLazy Qpre`.
-/

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-! ## The numbers -/

/-- The error's parts at `Lb` edges, `Q` of them before. -/
def εparts (n Q Lb : ℕ) : ℝ≥0∞ :=
  δfail + ((K0 n : ℝ≥0∞) * (2 * ((2 * Lb + 2 ^ (n - 6 + 1) : ℕ) * ((2 : ℝ≥0∞) ^ 256)⁻¹ +
    (Lb + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) + Lb * nInv) + εpost n Lb + ((2 ^ (n - 5) : ℕ) : ℝ≥0∞) * (Q * pBlock)

theorem inv_le_pmax {k : ℕ} (hk : 192 ≤ k) : ((2 : ℝ≥0∞) ^ k)⁻¹ ≤ pmax := by
  rw [pmax_eq]; exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) hk)

/-- `2^a 2^-b ≤ 2^-192` when `a + 192 ≤ b`. -/
theorem pow_mul_inv_le_pmax {a b : ℕ} (h : a + 192 ≤ b) : (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ pmax := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [Zk5FS.OpeningAlt.two_pow_mul_inv]
  exact inv_le_pmax (by omega)

set_option maxHeartbeats 800000 in
/-- **The parts are at most `(Q + 2^28) 2^-182`.** -/
theorem εparts_le (n Q : ℕ) (hn : n ≤ 28) (hq0 : q0 n ≤ 256) :
    εparts n Q (Q + 2 ^ 28) ≤ ((Q : ℝ≥0∞) + 2 ^ 28) * ((2 : ℝ≥0∞) ^ 182)⁻¹ := by
  set Lb := Q + 2 ^ 28 with hLb
  set x : ℝ≥0∞ := (Lb : ℝ≥0∞) with hx
  set t : ℝ≥0∞ := x * pmax with ht
  have hxQ : x = (Q : ℝ≥0∞) + 2 ^ 28 := by rw [hx, hLb, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have h1x : (1 : ℝ≥0∞) ≤ x := by rw [hx, hLb]; exact_mod_cast (by omega : 1 ≤ Q + 2 ^ 28)
  have hQx : (Q : ℝ≥0∞) ≤ x := by rw [hx, hLb]; exact_mod_cast (by omega : Q ≤ Q + 2 ^ 28)
  have h23 : ((2 ^ 23 : ℕ) : ℝ≥0∞) ≤ x := by rw [hx, hLb]; exact_mod_cast (by omega : 2 ^ 23 ≤ Q + 2 ^ 28)
  have hx1 : x + 1 ≤ 2 * x := by rw [two_mul]; exact add_le_add le_rfl h1x
  -- the small masses against `t`
  have hpx : ∀ c : ℝ≥0∞, c ≤ pmax → x * c ≤ t := fun c hc ↦ by rw [ht]; gcongr
  have hδq : δq Lb ≤ 2 * t := by
    unfold δq; rw [two_mul]; exact add_le_add le_rfl (hpx _ nInv_le_pmax)
  have hnI : (Lb : ℝ≥0∞) * nInv ≤ t := hpx _ nInv_le_pmax
  -- the middle
  have hmid : εmid n Lb ≤ 86 * t := by
    have hn' : (n : ℝ≥0∞) ≤ 28 := by exact_mod_cast hn
    have hr : ((((82 + 24 * n) / rate + 1 : ℕ)) : ℝ≥0∞) ≤ 7 := by
      have : (82 + 24 * n) / rate ≤ 6 := by unfold rate; omega
      exact_mod_cast (by omega : (82 + 24 * n) / rate + 1 ≤ 7)
    unfold εmid
    calc _ ≤ 28 * t + 28 * t + (t + t + (7 * (2 * t) + 7 * (2 * t))) := by gcongr
      _ = 86 * t := by ring
  -- the tail
  have hcap1 : 2 ^ 17 * (((Lb : ℝ≥0∞) + 1) * pcap + Lb * nInv) ≤ 2 * t := by
    calc 2 ^ 17 * (((Lb : ℝ≥0∞) + 1) * pcap + Lb * nInv) ≤ 2 ^ 17 * (2 * x * pcap + x * nInv) := by gcongr
      _ = x * ((2 : ℝ≥0∞) ^ 18 * ((2 : ℝ≥0∞) ^ 576)⁻¹) + x * ((2 : ℝ≥0∞) ^ 17 * ((2 : ℝ≥0∞) ^ 1600)⁻¹) := by
          rw [pcap, nInv_eq]; ring
      _ ≤ t + t := add_le_add (hpx _ (pow_mul_inv_le_pmax (by norm_num))) (hpx _ (pow_mul_inv_le_pmax (by norm_num)))
      _ = 2 * t := (two_mul t).symm
  have hcap0 : (((Lb : ℝ≥0∞) + 1) * pcap + Lb * nInv) ≤ 2 * t := by
    refine le_trans ?_ hcap1
    exact le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))
  have htail : εtail n Lb ≤ 560 * t := by
    have hc : (((n - 6) + q0 n : ℕ) : ℝ≥0∞) ≤ 278 := by exact_mod_cast (by omega : (n - 6) + q0 n ≤ 278)
    unfold εtail
    calc _ ≤ 278 * (2 * t) + 2 * t + 2 * t := by gcongr
      _ = 560 * t := by ring
  have hhit : ((6 + K1 n : ℕ) : ℝ≥0∞) * δI Lb ≤ t := by
    have hk : ((6 + K1 n : ℕ) : ℝ≥0∞) ≤ 2 ^ 25 := by
      have := K1_le n hn
      exact_mod_cast (by omega : 6 + K1 n ≤ 2 ^ 25)
    have hp : pcap ≤ ((2 : ℝ≥0∞) ^ 512)⁻¹ := ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
    unfold δI
    calc _ ≤ 2 ^ 25 * (2 * (2 * x * ((2 : ℝ≥0∞) ^ 512)⁻¹ + 2 * x * ((2 : ℝ≥0∞) ^ 512)⁻¹)) := by gcongr
      _ = x * ((2 : ℝ≥0∞) ^ 28 * ((2 : ℝ≥0∞) ^ 512)⁻¹) := by ring
      _ ≤ t := hpx _ (pow_mul_inv_le_pmax (by norm_num))
  have hpost : εpost n Lb ≤ 648 * t := by
    unfold εpost
    calc _ ≤ 86 * t + (t + (t + 560 * t)) := by
          gcongr
          exact (εrest_le_εtail _ _).trans htail
      _ = 648 * t := by ring
  -- level 0's top call
  have htop : (K0 n : ℝ≥0∞) * (2 * ((2 * Lb + 2 ^ (n - 6 + 1) : ℕ) * ((2 : ℝ≥0∞) ^ 256)⁻¹ +
      (Lb + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) ≤ t := by
    have hk : (K0 n : ℝ≥0∞) ≤ 2 ^ 26 := by exact_mod_cast K0_le n hn
    have hR : ((2 * Lb + 2 ^ (n - 6 + 1) : ℕ) : ℝ≥0∞) ≤ 3 * x := by
      have h1 : 2 ^ (n - 6 + 1) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : ((2 * Lb + 2 ^ (n - 6 + 1) : ℕ) : ℝ≥0∞) ≤ 2 * x + ((2 ^ 23 : ℕ) : ℝ≥0∞) := by
        rw [hx]; exact_mod_cast (by omega : 2 * Lb + 2 ^ (n - 6 + 1) ≤ 2 * Lb + 2 ^ 23)
      calc _ ≤ 2 * x + ((2 ^ 23 : ℕ) : ℝ≥0∞) := h2
        _ ≤ 2 * x + x := by gcongr
        _ = 3 * x := by ring
    have hp : ((2 : ℝ≥0∞) ^ 512)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ :=
      ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
    calc _ ≤ 2 ^ 26 * (2 * (3 * x * ((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 * x * ((2 : ℝ≥0∞) ^ 256)⁻¹)) := by gcongr
      _ = x * (10 * ((2 : ℝ≥0∞) ^ 26 * ((2 : ℝ≥0∞) ^ 256)⁻¹)) := by ring
      _ ≤ x * (2 ^ 4 * ((2 : ℝ≥0∞) ^ 26 * ((2 : ℝ≥0∞) ^ 256)⁻¹)) := by gcongr; norm_num
      _ = x * ((2 : ℝ≥0∞) ^ 30 * ((2 : ℝ≥0∞) ^ 256)⁻¹) := by ring
      _ ≤ t := hpx _ (pow_mul_inv_le_pmax (by norm_num))
  -- the mask
  have hmask : ((2 ^ (n - 5) : ℕ) : ℝ≥0∞) * (Q * pBlock) ≤ t := by
    have h1 : ((2 ^ (n - 5) : ℕ) : ℝ≥0∞) ≤ 2 ^ 23 := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (n - 5) ≤ 2 ^ 23)
    calc _ ≤ 2 ^ 23 * (x * pBlock) := by gcongr
      _ = x * ((2 : ℝ≥0∞) ^ 23 * ((2 : ℝ≥0∞) ^ 1088)⁻¹) := by rw [pBlock]; ring
      _ ≤ t := hpx _ (pow_mul_inv_le_pmax (by norm_num))
  have hfail : δfail ≤ t := by
    refine δfail_le.trans ((inv_le_pmax (by norm_num)).trans ?_)
    rw [ht]; exact le_mul_of_one_le_left' h1x
  unfold εparts
  calc _ ≤ t + (t + t) + 648 * t + t := by gcongr
    _ = 652 * t := by ring
    _ ≤ 2 ^ 10 * t := by gcongr; norm_num
    _ = x * ((2 : ℝ≥0∞) ^ 10 * ((2 : ℝ≥0∞) ^ (10 + 182))⁻¹) := by rw [ht, pmax_eq]; ring
    _ = _ := by rw [Zk5FS.OpeningAlt.two_pow_mul_inv, hxQ]

/-! ## The coins from a start state -/

theorem εLazy_ge_one {Q : ℕ} (h : (2 : ℝ≥0∞) ^ 180 ≤ (Q : ℝ≥0∞) + 2 ^ 29) : 1 ≤ εLazy Q := by
  unfold εLazy
  calc (1 : ℝ≥0∞) = 2 ^ 180 * ((2 : ℝ≥0∞) ^ 180)⁻¹ := (ENNReal.mul_inv_cancel (by simp) (by simp)).symm
    _ ≤ _ := by gcongr

theorem le_εLazy (Q : ℕ) : ((Q : ℝ≥0∞) + 2 ^ 28) * ((2 : ℝ≥0∞) ^ 182)⁻¹ ≤ εLazy Q := by
  unfold εLazy
  exact mul_le_mul' (add_le_add le_rfl (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num)))

open Classical in
/-- **A mixture**: on the good draws the event is at most `c`. -/
theorem prEvent_mixture_le {Ω β : Type} (X : ProbComp Ω) (Y : Ω → ProbComp β) (P : β → Prop) (G : Ω → Prop)
    (c : ℝ≥0∞) (h : ∀ ω, G ω → Pr{let r ← Y ω}[P r] ≤ c) :
    Pr{let r ← X >>= Y}[P r] ≤ c + Pr{let ω ← X}[¬ G ω] := by
  rw [prEvent_bind_eq_tsum]
  calc _ ≤ ∑' ω, Pr{let w ← X}[w = ω] * (c + (if G ω then 0 else 1)) := by
        refine ENNReal.tsum_le_tsum fun ω ↦ ?_
        gcongr
        split_ifs with hg
        · rw [add_zero]; exact h ω hg
        · exact (prEvent_le_one _).trans le_add_self
    _ = c + Pr{let ω ← X}[¬ G ω] := by
        rw [tsum_add_le, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul, prEvent_eq_tsum_ite]
        congr 1
        exact tsum_congr fun ω ↦ by split_ifs <;> simp

set_option exponentiation.threshold 2000 in
theorem two_mul_lb_le (Q : ℕ) (hQ : Q < 2 ^ 180) : 2 * (Q + 2 ^ 28) ≤ Fintype.card KeccakState := by
  have h := card_state
  rw [Fintype.card_eq_nat_card] at h ⊢
  rw [h]
  calc 2 * (Q + 2 ^ 28) ≤ 2 ^ 182 := by omega
    _ ≤ 2 ^ 1600 := Nat.pow_le_pow_right (by norm_num) (by norm_num)

open Classical in
/-- **The opening's coins from a start state**, for a layout with `BlockFree` coins at every leaf. -/
theorem coinsLazy_gen (L : Layout) [SampleableType (Fin L.maskDim → K)] (hn : 7 ≤ L.n) (hn28 : L.n ≤ 28)
    (hq0 : q0 L.n ≤ 256) (hper : 0 < 192 / (L.n - 5))
    (hBF : ∀ i : Fin (nLeaves L), ∃ (q : Fin L.dv → E) (m nq : ℕ) (c : OpenCoins L.n m nq), L.BlockFree c q i.val)
    (Qpre : ℕ) (E₀ : Edges) (hE₀ : E₀.length ≤ Qpre) (D : Fin L.dataDim → K) (p : Fin L.dv → E)
    (B : OpenCoins L.n 1 (q0 L.n) → Prop) :
    Pr{let ω ← ($ᵗ (Fin L.maskDim → K) : ProbComp (Fin L.maskDim → K))
       let r ← (Coins.coinsM (m := StateT (Edges × Unit) ProbComp) edgePerm L (q0 L.n) p (L.table D ω)).run (E₀, ())}[
        B r.1] ≤
      ((Finset.univ.filter B).card : ℝ≥0∞) / Fintype.card (OpenCoins L.n 1 (q0 L.n)) + εLazy Qpre := by
  have hs : E₀.length + (2 ^ (L.n - 3) + 2 ^ (L.n - 5)) + 1 + 2 ^ 26 + 2 ^ 25 + 2 ^ 8 ≤ Qpre + 2 ^ 28 := by
    have h1 : 2 ^ (L.n - 3) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (L.n - 5) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hK : E₀.length + K0 L.n ≤ Qpre + 2 ^ 28 := by have := K0_le L.n hn28; omega
  by_cases hQ : (2 : ℝ≥0∞) ^ 180 ≤ (Qpre : ℝ≥0∞) + 2 ^ 29
  · exact (prEvent_le_one _).trans ((εLazy_ge_one hQ).trans le_add_self)
  have hQ' : Qpre < 2 ^ 180 := by
    by_contra h
    push Not at h
    apply hQ
    have : (2 : ℝ≥0∞) ^ 180 ≤ Qpre := by exact_mod_cast h
    exact this.trans le_self_add
  have hN := two_mul_lb_le Qpre hQ'
  have key := prEvent_mixture_le ($ᵗ (Fin L.maskDim → K) : ProbComp (Fin L.maskDim → K))
    (fun ω ↦ (Coins.coinsM (m := StateT (Edges × Unit) ProbComp) edgePerm L (q0 L.n) p (L.table D ω)).run (E₀, ()))
    (fun r ↦ B r.1) (fun ω ↦ MaskOK L.n (L.table D ω) E₀)
    (((Finset.univ.filter B).card : ℝ≥0∞) / Fintype.card (OpenCoins L.n 1 (q0 L.n)) +
      (δfail + ((K0 L.n : ℝ≥0∞) * (2 * ((2 * (Qpre + 2 ^ 28) + 2 ^ (L.n - 6 + 1) : ℕ) * ((2 : ℝ≥0∞) ^ 256)⁻¹ +
        ((Qpre + 2 ^ 28 : ℕ) + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) + ((Qpre + 2 ^ 28 : ℕ) : ℝ≥0∞) * nInv) +
        εpost L.n (Qpre + 2 ^ 28))) (fun ω hm ↦ by
      refine (prEvent_coinsM_le (A := Unit) L hn hn28 hq0 hper p _ (E₀, ()) _ hN hs B).trans ?_
      have ht := top0Cost_le L (L.table D ω) E₀ hm _ hN hK
      have he : (K0 L.n : ℝ≥0∞) * δB (Qpre + 2 ^ 28) (rowsR L.n (L.table D ω)) =
          (K0 L.n : ℝ≥0∞) * (2 * ((2 * (Qpre + 2 ^ 28) + 2 ^ (L.n - 6 + 1) : ℕ) * ((2 : ℝ≥0∞) ^ 256)⁻¹ +
            ((Qpre + 2 ^ 28 : ℕ) + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹)) := by
        simp only [δB, length_rowsR, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [he] at ht
      rw [add_assoc]
      refine add_le_add le_rfl ?_
      rw [← add_assoc]
      exact add_le_add (add_le_add le_rfl ht) le_rfl)
  have hmask := prEvent_not_maskOK L (by omega) hBF D E₀
  refine (le_of_eq (by simp only [map_bind])).trans (key.trans ?_)
  calc _ ≤ _ + ((2 ^ (L.n - 5) : ℕ) : ℝ≥0∞) * (Qpre * pBlock) := by
        gcongr
        refine hmask.trans ?_
        gcongr
    _ = ((Finset.univ.filter B).card : ℝ≥0∞) / Fintype.card (OpenCoins L.n 1 (q0 L.n)) +
          εparts L.n Qpre (Qpre + 2 ^ 28) := by unfold εparts; ring
    _ ≤ _ := by
        gcongr
        exact (εparts_le L.n Qpre hn28 hq0).trans (le_εLazy Qpre)

/-- **`W`'s opening coins from a start state.** -/
theorem coinsLazyE₀_W : coinsLazyE₀_W_Statement := by
  intro _ Qpre E₀ hE₀ D p B
  exact coinsLazy_gen wLayout (by decide) (by decide) (by rw [show wLayout.n = 26 from rfl, q0_26]; decide)
    (by decide) blockFreeW Qpre E₀ hE₀ D p B

/-- **`T`'s opening coins from a start state.** -/
theorem coinsLazyE₀_T : coinsLazyE₀_T_Statement := by
  intro _ Qpre E₀ hE₀ D p B
  exact coinsLazy_gen tLayout (by decide) (by decide) (by rw [show tLayout.n = 28 from rfl, q0_28]; decide)
    (by decide) blockFreeT Qpre E₀ hE₀ D p B

end

end V5zCore.PlainZkTable.CoinsAlt

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.coinsLazyE₀_W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.coinsLazyE₀_W

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.coinsLazyE₀_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.coinsLazyE₀_T
