-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: level 1's top call left untracked).
import PlainZkTable.CoinsAltDrop3
import PlainZkTable.CoinsAltDeployed

/-!
# The opening's coins with level 1's top call untracked

* **`badB_coinsC1`**: from any start state `s₀`, `coinsC1`'s cost is level 0's top call's (`top0Cost`) plus
  `εpost n Lb`;
* **`prEvent_coinsM_le`**: so the coins of `coinsM`, run over the lazily sampled permutation from `s₀`, are in any set
  `B` with at most its share plus `δfail + top0Cost + εpost` (`close`, `ideal_coinsC1`);
* **`coinsUniform_W_closed`**, **`coinsUniform_T_closed`**: from no edge, `top0Cost ≤ ε0` (`topFresh0`), so
  `CoinsUniform` holds within **`2^-148`**, given only `CoinsHeads` (no `TopFresh1`).
-/

set_option linter.concreteInstances false

namespace V5zCore.PlainZkTable.CoinsAlt

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover PcsQuotient WhirView
open OracleComp OracleSpec Common
open PcsQuotient.EndToEnd Zk5FS.OpeningAlt
open scoped ENNReal

set_option autoImplicit false

noncomputable section

variable {A : Type}

/-- **The cost of `coinsC1`** from any start state: level 0's top call's, then `εpost`. -/
theorem badB_coinsC1 (L : Layout) (hn : 7 ≤ L.n) (hn28 : L.n ≤ 28) (hq0 : q0 L.n ≤ 256) (p : Fin L.dv → E)
    (t : Table L.n) (s₀ : Edges × A) (Lb : ℕ) (hN : 2 * Lb ≤ Fintype.card KeccakState)
    (hs : s₀.1.length + (2 ^ (L.n - 3) + 2 ^ (L.n - 5)) + 1 + 2 ^ 26 + 2 ^ 25 + 2 ^ 8 ≤ Lb) :
    badB (coinsC1 (A := A) L (q0 L.n) p t).erase s₀ ≤ top0Cost L t s₀ + εpost L.n Lb := by
  have hpt : (List.ofFn (L.point p)).length = L.n := List.length_ofFn
  unfold coinsC1 top0Cost
  simp only [CProg.erase, badB, badB_map]
  rw [← tsum_add_const]
  refine tsum_le_of_support _ _ _ fun p₁ hp₁ ↦ ?_
  unfold coinPrefixC1
  simp only [CProg.erase, badB]
  rw [← tsum_add_const]
  refine tsum_le_of_support _ _ _ fun q hq ↦ ?_
  obtain ⟨hr0, hq2⟩ := hS_pre L (by omega) t s₀ p₁ hp₁ q hq
  rw [tsum_idealPerm]
  exact add_le_add le_rfl (badB_afterTop0 L.n Lb hn hn28 hN hq0 t.toArray _ hpt q.1 hr0 _ q.2 (by omega))

open Classical in
/-- **The coins from any start state**, run over the lazily sampled permutation. -/
theorem prEvent_coinsM_le (L : Layout) (hn : 7 ≤ L.n) (hn28 : L.n ≤ 28) (hq0 : q0 L.n ≤ 256)
    (hper : 0 < 192 / (L.n - 5)) (p : Fin L.dv → E) (t : Table L.n) (s₀ : Edges × A) (Lb : ℕ)
    (hN : 2 * Lb ≤ Fintype.card KeccakState)
    (hs : s₀.1.length + (2 ^ (L.n - 3) + 2 ^ (L.n - 5)) + 1 + 2 ^ 26 + 2 ^ 25 + 2 ^ 8 ≤ Lb)
    (B : OpenCoins L.n 1 (q0 L.n) → Prop) :
    Pr{let r ← (Coins.coinsM (m := StateT (Edges × A) ProbComp) edgePerm L (q0 L.n) p t).run s₀}[B r.1] ≤
      ((Finset.univ.filter B).card / Fintype.card (OpenCoins L.n 1 (q0 L.n)) + δfail) +
        (top0Cost L t s₀ + εpost L.n Lb) := by
  rw [← interpR_coinsC1 L hn]
  calc Pr{let r ← (interpR (coinsC1 (A := A) L (q0 L.n) p t).erase).run s₀}[B r.1]
      ≤ Pr{let r ← (interpI (coinsC1 (A := A) L (q0 L.n) p t).erase).run s₀}[B r.1] +
          badB (coinsC1 (A := A) L (q0 L.n) p t).erase s₀ := (close _ _).prEvent_le fun r ↦ B r.1
    _ ≤ _ := add_le_add (ideal_coinsC1 L hn hper p t s₀ B) (badB_coinsC1 L hn hn28 hq0 p t s₀ Lb hN hs)

/-! ## From no edge -/

set_option exponentiation.threshold 2000 in
theorem two_mul_2pow_le : 2 * ((2 ^ 28 : ℕ)) ≤ Fintype.card KeccakState := by
  have h := card_state
  rw [Fintype.card_eq_nat_card] at h ⊢
  rw [h]
  calc 2 * 2 ^ 28 = 2 ^ 29 := by norm_num
    _ ≤ 2 ^ 1600 := Nat.pow_le_pow_right (by norm_num) (by norm_num)

/-- **`CoinsCore`** with level 1's top call untracked: `δfail + ε0 + εpost` at `2^28` edges. -/
theorem coinsCore1 (L : Layout) (hn : 7 ≤ L.n) (hn28 : L.n ≤ 28) (hq0 : q0 L.n ≤ 256) (hper : 0 < 192 / (L.n - 5)) :
    Coins.CoinsCore L (q0 L.n) (δfail + (ε0 L.n + εpost L.n (2 ^ 28))) := by
  intro p t B
  rw [Coins.coinsM_bridge ()]
  have hs : ([] : Edges).length + (2 ^ (L.n - 3) + 2 ^ (L.n - 5)) + 1 + 2 ^ 26 + 2 ^ 25 + 2 ^ 8 ≤ 2 ^ 28 := by
    have h1 : 2 ^ (L.n - 3) ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (L.n - 5) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [List.length_nil]
    omega
  refine (prEvent_coinsM_le (A := Unit) L hn hn28 hq0 hper p t ([], ()) _ two_mul_2pow_le hs B).trans
    (le_of_le_of_eq (add_le_add le_rfl (add_le_add (topFresh0 L hn28 t) le_rfl)) (by ring))

/-- **`CoinsUniform` for the honest opening's run**, `TopFresh1` dropped. -/
theorem coinsUniform1 (L : Layout) [SampleableType (Fin L.maskDim → K)] (hn : 7 ≤ L.n) (hn28 : L.n ≤ 28)
    (hq0 : q0 L.n ≤ 256) (hper : 0 < 192 / (L.n - 5)) (hH : Coins.CoinsHeads L (q0 L.n))
    (hU : Coins.CoinsUnfold L (q0 L.n)) (bad : (Fin L.dv → E) → (honestG L).DS → (honestG L).DQ → Prop)
    (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) :
    (honestG L).CoinsUniform bad D p A (coinsOf L (q0 L.n) p) (δfail + (ε0 L.n + εpost L.n (2 ^ 28))) :=
  Coins.coinsUniform_of (Coins.eagerFlag L) (Coins.coinsIdent (L := L) (by omega) hn28 _ hH hU)
    (Coins.coinsPure L _) (coinsCore1 L hn hn28 hq0 hper) bad D p A

/-! ## The numbers -/

theorem εrest_le_εtail (n Lb : ℕ) : εrest n Lb ≤ εtail n Lb := by
  have h : ((n - 7 : ℕ) : ℝ≥0∞) + (q0 n : ℝ≥0∞) ≤ (((n - 6) + q0 n : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : n - 7 + q0 n ≤ n - 6 + q0 n)
  calc εrest n Lb = (((n - 7 : ℕ) : ℝ≥0∞) + q0 n) * δq Lb + 2 ^ 17 * ((Lb + 1) * pcap + Lb * nInv) +
        ((Lb + 1) * pcap + Lb * nInv) := by unfold εrest; ring
    _ ≤ (((n - 6) + q0 n : ℕ) : ℝ≥0∞) * δq Lb + 2 ^ 17 * ((Lb + 1) * pcap + Lb * nInv) +
        ((Lb + 1) * pcap + Lb * nInv) := by gcongr
    _ = εtail n Lb := rfl

theorem δI_le (N : ℕ) (hN : N + 1 ≤ 2 ^ 29) : δI N ≤ ((2 : ℝ≥0∞) ^ 481)⁻¹ := by
  have hc : ((N : ℝ≥0∞) + 1) ≤ 2 ^ 29 := by exact_mod_cast hN
  have hp : pcap ≤ ((2 : ℝ≥0∞) ^ 512)⁻¹ := ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
  unfold δI
  calc 2 * ((N + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + (N + 1) * pcap)
      ≤ 2 * (2 ^ 29 * ((2 : ℝ≥0∞) ^ 512)⁻¹ + 2 ^ 29 * ((2 : ℝ≥0∞) ^ 512)⁻¹) := by gcongr
    _ = (2 : ℝ≥0∞) ^ 31 * ((2 : ℝ≥0∞) ^ (31 + 481))⁻¹ := by ring
    _ = _ := Zk5FS.OpeningAlt.two_pow_mul_inv _ _

theorem K1_le (n : ℕ) (hn : n ≤ 28) : K1 n ≤ 2 ^ 24 + 1 := by
  unfold K1
  have : 2 ^ (n - 7 + 1) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The hit and the used fraction at `2^28` edges: at most `2^-200`. -/
theorem hit_lb_le (n : ℕ) (hn : n ≤ 28) :
    ((6 + K1 n : ℕ) : ℝ≥0∞) * δI (2 ^ 28) + ((2 ^ 28 : ℕ) : ℝ≥0∞) * nInv ≤ ((2 : ℝ≥0∞) ^ 200)⁻¹ := by
  have hk : ((6 + K1 n : ℕ) : ℝ≥0∞) ≤ 2 ^ 25 := by
    have := K1_le n hn
    exact_mod_cast (by omega : 6 + K1 n ≤ 2 ^ 25)
  have h1 : ((6 + K1 n : ℕ) : ℝ≥0∞) * δI (2 ^ 28) ≤ ((2 : ℝ≥0∞) ^ 201)⁻¹ := by
    calc _ ≤ (2 : ℝ≥0∞) ^ 25 * ((2 : ℝ≥0∞) ^ (25 + 456))⁻¹ := by
          gcongr
          exact δI_le _ (by norm_num)
      _ = ((2 : ℝ≥0∞) ^ 456)⁻¹ := Zk5FS.OpeningAlt.two_pow_mul_inv _ _
      _ ≤ _ := ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h2 : ((2 ^ 28 : ℕ) : ℝ≥0∞) * nInv ≤ ((2 : ℝ≥0∞) ^ 201)⁻¹ := by
    calc _ = (2 : ℝ≥0∞) ^ 28 * ((2 : ℝ≥0∞) ^ (28 + 1572))⁻¹ := by rw [cast_lb, nInv_eq]
      _ = ((2 : ℝ≥0∞) ^ 1572)⁻¹ := Zk5FS.OpeningAlt.two_pow_mul_inv _ _
      _ ≤ _ := ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
  calc _ ≤ ((2 : ℝ≥0∞) ^ 201)⁻¹ + ((2 : ℝ≥0∞) ^ 201)⁻¹ := add_le_add h1 h2
    _ = ((2 : ℝ≥0∞) ^ 200)⁻¹ := by
        rw [← two_mul, show (201 : ℕ) = 1 + 200 by norm_num, ← Zk5FS.OpeningAlt.two_pow_mul_inv 1 200, pow_one]

/-- **The total at the deployed sizes**: `δfail + ε0 + εpost ≤ 2^-148`. -/
theorem total_le (n : ℕ) (hn : n ≤ 28) (hq0 : q0 n ≤ 256) :
    δfail + (ε0 n + εpost n (2 ^ 28)) ≤ ((2 : ℝ≥0∞) ^ 148)⁻¹ := by
  have hpost : εpost n (2 ^ 28) ≤ ((2 : ℝ≥0∞) ^ 150)⁻¹ + ((2 : ℝ≥0∞) ^ 200)⁻¹ := by
    unfold εpost
    calc εmid n (2 ^ 28) + ((6 + K1 n : ℕ) * δI (2 ^ 28) + (((2 ^ 28 : ℕ) : ℝ≥0∞) * nInv + εrest n (2 ^ 28)))
        ≤ εmid n (2 ^ 28) + ((6 + K1 n : ℕ) * δI (2 ^ 28) + (((2 ^ 28 : ℕ) : ℝ≥0∞) * nInv +
            εtail n (2 ^ 28))) := by gcongr; exact εrest_le_εtail _ _
      _ = (εmid n (2 ^ 28) + εtail n (2 ^ 28)) + ((6 + K1 n : ℕ) * δI (2 ^ 28) +
            ((2 ^ 28 : ℕ) : ℝ≥0∞) * nInv) := by ring
      _ ≤ _ := add_le_add (εmid_add_εtail_le n hn hq0) (hit_lb_le n hn)
  have h256 : δfail ≤ ((2 : ℝ≥0∞) ^ 200)⁻¹ :=
    δfail_le.trans (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have h0 := ε0_le n hn
  have h150 : ((2 : ℝ≥0∞) ^ 200)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 152)⁻¹ :=
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h150' : ((2 : ℝ≥0∞) ^ 150)⁻¹ ≤ ((2 : ℝ≥0∞) ^ 150)⁻¹ := le_rfl
  calc δfail + (ε0 n + εpost n (2 ^ 28))
      ≤ ((2 : ℝ≥0∞) ^ 200)⁻¹ + (((2 : ℝ≥0∞) ^ 200)⁻¹ + (((2 : ℝ≥0∞) ^ 150)⁻¹ + ((2 : ℝ≥0∞) ^ 200)⁻¹)) := by
        gcongr
    _ ≤ ((2 : ℝ≥0∞) ^ 152)⁻¹ + (((2 : ℝ≥0∞) ^ 152)⁻¹ + (((2 : ℝ≥0∞) ^ 150)⁻¹ + ((2 : ℝ≥0∞) ^ 152)⁻¹)) := by
        gcongr
    _ ≤ ((2 : ℝ≥0∞) ^ 150)⁻¹ + ((2 : ℝ≥0∞) ^ 150)⁻¹ := by
        have e : ((2 : ℝ≥0∞) ^ 152)⁻¹ + (((2 : ℝ≥0∞) ^ 152)⁻¹ + (((2 : ℝ≥0∞) ^ 150)⁻¹ + ((2 : ℝ≥0∞) ^ 152)⁻¹)) =
            ((2 : ℝ≥0∞) ^ 150)⁻¹ + 3 * ((2 : ℝ≥0∞) ^ 152)⁻¹ := by ring
        rw [e]
        gcongr
        calc 3 * ((2 : ℝ≥0∞) ^ 152)⁻¹ ≤ 2 ^ 2 * ((2 : ℝ≥0∞) ^ (2 + 150))⁻¹ := by gcongr; norm_num
          _ = _ := Zk5FS.OpeningAlt.two_pow_mul_inv _ _
    _ = ((2 : ℝ≥0∞) ^ 149)⁻¹ := by
        rw [← two_mul, show (150 : ℕ) = 1 + 149 by norm_num, ← Zk5FS.OpeningAlt.two_pow_mul_inv 1 149, pow_one]
    _ ≤ _ := ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- **`W`'s opening coins are uniform up to `2^-148`**, given only the prover's congruence (`CoinsHeads`). -/
theorem coinsUniform_W_closed [SampleableType (Fin wLayout.maskDim → K)]
    (hH : Coins.CoinsHeads wLayout (WhirView.q0 26))
    (bad : (Fin wLayout.dv → E) → (honestG wLayout).DS → (honestG wLayout).DQ → Prop) (D : Fin wLayout.dataDim → K)
    (p : Fin wLayout.dv → E) (A : Layout.OpeningDistinguisher) :
    (honestG wLayout).CoinsUniform bad D p A (coinsOf wLayout (WhirView.q0 26) p) ((2 : ℝ≥0∞) ^ 148)⁻¹ := by
  have hq : WhirView.q0 wLayout.n ≤ 256 := by rw [show wLayout.n = 26 from rfl, q0_26]; decide
  have hU : Coins.CoinsUnfold wLayout (WhirView.q0 26) :=
    Coins.coinsUnfold wLayout _ (by decide) Coins.ladderShape_26 Coins.coinPrefixSplit
  exact coinsUniform_mono (coinsUniform1 wLayout (by decide) (by decide) hq (by decide) hH hU bad D p A)
    (total_le 26 (by decide) (by rw [q0_26]; decide))

/-- **`T`'s opening coins are uniform up to `2^-148`**, given only the prover's congruence (`CoinsHeads`). -/
theorem coinsUniform_T_closed [SampleableType (Fin tLayout.maskDim → K)]
    (hH : Coins.CoinsHeads tLayout (WhirView.q0 28))
    (bad : (Fin tLayout.dv → E) → (honestG tLayout).DS → (honestG tLayout).DQ → Prop) (D : Fin tLayout.dataDim → K)
    (p : Fin tLayout.dv → E) (A : Layout.OpeningDistinguisher) :
    (honestG tLayout).CoinsUniform bad D p A (coinsOf tLayout (WhirView.q0 28) p) ((2 : ℝ≥0∞) ^ 148)⁻¹ := by
  have hq : WhirView.q0 tLayout.n ≤ 256 := by rw [show tLayout.n = 28 from rfl, q0_28]; decide
  have hU : Coins.CoinsUnfold tLayout (WhirView.q0 28) :=
    Coins.coinsUnfold tLayout _ (by decide) Coins.ladderShape_28 Coins.coinPrefixSplit
  exact coinsUniform_mono (coinsUniform1 tLayout (by decide) (by decide) hq (by decide) hH hU bad D p A)
    (total_le 28 (by decide) (by rw [q0_28]; decide))

end

end V5zCore.PlainZkTable.CoinsAlt

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.coinsUniform_W_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.coinsUniform_W_closed

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.coinsUniform_T_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.coinsUniform_T_closed

/-- info: 'V5zCore.PlainZkTable.CoinsAlt.prEvent_coinsM_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.PlainZkTable.CoinsAlt.prEvent_coinsM_le
