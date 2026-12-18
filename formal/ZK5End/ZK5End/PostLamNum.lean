-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `PostLam`): `PostLam`'s bound in closed form.
import ZK5End.PostLam

/-!
# `PostLam`'s bound in closed form

* **`εT_le`**: the tail's cost from `Lb ≥ 1` edges (`n ≤ 28`, `q0 n ≤ 256`) is at most `2^-256 + Lb · 2^-182`
  (every term a small multiple of `Lb · 2^-192`; the capacity terms far smaller).
* **`εpostL_W_le`**, **`εpostL_T_le`**: `εpostL L εGW Q Qpre ≤ 3 · 2^-128 + (Q + Qpre + 2^29) · 2^-181`.
-/

open LeanVM.Parameters WhirView PcsQuotient.EndToEnd Zk5FS.OpeningAlt V5zCore.PlainZkTable.CoinsAlt
open scoped ENNReal

set_option autoImplicit false

namespace V5z.StepWT

noncomputable section

theorem inv_pow_mono {b c : ℕ} (h : c ≤ b) : ((2 : ℝ≥0∞) ^ b)⁻¹ ≤ ((2 : ℝ≥0∞) ^ c)⁻¹ :=
  ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) h)

/-- **The tail's cost in closed form.** -/
theorem εT_le (n Lb : ℕ) (hn : 7 ≤ n) (hn28 : n ≤ 28) (hq0 : q0 n ≤ 256) (hLb : 1 ≤ Lb) :
    εT n Lb ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ + (Lb : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 182)⁻¹ := by
  set x : ℝ≥0∞ := (Lb : ℝ≥0∞) with hx
  set u : ℝ≥0∞ := x * pmax with hu
  have hx1 : x + 1 ≤ 2 * x := by
    have : (1 : ℝ≥0∞) ≤ x := by rw [hx]; exact_mod_cast hLb
    calc x + 1 ≤ x + x := add_le_add le_rfl this
      _ = 2 * x := (two_mul x).symm
  have hN : x * nInv ≤ u := mul_le_mul' le_rfl nInv_le_pmax
  have hpc : 2 * pcap ≤ pmax := by
    rw [pcap, pmax_eq]
    calc 2 * ((2 : ℝ≥0∞) ^ 576)⁻¹ = 2 ^ 1 * ((2 : ℝ≥0∞) ^ (1 + 575))⁻¹ := by norm_num
      _ = ((2 : ℝ≥0∞) ^ 575)⁻¹ := two_pow_mul_inv 1 575
      _ ≤ _ := inv_pow_mono (by norm_num)
  have hcap : (x + 1) * pcap ≤ u := by
    calc (x + 1) * pcap ≤ 2 * x * pcap := by gcongr
      _ = x * (2 * pcap) := by ring
      _ ≤ u := mul_le_mul' le_rfl hpc
  have hδq : δq Lb ≤ 2 * u := by
    unfold δq
    calc (Lb : ℝ≥0∞) * pmax + (Lb : ℝ≥0∞) * nInv ≤ u + u := add_le_add le_rfl hN
      _ = 2 * u := (two_mul u).symm
  have hK1 : 6 + K1 n ≤ 2 ^ 25 := by
    unfold K1
    have : 2 ^ (n - 7 + 1) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hδI : (((6 + K1 n : ℕ) : ℝ≥0∞)) * δI Lb ≤ u := by
    have hp512 : pcap ≤ ((2 : ℝ≥0∞) ^ 512)⁻¹ := by rw [pcap]; exact inv_pow_mono (by norm_num)
    have hK : (((6 + K1 n : ℕ) : ℝ≥0∞)) ≤ 2 ^ 25 := by exact_mod_cast hK1
    unfold δI
    calc (((6 + K1 n : ℕ) : ℝ≥0∞)) * (2 * ((x + 1) * ((2 : ℝ≥0∞) ^ 512)⁻¹ + (x + 1) * pcap))
        ≤ 2 ^ 25 * (2 * (2 * x * ((2 : ℝ≥0∞) ^ 512)⁻¹ + 2 * x * ((2 : ℝ≥0∞) ^ 512)⁻¹)) := by
          gcongr
      _ = x * (2 ^ 28 * ((2 : ℝ≥0∞) ^ (28 + 484))⁻¹) := by ring
      _ = x * ((2 : ℝ≥0∞) ^ 484)⁻¹ := by rw [two_pow_mul_inv]
      _ ≤ u := by rw [hu, pmax_eq]; exact mul_le_mul' le_rfl (inv_pow_mono (by norm_num))
  have h17 : 2 ^ 17 * ((x + 1) * pcap + x * nInv) ≤ u := by
    have hn576 : nInv ≤ pcap := by rw [nInv_eq, pcap]; exact inv_pow_mono (by norm_num)
    have hx2 : x ≤ 2 * x := by rw [two_mul]; exact le_add_right le_rfl
    have ha : (x + 1) * pcap ≤ 2 * x * pcap := by gcongr
    have hb : x * nInv ≤ 2 * x * pcap := (mul_le_mul' le_rfl hn576).trans (mul_le_mul' hx2 le_rfl)
    calc 2 ^ 17 * ((x + 1) * pcap + x * nInv) ≤ 2 ^ 17 * (2 * x * pcap + 2 * x * pcap) := by
          gcongr
      _ = x * (2 ^ 19 * ((2 : ℝ≥0∞) ^ (19 + 557))⁻¹) := by rw [pcap]; ring
      _ = x * ((2 : ℝ≥0∞) ^ 557)⁻¹ := by rw [two_pow_mul_inv]
      _ ≤ u := by rw [hu, pmax_eq]; exact mul_le_mul' le_rfl (inv_pow_mono (by norm_num))
  have hrest : V5zCore.PlainZkTable.CoinsAlt.εrest n Lb ≤ 557 * u := by
    have hn7 : (((n - 7 : ℕ)) : ℝ≥0∞) ≤ 21 := by exact_mod_cast (by omega : n - 7 ≤ 21)
    have hq : ((q0 n : ℕ) : ℝ≥0∞) ≤ 256 := by exact_mod_cast hq0
    unfold V5zCore.PlainZkTable.CoinsAlt.εrest
    calc ((n - 7 : ℕ) : ℝ≥0∞) * δq Lb + (2 ^ 17 * ((x + 1) * pcap + x * nInv) +
          ((x + 1) * pcap + (x * nInv + (q0 n : ℝ≥0∞) * δq Lb)))
        ≤ 21 * (2 * u) + (u + (u + (u + 256 * (2 * u)))) := by
          gcongr
      _ = 557 * u := by ring
  have hE : (Fintype.card E : ℝ≥0∞)⁻¹ = pmax := by
    have h : Fintype.card E = 2 ^ 192 := by convert LeanVM.Protocol.card_E
    rw [h, Nat.cast_pow, Nat.cast_ofNat, pmax_eq]
  unfold εT εaft
  calc δfail + (5 * δq Lb + ((((6 + K1 n : ℕ) : ℝ≥0∞)) * δI Lb + ((Lb : ℝ≥0∞) * nInv + V5zCore.PlainZkTable.CoinsAlt.εrest n Lb))) +
        (Lb : ℝ≥0∞) * ((Fintype.card E : ℝ≥0∞)⁻¹ + nInv)
      ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ + (5 * (2 * u) + (u + (u + 557 * u))) + (u + u) := by
        rw [hE, mul_add]
        gcongr
        exact δfail_le
      _ = ((2 : ℝ≥0∞) ^ 256)⁻¹ + 571 * u := by ring
      _ ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 ^ 10 * u := by gcongr; norm_num
      _ = ((2 : ℝ≥0∞) ^ 256)⁻¹ + x * (2 ^ 10 * ((2 : ℝ≥0∞) ^ (10 + 182))⁻¹) := by rw [hu, pmax_eq]; ring
      _ = _ := by rw [two_pow_mul_inv]

/-- **`εpostL` in closed form**, given the commitment's `εz ≤ (Qpre + 2^24) 2^-185`. -/
theorem εpostL_le (L : V5zCore.Layout) (hn : 7 ≤ L.n) (hn28 : L.n ≤ 28) (hq0 : q0 L.n ≤ 256) (Q Qpre : ℕ)
    (hz : εz L.n Qpre ≤ ((Qpre : ℝ≥0∞) + 2 ^ 24) * ((2 : ℝ≥0∞) ^ 185)⁻¹) :
    εpostL L εGW Q Qpre ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((Q : ℝ≥0∞) + Qpre + 2 ^ 29) * ((2 : ℝ≥0∞) ^ 181)⁻¹ := by
  set w : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 182)⁻¹ with hw
  have hT := εT_le L.n (Qpre + Q + 2 ^ 28) hn hn28 hq0 (by have := Nat.one_le_two_pow (n := 28); omega)
  have h185 : ((2 : ℝ≥0∞) ^ 185)⁻¹ ≤ w := inv_pow_mono (by norm_num)
  have h256 : ((2 : ℝ≥0∞) ^ 256)⁻¹ ≤ w := inv_pow_mono (by norm_num)
  have hκ : 2 * κE ≤ w := by
    have hk : κE = ((2 : ℝ≥0∞) ^ 192)⁻¹ := pmax_eq
    rw [hk]
    calc 2 * ((2 : ℝ≥0∞) ^ 192)⁻¹ = 2 ^ 1 * ((2 : ℝ≥0∞) ^ (1 + 191))⁻¹ := by norm_num
      _ = ((2 : ℝ≥0∞) ^ 191)⁻¹ := two_pow_mul_inv 1 191
      _ ≤ w := inv_pow_mono (by norm_num)
  have hc : (2 : ℝ≥0∞) + ((Qpre : ℝ≥0∞) + 2 ^ 24) + (((Qpre + Q + 2 ^ 28 : ℕ)) : ℝ≥0∞) ≤
      2 * ((Q : ℝ≥0∞) + Qpre + 2 ^ 29) := by
    have : 2 + (Qpre + 2 ^ 24) + (Qpre + Q + 2 ^ 28) ≤ 2 * (Q + Qpre + 2 ^ 29) := by omega
    exact_mod_cast this
  unfold εpostL εGW
  calc 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 2 * κE + εz L.n Qpre + εT L.n (Qpre + Q + 2 ^ 28)
      ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + w + ((Qpre : ℝ≥0∞) + 2 ^ 24) * w +
          (w + (((Qpre + Q + 2 ^ 28 : ℕ)) : ℝ≥0∞) * w) :=
        add_le_add (add_le_add (add_le_add le_rfl hκ) (hz.trans (mul_le_mul' le_rfl h185)))
          (hT.trans (add_le_add h256 le_rfl))
      _ = 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + (2 + ((Qpre : ℝ≥0∞) + 2 ^ 24) + (((Qpre + Q + 2 ^ 28 : ℕ)) : ℝ≥0∞)) * w := by
        ring
      _ ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + (2 * ((Q : ℝ≥0∞) + Qpre + 2 ^ 29)) * w := by gcongr
      _ = 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((Q : ℝ≥0∞) + Qpre + 2 ^ 29) * (2 ^ 1 * ((2 : ℝ≥0∞) ^ (1 + 181))⁻¹) := by
        rw [hw]; ring_nf
      _ = _ := by rw [two_pow_mul_inv]

open V5zCore (wLayout tLayout) in
/-- **`PostLam`'s bound at `W`**: `3 · 2^-128 + (Q + Qpre + 2^29) · 2^-181`. -/
theorem εpostL_W_le (Q Qpre : ℕ) :
    εpostL wLayout εGW Q Qpre ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((Q : ℝ≥0∞) + Qpre + 2 ^ 29) * ((2 : ℝ≥0∞) ^ 181)⁻¹ :=
  εpostL_le wLayout (by decide) (by decide) (by rw [show wLayout.n = 26 from rfl, q0_26]; norm_num) Q Qpre
    (by rw [εz_W]; exact (εzW_le Qpre).trans (by gcongr <;> norm_num))

open V5zCore (wLayout tLayout) in
/-- **`PostLam`'s bound at `T`**: `3 · 2^-128 + (Q + Qpre + 2^29) · 2^-181`. -/
theorem εpostL_T_le (Q Qpre : ℕ) :
    εpostL tLayout εGW Q Qpre ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + ((Q : ℝ≥0∞) + Qpre + 2 ^ 29) * ((2 : ℝ≥0∞) ^ 181)⁻¹ :=
  εpostL_le tLayout (by decide) (by decide) (by rw [show tLayout.n = 28 from rfl, q0_28]; norm_num) Q Qpre
    (by rw [εz_T]; exact εzT_le Qpre)

end

end V5z.StepWT

/-- info: 'V5z.StepWT.εpostL_W_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.εpostL_W_le

/-- info: 'V5z.StepWT.εpostL_T_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.StepWT.εpostL_T_le
