-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, the assembly's numbers): closed forms of `AdaptOne`'s errors at `W` and `T`.
import ZK5End.Assemble

/-!
# `AdaptOne`'s errors in closed form (`εOneW_le`, `εOneT_le`)

**`εOneW N ≤ (N + 2) · 2^-122 + (N + 2^30)² · 2^-200`**, and the same for `εOneT`, `N` the calls and the edges
before (`Q + Qpre`). The chain's error at a split `q₁ ≤ q`, `q + qp ≤ N` is at most
`4 (q₁ + 1) 2^-124 + 30 · 2^-128 + 29 S + 4 Z`, `S = (N + 2^30) 2^-180`, `Z = (N + 2^30)² 2^-250`:

* the grinding of `λ` (`PreLam`'s `(Q + 1)` factor, `(q₁ + 1) 2^-124`), four times: twice in C1's flag (C0 ≈ C1), twice
  in C1 ≈ C2;
* `3 · 2^-128` from the coins after `λ` (`PostLam`'s `εGW`), eight times, and the out-of-domain point's `3 · 2^-128`
  twice;
* the rest (`S`, `Z`): the leaves' collisions, the Merkle hybrid, the out-of-domain point's freshness, the root,
  the rest's grinding (`εrest`, quadratic), `FlagStep`'s `εFlag`.
-/

open OracleComp OracleSpec Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient5 V5zCore
open V5zCore.PlainZkTable (nLeaves qpc qpo)
open V5z.FlagStep (pE)
open V5z.StepWT
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.Assemble

noncomputable section

/-! ## Powers of `1/2` -/

/-- `1/2`. -/
abbrev hw : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹

theorem inv_two_pow (k : ℕ) : ((2 : ℝ≥0∞) ^ k)⁻¹ = hw ^ k := ENNReal.inv_pow

theorem hw_le {m n : ℕ} (h : m ≤ n) : hw ^ n ≤ hw ^ m := E2ECompleteness.inv_pow_le_inv_pow h

theorem two_pow_mul_hw (b : ℕ) : (2 : ℝ≥0∞) ^ b * hw ^ b = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

theorem two_pow_mul_hw' (a b : ℕ) : (2 : ℝ≥0∞) ^ b * hw ^ (a + b) = hw ^ a := by
  rw [pow_add, mul_comm (hw ^ a), ← mul_assoc, two_pow_mul_hw, one_mul]

/-- `c · 2^-(a + b) ≤ 2^-a` for `c ≤ 2^b`. -/
theorem c_mul_hw_le {c : ℝ≥0∞} (a b : ℕ) (h : c ≤ 2 ^ b) : c * hw ^ (a + b) ≤ hw ^ a :=
  (mul_le_mul' h le_rfl).trans (le_of_eq (two_pow_mul_hw' a b))

theorem natCast_le_pow {c : ℕ} {k : ℕ} (h : c ≤ 2 ^ k) : (c : ℝ≥0∞) ≤ 2 ^ k := by exact_mod_cast h

/-! ## The generic shape -/

variable (N : ℕ)

/-- `N + 2^30`. -/
abbrev yN : ℝ≥0∞ := (N : ℝ≥0∞) + 2 ^ 30

/-- The linear small terms' unit `(N + 2^30) 2^-180`. -/
abbrev SN : ℝ≥0∞ := yN N * hw ^ 180

/-- The quadratic small terms' unit `(N + 2^30)² 2^-250`. -/
abbrev ZN : ℝ≥0∞ := yN N ^ 2 * hw ^ 250

theorem two30_le_yN : (2 : ℝ≥0∞) ^ 30 ≤ yN N := le_add_self

theorem one_le_yN : (1 : ℝ≥0∞) ≤ yN N := le_add_left (by norm_num)

theorem SN_le : SN N ≤ yN N ^ 2 * hw ^ 210 :=
  calc SN N = yN N * (2 ^ 30 * hw ^ (180 + 30)) := by rw [two_pow_mul_hw']
    _ ≤ yN N * (yN N * hw ^ (180 + 30)) := mul_le_mul' le_rfl (mul_le_mul' (two30_le_yN N) le_rfl)
    _ = yN N ^ 2 * hw ^ 210 := by ring

theorem hw_le_SN {k : ℕ} (hk : 150 ≤ k) : hw ^ k ≤ SN N :=
  calc hw ^ k ≤ hw ^ 150 := hw_le hk
    _ = 2 ^ 30 * hw ^ (150 + 30) := (two_pow_mul_hw' 150 30).symm
    _ ≤ yN N * hw ^ 180 := mul_le_mul' (two30_le_yN N) le_rfl

theorem cast_le_yN {a : ℕ} (h : a ≤ N) : (a : ℝ≥0∞) ≤ yN N :=
  (Nat.cast_le.2 h).trans le_self_add

/-- **The chain's shape**: with the small terms bounded by `S`, `Z`, the error is at most
`(N + 2) 2^-122 + (N + 2^30)² 2^-200`. -/
theorem shape_le {q₁ : ℕ} (hq₁ : q₁ ≤ N) {a₁ a₂ εC εP b εzq εfl : ℝ≥0∞} (h₁ : a₁ ≤ SN N) (h₂ : a₂ ≤ SN N)
    (hC : εC ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 3 * SN N + ZN N) (hP : εP ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + SN N)
    (hb : b ≤ SN N) (hz : εzq ≤ SN N) (hfl : εfl ≤ SN N) :
    (a₁ + a₂ + 2 * ((q₁ + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC + εP + b + εzq)) +
        (2 * ((q₁ + 1) * ((2 : ℝ≥0∞) ^ 124)⁻¹ + εC + εP + b) + (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzq)) +
        (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + εzq) + εfl ≤
      ((N : ℝ≥0∞) + 2) * ((2 : ℝ≥0∞) ^ 122)⁻¹ + yN N ^ 2 * ((2 : ℝ≥0∞) ^ 200)⁻¹ := by
  simp only [inv_two_pow] at hC hP ⊢
  have hq : (q₁ : ℝ≥0∞) + 1 ≤ (N : ℝ≥0∞) + 1 := add_le_add (by exact_mod_cast hq₁) le_rfl
  have h4 : (4 : ℝ≥0∞) * hw ^ 124 = hw ^ 122 := by
    rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num]; exact two_pow_mul_hw' 122 2
  have h30 : (30 : ℝ≥0∞) * hw ^ 128 ≤ hw ^ 122 := c_mul_hw_le 122 6 (by norm_num)
  have h27 : 27 * SN N ≤ yN N ^ 2 * hw ^ 201 :=
    calc 27 * SN N ≤ 27 * (yN N ^ 2 * hw ^ 210) := mul_le_mul' le_rfl (SN_le N)
      _ = yN N ^ 2 * (27 * hw ^ (201 + 9)) := by ring
      _ ≤ yN N ^ 2 * hw ^ 201 := mul_le_mul' le_rfl (c_mul_hw_le 201 9 (by norm_num))
  have hZ : 4 * ZN N ≤ yN N ^ 2 * hw ^ 201 :=
    calc 4 * ZN N = yN N ^ 2 * (4 * hw ^ (201 + 49)) := by ring
      _ ≤ yN N ^ 2 * hw ^ 201 := mul_le_mul' le_rfl (c_mul_hw_le 201 49 (by norm_num))
  have h2 : yN N ^ 2 * hw ^ 201 + yN N ^ 2 * hw ^ 201 = yN N ^ 2 * hw ^ 200 := by
    rw [← two_pow_mul_hw' 200 1]; ring
  calc _ ≤ (SN N + SN N + 2 * (((N : ℝ≥0∞) + 1) * hw ^ 124 + (3 * hw ^ 128 + 3 * SN N + ZN N) +
          (3 * hw ^ 128 + SN N) + SN N + SN N)) +
          (2 * (((N : ℝ≥0∞) + 1) * hw ^ 124 + (3 * hw ^ 128 + 3 * SN N + ZN N) + (3 * hw ^ 128 + SN N) + SN N) +
            (3 * hw ^ 128 + SN N)) + (3 * hw ^ 128 + SN N) + SN N := by
        gcongr
    _ = ((N : ℝ≥0∞) + 1) * (4 * hw ^ 124) + 30 * hw ^ 128 + (27 * SN N + 4 * ZN N) := by ring
    _ ≤ ((N : ℝ≥0∞) + 1) * hw ^ 122 + hw ^ 122 + (yN N ^ 2 * hw ^ 201 + yN N ^ 2 * hw ^ 201) :=
        add_le_add (add_le_add (le_of_eq (by rw [h4])) h30) (add_le_add h27 hZ)
    _ = ((N : ℝ≥0∞) + 2) * hw ^ 122 + yN N ^ 2 * hw ^ 200 := by rw [h2]; ring

/-! ## The layout-independent small terms -/

theorem hybBeta_le' {L : V5zCore.Layout} (hN : nLeaves L ≤ 2 ^ 23) :
    hybBeta KeccakState (nLeaves L) 3 pE (2 ^ 1344) ≤ hw ^ 871 := by
  unfold hybBeta
  have hN' : (nLeaves L : ℝ≥0∞) ≤ 2 ^ 23 := natCast_le_pow hN
  generalize (nLeaves L : ℝ≥0∞) = a at hN' ⊢
  simp only [card_keccakState, Nat.cast_pow, Nat.cast_ofNat, V5z.FlagStep.pE_eq, inv_two_pow]
  have h3 : (3 : ℝ≥0∞) * hw ^ 1600 ≤ hw ^ 896 :=
    (c_mul_hw_le 1598 2 (by norm_num)).trans (hw_le (by norm_num))
  have h3' : hw ^ 1344 ≤ hw ^ 896 := hw_le (by norm_num)
  have e : (2 : ℝ≥0∞) ^ 23 * hw ^ 896 = hw ^ 873 := two_pow_mul_hw' 873 23
  calc _ ≤ (2 : ℝ≥0∞) ^ 23 * (hw ^ 896 + hw ^ 896) + 2 ^ 23 * (hw ^ 896 + hw ^ 896) :=
        add_le_add (mul_le_mul' hN' (add_le_add le_rfl h3)) (mul_le_mul' hN' (add_le_add h3 h3'))
    _ = 2 ^ 2 * (2 ^ 23 * hw ^ 896) := by ring
    _ = 2 ^ 2 * hw ^ (871 + 2) := by rw [e]
    _ = hw ^ 871 := two_pow_mul_hw' 871 2

/-- **The leaves' collisions**: `4 εcoll L qp ≤ S`. -/
theorem εcoll_le_SN {L : V5zCore.Layout} (hN : nLeaves L ≤ 2 ^ 23) {qp : ℕ} (hqp : qp ≤ N) :
    4 * V5z.EdgeOrder.εcoll L qp ≤ SN N := by
  have h := V5z.EdgeOrder.εcoll_le L hN qp
  have hp : V5zCore.PlainZkTable.pBlock + 8 / 2 ^ 1600 ≤ hw ^ 1087 := by
    rw [V5zCore.PlainZkTable.pBlock, div_eq_mul_inv]
    simp only [inv_two_pow]
    calc hw ^ 1088 + 8 * hw ^ 1600 ≤ hw ^ 1088 + hw ^ 1088 :=
          add_le_add le_rfl ((c_mul_hw_le 1597 3 (by norm_num)).trans (hw_le (by norm_num)))
      _ = 2 ^ 1 * hw ^ (1087 + 1) := by ring
      _ = hw ^ 1087 := two_pow_mul_hw' 1087 1
  have hc : ((nLeaves L * qp : ℕ) : ℝ≥0∞) ≤ 2 ^ 23 * yN N := by
    rw [Nat.cast_mul]; exact mul_le_mul' (natCast_le_pow hN) (cast_le_yN N hqp)
  have h1 : V5z.EdgeOrder.εcoll L qp ≤ yN N * hw ^ 1000 + yN N * hw ^ 1000 := by
    refine h.trans (add_le_add ?_ ?_)
    · rw [inv_two_pow]
      calc hw ^ 1041 ≤ hw ^ 1000 := hw_le (by norm_num)
        _ = 1 * hw ^ 1000 := (one_mul _).symm
        _ ≤ yN N * hw ^ 1000 := mul_le_mul' (one_le_yN N) le_rfl
    · calc _ ≤ 2 ^ 23 * yN N * hw ^ 1087 := mul_le_mul' hc hp
        _ = yN N * (2 ^ 23 * hw ^ (1064 + 23)) := by ring
        _ = yN N * hw ^ 1064 := by rw [two_pow_mul_hw']
        _ ≤ yN N * hw ^ 1000 := mul_le_mul' le_rfl (hw_le (by norm_num))
  calc 4 * V5z.EdgeOrder.εcoll L qp ≤ 4 * (yN N * hw ^ 1000 + yN N * hw ^ 1000) := mul_le_mul' le_rfl h1
    _ = yN N * (8 * hw ^ (997 + 3)) := by ring
    _ ≤ yN N * hw ^ 997 := mul_le_mul' le_rfl (c_mul_hw_le 997 3 (by norm_num))
    _ ≤ SN N := mul_le_mul' le_rfl (hw_le (by norm_num))

theorem calls_le_yN {L : V5zCore.Layout} (hn : L.n ≤ 28) (hqp : V5zCore.PlainZkTable.qp L.n < 2 ^ 46) {q c : ℕ}
    (hq : q ≤ N) (hc : c ≤ qpc L.n + qpo L.n) : ((q + c : ℕ) : ℝ≥0∞) ≤ 2 ^ 16 * yN N := by
  have h1 := V5zCore.PlainZkTable.qpc_add_qpo_le hn
  have h2 : q + c ≤ N + 2 ^ 46 := by omega
  calc ((q + c : ℕ) : ℝ≥0∞) ≤ ((N + 2 ^ 46 : ℕ) : ℝ≥0∞) := Nat.cast_le.2 h2
    _ = (N : ℝ≥0∞) + 2 ^ 16 * 2 ^ 30 := by push_cast; ring
    _ ≤ 2 ^ 16 * (N : ℝ≥0∞) + 2 ^ 16 * 2 ^ 30 :=
        add_le_add (le_mul_of_one_le_left' (by norm_num)) le_rfl
    _ = 2 ^ 16 * yN N := by ring

/-- **The Merkle hybrid's calls**: `2 (q + qpc n + qpo n) β ≤ S`. -/
theorem hyb_le_SN {L : V5zCore.Layout} (hN : nLeaves L ≤ 2 ^ 23) (hn : L.n ≤ 28)
    (hqp : V5zCore.PlainZkTable.qp L.n < 2 ^ 46) {q : ℕ} (hq : q ≤ N) :
    2 * ((q + qpc L.n + qpo L.n : ℕ) * hybBeta KeccakState (nLeaves L) 3 pE (2 ^ 1344)) ≤ SN N := by
  have hc : ((q + qpc L.n + qpo L.n : ℕ) : ℝ≥0∞) ≤ 2 ^ 16 * yN N := by
    rw [Nat.add_assoc]; exact calls_le_yN N hn hqp hq le_rfl
  calc _ ≤ 2 * (2 ^ 16 * yN N * hw ^ 871) := mul_le_mul' le_rfl (mul_le_mul' hc (hybBeta_le' hN))
    _ = yN N * (2 ^ 17 * hw ^ (854 + 17)) := by ring
    _ = yN N * hw ^ 854 := by rw [two_pow_mul_hw']
    _ ≤ SN N := mul_le_mul' le_rfl (hw_le (by norm_num))

/-- **`FlagStep`'s error**: `εFlag L M ≤ S` for `M ≤ N`. -/
theorem εFlag_le_SN {L : V5zCore.Layout} (hN : nLeaves L ≤ 2 ^ 23) (hn : L.n ≤ 28)
    (hqp : V5zCore.PlainZkTable.qp L.n < 2 ^ 46) {M : ℕ} (hM : M ≤ N) :
    V5z.FlagStep.εFlag L M ≤ SN N := by
  unfold V5z.FlagStep.εFlag
  have hl : V5zCore.PlainZkTable.leafBound (nLeaves L) ≤ yN N * hw ^ 182 := by
    refine (V5zCore.PlainZkTable.leafBound_le hN).trans ?_
    rw [inv_two_pow]
    calc hw ^ 1041 ≤ hw ^ 182 := hw_le (by norm_num)
      _ = 1 * hw ^ 182 := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (one_le_yN N) le_rfl
  have hc : ((nLeaves L * M : ℕ) : ℝ≥0∞) ≤ 2 ^ 23 * yN N := by
    rw [Nat.cast_mul]; exact mul_le_mul' (natCast_le_pow hN) (cast_le_yN N hM)
  have h2 : ((nLeaves L * M : ℕ) : ℝ≥0∞) * V5zCore.PlainZkTable.pBlock ≤ yN N * hw ^ 182 := by
    rw [V5zCore.PlainZkTable.pBlock, inv_two_pow]
    calc _ ≤ 2 ^ 23 * yN N * hw ^ 1088 := mul_le_mul' hc le_rfl
      _ = yN N * (2 ^ 23 * hw ^ (1065 + 23)) := by ring
      _ = yN N * hw ^ 1065 := by rw [two_pow_mul_hw']
      _ ≤ _ := mul_le_mul' le_rfl (hw_le (by norm_num))
  have h3 : 2 * ((nLeaves L * 4 * M : ℕ) : ℝ≥0∞) / 2 ^ 1600 ≤ yN N * hw ^ 182 := by
    rw [div_eq_mul_inv, inv_two_pow]
    have hc4 : ((nLeaves L * 4 * M : ℕ) : ℝ≥0∞) ≤ 2 ^ 25 * yN N := by
      rw [Nat.cast_mul, Nat.cast_mul, show (2 : ℝ≥0∞) ^ 25 = 2 ^ 23 * 4 by norm_num]
      exact mul_le_mul' (mul_le_mul' (natCast_le_pow hN) (by norm_num)) (cast_le_yN N hM)
    calc _ ≤ 2 * (2 ^ 25 * yN N) * hw ^ 1600 := mul_le_mul' (mul_le_mul' le_rfl hc4) le_rfl
      _ = yN N * (2 ^ 26 * hw ^ (1574 + 26)) := by ring
      _ = yN N * hw ^ 1574 := by rw [two_pow_mul_hw']
      _ ≤ _ := mul_le_mul' le_rfl (hw_le (by norm_num))
  have h4 : ((M + qpc L.n : ℕ) : ℝ≥0∞) * hybBeta KeccakState (nLeaves L) 3 pE (2 ^ 1344) ≤
      yN N * hw ^ 182 := by
    calc _ ≤ 2 ^ 16 * yN N * hw ^ 871 :=
          mul_le_mul' (calls_le_yN N hn hqp hM (Nat.le_add_right _ _)) (hybBeta_le' hN)
      _ = yN N * (2 ^ 16 * hw ^ (855 + 16)) := by ring
      _ = yN N * hw ^ 855 := by rw [two_pow_mul_hw']
      _ ≤ _ := mul_le_mul' le_rfl (hw_le (by norm_num))
  calc _ ≤ yN N * hw ^ 182 + yN N * hw ^ 182 + yN N * hw ^ 182 + yN N * hw ^ 182 :=
        add_le_add (add_le_add (add_le_add hl h2) h3) h4
    _ = yN N * (2 ^ 2 * hw ^ (180 + 2)) := by ring
    _ = SN N := by rw [two_pow_mul_hw']

/-! ## The coins' terms -/

/-- `(a + c) 2^-(180 + k) ≤ S` for `a ≤ N`, `c ≤ 2^30`. -/
theorem lin_le_SN {a c : ℕ} (k : ℕ) (h : a ≤ N) (hc : c ≤ 2 ^ 30) :
    ((a : ℝ≥0∞) + c) * hw ^ (180 + k) ≤ SN N :=
  mul_le_mul' (add_le_add (by exact_mod_cast h) (by exact_mod_cast hc)) (hw_le (by omega))

/-- `(a + b + c) 2^-181 ≤ S` for `a, b ≤ N`, `c ≤ 2^29`. -/
theorem lin2_le_SN {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    ((a : ℝ≥0∞) + b + 2 ^ 29) * ((2 : ℝ≥0∞) ^ 181)⁻¹ ≤ SN N := by
  have h : (a : ℝ≥0∞) + b + 2 ^ 29 ≤ 2 * yN N := by
    have : a + b + 2 ^ 29 ≤ 2 * (N + 2 ^ 30) := by omega
    calc (a : ℝ≥0∞) + b + 2 ^ 29 = ((a + b + 2 ^ 29 : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ((2 * (N + 2 ^ 30) : ℕ) : ℝ≥0∞) := Nat.cast_le.2 this
      _ = 2 * yN N := by push_cast; ring
  rw [inv_two_pow]
  calc _ ≤ 2 * yN N * hw ^ 181 := mul_le_mul' h le_rfl
    _ = yN N * (2 ^ 1 * hw ^ (180 + 1)) := by ring
    _ = SN N := by rw [two_pow_mul_hw']

/-- **The rest's grinding** at `n` variables: `εrest n q₁ (qp + 2^height n + n) ≤ Z`. -/
theorem εrest_le_ZN {n : ℕ} (hn : 2 ^ height n + n + kP1 n + 3 ≤ 2 ^ 29) {q₁ qp : ℕ} (hq₁ : q₁ ≤ N)
    (hqp : qp ≤ N) : εrest n q₁ (qp + 2 ^ height n + n) ≤ ZN N := by
  refine (εrest_le n q₁ _).trans ?_
  generalize 2 ^ height n = H at hn ⊢
  have h1 : (q₁ : ℝ≥0∞) + kP1 n + 3 ≤ yN N := by
    have : q₁ + kP1 n + 3 ≤ N + 2 ^ 30 := by omega
    calc (q₁ : ℝ≥0∞) + kP1 n + 3 = ((q₁ + kP1 n + 3 : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ((N + 2 ^ 30 : ℕ) : ℝ≥0∞) := Nat.cast_le.2 this
      _ = yN N := by push_cast; ring
  have h2 : (((qp + H + n + q₁ + kP1 n : ℕ) : ℝ≥0∞) + 2) ≤ 2 * yN N := by
    have : qp + H + n + q₁ + kP1 n + 2 ≤ 2 * (N + 2 ^ 30) := by omega
    calc (((qp + H + n + q₁ + kP1 n : ℕ) : ℝ≥0∞) + 2) =
        ((qp + H + n + q₁ + kP1 n + 2 : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ((2 * (N + 2 ^ 30) : ℕ) : ℝ≥0∞) := Nat.cast_le.2 this
      _ = 2 * yN N := by push_cast; ring
  unfold pdig
  rw [inv_two_pow]
  calc _ ≤ yN N * (2 * yN N) * 8 * hw ^ 256 := mul_le_mul' (mul_le_mul' (mul_le_mul' h1 h2) le_rfl) le_rfl
    _ = yN N ^ 2 * (16 * hw ^ (252 + 4)) := by ring
    _ ≤ yN N ^ 2 * hw ^ 252 := mul_le_mul' le_rfl (c_mul_hw_le 252 4 (by norm_num))
    _ ≤ ZN N := mul_le_mul' le_rfl (hw_le (by norm_num))

/-- **The root's cost** at `n` variables: `εrootPre n qp ≤ S`. -/
theorem εrootPre_le_SN {n : ℕ} (hn : 2 ^ height n ≤ 2 ^ 30) {qp : ℕ} (hqp : qp ≤ N) :
    εrootPre n qp ≤ SN N := by
  unfold εrootPre
  rw [PcsQuotient.EndToEnd.pmax_eq, inv_two_pow, Nat.cast_add]
  exact lin_le_SN N 12 hqp hn

/-! ## `T` -/

theorem εzT_le_SN {qp : ℕ} (hqp : qp ≤ N) : εzT qp ≤ SN N := by
  refine (εzT_le qp).trans ?_
  rw [inv_two_pow]
  have := lin_le_SN N 5 hqp (c := 2 ^ 24) (by norm_num)
  rw [Nat.cast_pow, Nat.cast_ofNat] at this
  exact this

theorem εPT_le_SN {q₁ qp : ℕ} (hq₁ : q₁ ≤ N) (hqp : qp ≤ N) :
    εPT q₁ qp ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + SN N :=
  (εPT_le q₁ qp).trans (add_le_add le_rfl (lin2_le_SN N hq₁ hqp))

theorem εCT_le_SN {q₁ qp : ℕ} (hq₁ : q₁ ≤ N) (hqp : qp ≤ N) :
    εCT q₁ qp ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 3 * SN N + ZN N := by
  refine (εCT_le q₁ qp).trans ?_
  have hz : εz tLayout.n qp ≤ SN N := by rw [εz_T]; exact εzT_le_SN N hqp
  have hr : εrootPre tLayout.n qp ≤ SN N :=
    εrootPre_le_SN N (by rw [show tLayout.n = 28 from rfl, height_28]; norm_num) hqp
  have he : εrest tLayout.n q₁ (qp + 2 ^ height tLayout.n + tLayout.n) ≤ ZN N :=
    εrest_le_ZN N (by rw [show tLayout.n = 28 from rfl, height_28]; norm_num [kP1]) hq₁ hqp
  calc _ ≤ (SN N + SN N + ZN N) + (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + SN N) :=
        add_le_add (add_le_add (add_le_add hz hr) he) (add_le_add le_rfl (lin2_le_SN N hq₁ hqp))
    _ = _ := by ring

/-- **`εOneT` in closed form**: `εOneT N ≤ (N + 2) 2^-122 + (N + 2^30)² 2^-200`. -/
theorem εOneT_le : εOneT N ≤ ((N : ℝ≥0∞) + 2) * ((2 : ℝ≥0∞) ^ 122)⁻¹ + yN N ^ 2 * ((2 : ℝ≥0∞) ^ 200)⁻¹ := by
  unfold εOneT εcutT
  simp only [ENNReal.iSup_add]
  refine iSup_le fun q₁ ↦ iSup_le fun q ↦ iSup_le fun qp ↦ ?_
  have hNT : nLeaves tLayout ≤ 2 ^ 23 := by rw [V5zCore.PlainZkTable.nLeaves_tLayout]
  by_cases hs : q₁ ≤ q ∧ q + qp ≤ N
  swap
  · rw [iSup_neg hs, bot_eq_zero, zero_add]
    refine (εFlag_le_SN N hNT (by decide) V5zCore.PlainZkTable.qp_28_lt le_rfl).trans ((SN_le N).trans ?_)
    simp only [inv_two_pow]
    exact le_add_left (mul_le_mul' le_rfl (hw_le (m := 200) (n := 210) (by norm_num)))
  rw [iSup_pos hs]
  obtain ⟨h1, h2⟩ := hs
  have hq₁ : q₁ ≤ N := by omega
  have hqp : qp ≤ N := by omega
  unfold cutT flagC0T
  exact shape_le N hq₁ (εcoll_le_SN N hNT hqp) (hyb_le_SN N hNT (by decide) V5zCore.PlainZkTable.qp_28_lt (by omega))
    (εCT_le_SN N hq₁ hqp) (εPT_le_SN N hq₁ hqp) (by rw [inv_two_pow]; exact hw_le_SN N (by norm_num))
    (εzT_le_SN N hqp) (εFlag_le_SN N hNT (by decide) V5zCore.PlainZkTable.qp_28_lt le_rfl)

/-! ## `W` -/

theorem εzW_le_SN {qp : ℕ} (hqp : qp ≤ N) : εzW qp ≤ SN N := by
  refine (εzW_le qp).trans ?_
  rw [inv_two_pow]
  have := lin_le_SN N 5 hqp (c := 2 ^ 22) (by norm_num)
  rw [Nat.cast_pow, Nat.cast_ofNat] at this
  exact this

theorem εPW_le_SN {q₁ qp : ℕ} (hq₁ : q₁ ≤ N) (hqp : qp ≤ N) :
    εPW q₁ qp ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + SN N :=
  (εPW_le q₁ qp).trans (add_le_add le_rfl (lin2_le_SN N hq₁ hqp))

theorem εCW_le_SN {q₁ qp : ℕ} (hq₁ : q₁ ≤ N) (hqp : qp ≤ N) :
    εCW q₁ qp ≤ 3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + 3 * SN N + ZN N := by
  refine (εCW_le q₁ qp).trans ?_
  have hz : εz wLayout.n qp ≤ SN N := by rw [εz_W]; exact εzW_le_SN N hqp
  have hr : εrootPre wLayout.n qp ≤ SN N :=
    εrootPre_le_SN N (by rw [show wLayout.n = 26 from rfl, height_26]; norm_num) hqp
  have he : εrest wLayout.n q₁ (qp + 2 ^ height wLayout.n + wLayout.n) ≤ ZN N :=
    εrest_le_ZN N (by rw [show wLayout.n = 26 from rfl, height_26]; norm_num [kP1]) hq₁ hqp
  calc _ ≤ (SN N + SN N + ZN N) + (3 * ((2 : ℝ≥0∞) ^ 128)⁻¹ + SN N) :=
        add_le_add (add_le_add (add_le_add hz hr) he) (add_le_add le_rfl (lin2_le_SN N hq₁ hqp))
    _ = _ := by ring

/-- **`εOneW` in closed form**: `εOneW N ≤ (N + 2) 2^-122 + (N + 2^30)² 2^-200`. -/
theorem εOneW_le : εOneW N ≤ ((N : ℝ≥0∞) + 2) * ((2 : ℝ≥0∞) ^ 122)⁻¹ + yN N ^ 2 * ((2 : ℝ≥0∞) ^ 200)⁻¹ := by
  unfold εOneW εcutW
  simp only [ENNReal.iSup_add]
  refine iSup_le fun q₁ ↦ iSup_le fun q ↦ iSup_le fun qp ↦ ?_
  have hNW : nLeaves wLayout ≤ 2 ^ 21 := by rw [V5zCore.PlainZkTable.nLeaves_wLayout]
  have hNW' : nLeaves wLayout ≤ 2 ^ 23 := hNW.trans (by norm_num)
  by_cases hs : q₁ ≤ q ∧ q + qp ≤ N
  swap
  · rw [iSup_neg hs, bot_eq_zero, zero_add]
    refine (εFlag_le_SN N hNW' (by decide) V5zCore.PlainZkTable.qp_26_lt le_rfl).trans ((SN_le N).trans ?_)
    simp only [inv_two_pow]
    exact le_add_left (mul_le_mul' le_rfl (hw_le (m := 200) (n := 210) (by norm_num)))
  rw [iSup_pos hs]
  obtain ⟨h1, h2⟩ := hs
  have hq₁ : q₁ ≤ N := by omega
  have hqp : qp ≤ N := by omega
  unfold cutW flagC0W
  exact shape_le N hq₁ (εcoll_le_SN N hNW' hqp) (hyb_le_SN N hNW' (by decide) V5zCore.PlainZkTable.qp_26_lt (by omega))
    (εCW_le_SN N hq₁ hqp) (εPW_le_SN N hq₁ hqp) (by rw [inv_two_pow]; exact hw_le_SN N (by norm_num))
    (εzW_le_SN N hqp) (εFlag_le_SN N hNW' (by decide) V5zCore.PlainZkTable.qp_26_lt le_rfl)

end

end V5z.Assemble

/-- info: 'V5z.Assemble.εOneT_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Assemble.εOneT_le

/-- info: 'V5z.Assemble.εOneW_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5z.Assemble.εOneW_le
