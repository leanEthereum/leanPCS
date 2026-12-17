-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-D; `docs/ZK_PLAIN_WHIR.md` §9.1–9.4; `crates/pcs_claim/src/mask.rs`,
-- `cancel_kernel`, `the_layout_constants_meet_k3a`).
import MaskKer.Construction
import MaskKer.Bridge
import MaskKer.C2
import LeanVM.Protocol.Whir.Subspace

/-!
# Lemma 6 for `T`'s layout: `Cancels` and `BlockFree` (`V5zCore.tLayout`)

`ZK_PLAIN_WHIR.md` §9.3 and §9.4, for `V5zCore.tLayout` (`kerLayout`, `2^28` words) and the view of
`V5zCore.View` (mumbai's honest opening, level 0), at the coins `c` and the data point `p`:

* `kerPoint`'s constants: (C1) `eκ_kerPoint` (`κ` invisible at `T`'s slot coordinates: `1 + Y + Y³ = 0`),
  `fstar_kerPoint` (stage 1's slot read with a nonzero weight), the lane bit `a` at `0` (`pL_kerPoint_zero`);
  (C2) `c2_ofBits_ne_zero` (`MaskKer.C2`, by kernel evaluation);
* **`cancels`**: `KCondsAt c p → tLayout.Cancels c p`, every data difference with `δ(p) = 0` cancelled in the view
  by mask coordinates (`kerLayout.maskOf r`, so in `M`);
* **`blockFree`**: `KCondsBlock c p π → π < 2^23 → π ∉ Q → tLayout.BlockFree c p π`, every first block of the
  unopened leaf `π` made by a mask the view does not see ((V5)).

`KCondsAt c p` is `KConds` at the coins' lane challenges, out-of-domain points and query points; `KCondsBlock c p π`
the same with `π` added to the query points (interpolation and (N4) also at `π`).
-/

set_option linter.unusedSectionVars false

namespace V5zCore.MaskKer

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir ZkAlg

noncomputable section

/-! ## The constants of `T`'s claim point -/

theorem Y_eq_y : V5zCore.Y = y := E.ext fun i ↦ by fin_cases i <;> rfl

theorem Y_cube : V5zCore.Y ^ 3 = V5zCore.Y + 1 := by rw [Y_eq_y]; exact y_pow_three

theorem two_eq_zero_E' : (2 : E) = 0 := CharTwo.two_eq_zero

theorem Y_ne_one : V5zCore.Y ≠ 1 := by
  intro h
  have := Y_cube
  rw [h] at this
  have h1 : (1 : E) = 0 := by linear_combination this + two_eq_zero_E'
  exact one_ne_zero h1

theorem Y_ne_zero : V5zCore.Y ≠ 0 := by
  intro h
  have := Y_cube
  rw [h] at this
  exact one_ne_zero (by linear_combination -this)

theorem one_add_Y_ne_zero : 1 + V5zCore.Y ≠ 0 := by
  intro h
  exact Y_ne_one (by linear_combination h - two_eq_zero_E')

theorem one_add_Y_sq_ne_zero : 1 + V5zCore.Y ^ 2 ≠ 0 := by
  have : 1 + V5zCore.Y ^ 2 = (1 + V5zCore.Y) ^ 2 := by linear_combination (-V5zCore.Y) * two_eq_zero_E'
  rw [this]
  exact pow_ne_zero 2 one_add_Y_ne_zero

theorem pF_kerPoint (p : Fin 25 → E) :
    pF (kerPoint p) = ![V5zCore.Y ^ 2 / (1 + V5zCore.Y ^ 2), V5zCore.Y / (1 + V5zCore.Y)] := by
  funext b
  fin_cases b <;> simp [pF, kerPoint]

theorem pL_kerPoint_zero (p : Fin 25 → E) : pL (kerPoint p) 0 = 0 := by
  simp [pL, kerPoint]

theorem univ_slot : (Finset.univ : Finset Slot) = {![false, false], ![true, false], ![false, true], ![true, true]} := by
  decide

theorem sum_slot {M : Type*} [AddCommMonoid M] (F : Slot → M) :
    ∑ f, F f = F ![false, false] + (F ![true, false] + (F ![false, true] + F ![true, true])) := by
  rw [univ_slot, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

theorem cubeEq_two (p : Fin 2 → E) (a b : Bool) :
    cubeEq p ![a, b] = (if a then p 0 else 1 - p 0) * (if b then p 1 else 1 - p 1) := by
  cases a <;> cases b <;> simp [cubeEq, Fin.prod_univ_two]

theorem eκ_pair (w0 w1 : E) : eκ ![w0, w1] = (1 - w0) * (1 - w1) + (1 - w0) * w1 + w0 * w1 := by
  rw [eκ, sum_slot, cubeEq_two, cubeEq_two, cubeEq_two, cubeEq_two]
  simp [κ]
  ring

theorem eκ_Y (Yv : E) (hY3 : Yv ^ 3 = Yv + 1) (h1 : 1 + Yv ^ 2 ≠ 0) (h2 : 1 + Yv ≠ 0) :
    eκ ![Yv ^ 2 / (1 + Yv ^ 2), Yv / (1 + Yv)] = 0 := by
  rw [eκ_pair]
  set w0 := Yv ^ 2 / (1 + Yv ^ 2)
  set w1 := Yv / (1 + Yv)
  have e0 : w0 * (1 + Yv ^ 2) = Yv ^ 2 := by simp only [w0]; field_simp
  have e1 : w1 * (1 + Yv) = Yv := by simp only [w1]; field_simp
  have hD : ((1 - w0) * (1 - w1) + (1 - w0) * w1 + w0 * w1) * ((1 + Yv ^ 2) * (1 + Yv)) = 0 := by
    linear_combination (-(1 + Yv) + w1 * (1 + Yv)) * e0 + Yv ^ 2 * e1 + hY3 + (1 + Yv) * two_eq_zero_E'
  exact (mul_eq_zero.1 hD).resolve_right (mul_ne_zero h1 h2)

theorem fstar_Y (Yv : E) (h0 : Yv ≠ 0) (h1 : 1 + Yv ^ 2 ≠ 0) (h2 : 1 + Yv ≠ 0) :
    cubeEq ![Yv ^ 2 / (1 + Yv ^ 2), Yv / (1 + Yv)] fstar ≠ 0 := by
  rw [fstar, cubeEq_two]
  simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  set w0 := Yv ^ 2 / (1 + Yv ^ 2)
  set w1 := Yv / (1 + Yv)
  have e0 : w0 * (1 + Yv ^ 2) = Yv ^ 2 := by simp only [w0]; field_simp
  have e1 : w1 * (1 + Yv) = Yv := by simp only [w1]; field_simp
  refine mul_ne_zero (fun h ↦ one_ne_zero (α := E) ?_) (fun h ↦ h0 ?_)
  · linear_combination (1 + Yv ^ 2) * h + e0
  · rw [← e1, h, zero_mul]

/-- **(C1)**: `κ` is invisible at `T`'s slot coordinates, `⟨e_P, κ⟩ = 0` (`1 + Y + Y³ = 0`). -/
theorem eκ_kerPoint (p : Fin 25 → E) : eκ (pF (kerPoint p)) = 0 := by
  rw [pF_kerPoint]; exact eκ_Y _ Y_cube one_add_Y_sq_ne_zero one_add_Y_ne_zero

/-- Stage 1's slot `fstar = (0, 1)` has a nonzero weight at `T`'s slot coordinates. -/
theorem fstar_kerPoint (p : Fin 25 → E) : cubeEq (pF (kerPoint p)) fstar ≠ 0 := by
  rw [pF_kerPoint]; exact fstar_Y _ Y_ne_zero one_add_Y_sq_ne_zero one_add_Y_ne_zero

/-! ## The conditions at the coins -/

/-- `kerLayout.maskOf r` as a table of `2^28` words. -/
def maskT (r : Fin kerLayout.maskDim → K) : Table 28 := kerLayout.maskOf r

/-- `kerLayout.dataOf δ` as a table of `2^28` words. -/
def dataT (δ : Fin kerLayout.dataDim → K) : Table 28 := kerLayout.dataOf δ

/-- **Lemma 6's conditions at the coins** `c` and the data point `p`: `KConds` at the lane challenges, the
out-of-domain points and the opened leaves' domain points `K.ofBits (c.Q j)`. -/
def KCondsAt {m nq : ℕ} (c : OpenCoins 28 m nq) (p : Fin 25 → E) : Prop :=
  KConds c.α (kerPoint p) c.z fun j ↦ K.ofBits (c.Q j)

/-- **(V5)'s conditions at the leaf `π`**: `KConds` with `π`'s domain point added to the query points. -/
def KCondsBlock {m nq : ℕ} (c : OpenCoins 28 m nq) (p : Fin 25 → E) (π : ℕ) : Prop :=
  KConds c.α (kerPoint p) c.z (Fin.snoc (α := fun _ ↦ K) (fun j ↦ K.ofBits (c.Q j)) (K.ofBits π))

theorem Q_lt {m nq : ℕ} (c : OpenCoins 28 m nq) (j : Fin nq) : (c.Q j : ℕ) < 2 ^ 23 := (c.Q j).isLt

theorem lineV_zero (wx : Fin 20 → E) (wf : Fin 2 → E) (L : Fin 6 → E) : lineV 0 wx wf L = 0 := by
  simp [lineV, phi]

/-- The construction, at the coins, as a table: for a table `t₀` vanishing at the claim point and row targets `τ`,
mask coordinates `r` with the view's `f₁`, its lane line points and its answers zero for `t₀ + maskOf r`, and its
rows as the construction sets them. -/
theorem construct_table {m nq nq' : ℕ} (c : OpenCoins 28 m nq) (p : Fin 25 → E) (Qy : Fin nq' → K)
    (hK : KConds c.α (kerPoint p) c.z Qy) (hc2 : ∀ j, c2 (Qy j) ≠ 0) (t₀ : Table 28)
    (h0 : t₀.eval (kerPoint p) = 0) (τ : K → Lane → K) :
    ∃ r, (∀ x f, f1 c.α (toGrid (t₀ + maskT r)) x f = 0) ∧
      (∀ j u, groupHigh u → rowv (toGrid (t₀ + maskT r)) (Qy j) u = τ (Qy j) u) ∧
      (∀ j, τ (Qy j) = 0 → ∀ u, rowv (toGrid (t₀ + maskT r)) (Qy j) u = 0) ∧
      (∀ w, PlainView.IsClaimPt c (kerPoint p) w → ∀ j < 6,
        lineV (toGrid (t₀ + maskT r)) (pX w) (pF w) (Lpt c.α (pL w) j) = 0) := by
  have h0' : lineV (toGrid t₀) (pX (kerPoint p)) (pF (kerPoint p)) (pL (kerPoint p)) = 0 := by
    rw [← eval_eq]; exact h0
  obtain ⟨ρ, hM, hf, hr1, hr2, hP, hZ⟩ := construct hK (eκ_kerPoint p) (fstar_kerPoint p)
    (pL_kerPoint_zero p) hc2 (toGrid t₀) h0' τ
  obtain ⟨r, hr⟩ := exists_maskOf hM
  have hg : toGrid (t₀ + maskT r) = toGrid t₀ + ρ := by
    rw [toGrid_add, show maskT r = ofGrid ρ from hr, toGrid_ofGrid]
  refine ⟨r, ?_, ?_, ?_, ?_⟩ <;> rw [hg]
  · exact hf
  · exact hr1
  · exact hr2
  · rintro w (rfl | ⟨k, rfl⟩) j hj
    · exact hP j hj
    · exact hZ k j hj

/-- The view's last hypothesis: every lane challenge differs from the claim points' lane coordinates. -/
theorem hα_of {m nq nq' : ℕ} {c : OpenCoins 28 m nq} {p : Fin 25 → E} {Qy : Fin nq' → K}
    (hK : KConds c.α (kerPoint p) c.z Qy) :
    ∀ w, PlainView.IsClaimPt c (kerPoint p) w → ∀ b : Fin 6, c.α b ≠ pL w b := by
  rintro w (rfl | ⟨k, rfl⟩) b
  · exact hK.lineP b
  · exact hK.lineZ k b

/-! ## Lemma 6 and (V5) -/

/-- **Lemma 6** (`ZK_PLAIN_WHIR.md` §9.3) for `T`'s layout: under `KCondsAt c p`, every data difference `δ` with
`δ(p) = 0` is cancelled in the level-0 view by a mask of `M` (`kerLayout.maskOf r`). -/
theorem cancels {m nq : ℕ} (c : OpenCoins 28 m nq) (p : Fin 25 → E) (hK : KCondsAt c p) :
    tLayout.Cancels c p := by
  intro δ hδ
  have h0 : (dataT δ).eval (kerPoint p) = 0 := hδ
  have hc2 : ∀ j, c2 (K.ofBits (c.Q j)) ≠ 0 := fun j ↦ c2_ofBits_ne_zero _ (Q_lt c j)
  obtain ⟨r, hf, -, hr2, hline⟩ := construct_table c p _ hK hc2 (dataT δ) h0 (fun _ _ ↦ 0)
  exact ⟨r, view_eq_zero c (kerPoint p) (dataT δ + maskT r) hf (fun j u ↦ hr2 j rfl u) hline (hα_of hK)⟩

/-- `K.ofBits` is injective on words below `2^64`. -/
theorem ofBits_ne {a b : ℕ} (ha : a < 2 ^ 23) (hb : b < 2 ^ 23) (h : a ≠ b) : K.ofBits a ≠ K.ofBits b :=
  fun e ↦ h (ofBits_injOn (show a < 2 ^ 64 from lt_trans ha (by norm_num))
    (show b < 2 ^ 64 from lt_trans hb (by norm_num)) e)

/-- **(V5)'s construction** (`ZK_PLAIN_WHIR.md` §9.4) for `T`'s layout: at a leaf `π` that is not opened, every
first block (`17` words: lanes `63 … 47`, groups `≥ 23`) is made by a mask of `M` the view does not see. -/
theorem blockFree {m nq : ℕ} (c : OpenCoins 28 m nq) (p : Fin 25 → E) (π : ℕ) (hK : KCondsBlock c p π)
    (hπ : π < 2 ^ 23) (hQ : ∀ j, (c.Q j : ℕ) ≠ π) : tLayout.BlockFree c p π := by
  classical
  intro τb
  set Qy : Fin (nq + 1) → K := Fin.snoc (α := fun _ ↦ K) (fun j ↦ K.ofBits (c.Q j)) (K.ofBits π) with hQy
  let τ : K → Lane → K := fun y u ↦
    if h : y = K.ofBits π ∧ 47 ≤ bitsToNat u then τb ⟨63 - bitsToNat u, by omega⟩ else 0
  have hc2 : ∀ j, c2 (Qy j) ≠ 0 := fun j ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rw [hQy, Fin.snoc_last]; exact c2_ofBits_ne_zero π hπ
    · rw [hQy, Fin.snoc_castSucc]; exact c2_ofBits_ne_zero _ (Q_lt c j)
  obtain ⟨r, hf, hr1, hr2, hline⟩ := construct_table c p Qy hK hc2 0 (by simp [Table.eval]) τ
  have hz : (0 : Table 28) + maskT r = maskT r := zero_add _
  rw [hz] at hf hr1 hr2 hline
  refine ⟨r, view_eq_zero c (kerPoint p) _ hf (fun j u ↦ ?_) hline (hα_of hK), ?_⟩
  · have h := hr2 (Fin.castSucc j) (by
      funext u
      rw [hQy, Fin.snoc_castSucc]
      simp only [τ, Pi.zero_apply]
      rw [dite_eq_right_of_eq_false (eq_false fun h ↦ ofBits_ne (Q_lt c j) hπ (hQ j) h.1)])
    rw [hQy, Fin.snoc_castSucc] at h
    exact h u
  · funext w
    have hw := w.isLt
    show leaf (maskT r) π (Fin.castLE (by norm_num) w) = τb w
    rw [leaf_eq]
    have hU : (63 - (Fin.castLE (by norm_num) w : Fin 64).val) < 64 := by omega
    have h := hr1 (Fin.last nq) (ZkAlg.bitsOf 6 (63 - (Fin.castLE (by norm_num) w : Fin 64).val))
      (groupHigh_of hU (by simp only [Fin.val_castLE]; omega))
    rw [hQy, Fin.snoc_last] at h
    rw [h]
    have hbits : bitsToNat (ZkAlg.bitsOf 6 (63 - (Fin.castLE (by norm_num) w : Fin 64).val)) = 63 - w.val := by
      rw [bitsToNat_bitsOf hU]; simp
    simp only [τ]
    rw [dite_eq_left_of_eq_true (eq_true ⟨by trivial, by rw [hbits]; omega⟩)]
    congr 1
    ext
    simp only [hbits]
    omega


/-! ## The masks are invisible to every claim through `kerPoint` -/

theorem maskSel_even (r : Fin kerLayout.maskDim → K) (N N0 : ℕ) (hN : N < 2 ^ 28) (hN0 : N0 < 2 ^ 28)
    (hg : N / 2 ^ 23 = N0 / 2 ^ 23) (hx : N % 2 ^ 20 = N0 % 2 ^ 20) (ha : N / 2 ^ 22 % 2 = 0)
    (ha0 : N0 / 2 ^ 22 % 2 = 0) (hf0 : N0 / 2 ^ 20 % 4 = 0) :
    (kerMaskSel ⟨N, hN⟩).elim 0 r = if N / 2 ^ 20 % 4 = 1 then 0 else (kerMaskSel ⟨N0, hN0⟩).elim 0 r := by
  simp only [kerMaskSel, hg, hx, ha, ha0, hf0]
  split_ifs <;> first | rfl | contradiction

/-- A mask's lanes `a = 0` are multiples of `κ`. -/
theorem maskT_even (r : Fin kerLayout.maskDim → K) {u : Lane} (hu : u 0 = false) (x : Pos) (f : Slot) :
    toGrid (maskT r) x f u = κ f * toGrid (maskT r) x slot0 u := by
  have hX := bitsToNat_lt x
  have hF := bitsToNat_lt f
  have hU := bitsToNat_lt u
  have hU2 : bitsToNat u % 2 = 0 := by
    have h := testBit_bitsToNat u 0
    rw [hu] at h
    have h' : (bitsToNat u).testBit 0 = false := h
    rw [Nat.testBit_zero] at h'
    simp at h'
    omega
  have hS : bitsToNat slot0 = 0 := by
    rw [← bitsOf_zero_slot, bitsToNat_bitsOf (by norm_num)]
  have hκ : κ f = if bitsToNat f = 1 then 0 else 1 := by
    conv_lhs => rw [← bitsOf_bitsToNat f]
    split_ifs with h
    · exact slot_one hF h
    · exact slot_ne_one hF h
  rw [hκ]
  show (kerMaskSel (idx x f u)).elim 0 r = _ * (kerMaskSel (idx x slot0 u)).elim 0 r
  have hi : (idx x f u).val = bitsToNat x + 2 ^ 20 * bitsToNat f + 2 ^ 22 * bitsToNat u := rfl
  have hi0 : (idx x slot0 u).val = bitsToNat x + 2 ^ 20 * bitsToNat slot0 + 2 ^ 22 * bitsToNat u := rfl
  rw [hS] at hi0
  norm_num at hX hF hU
  have h := maskSel_even r (idx x f u).val (idx x slot0 u).val (idx x f u).isLt (idx x slot0 u).isLt
    (by rw [hi, hi0]; omega) (by rw [hi, hi0]; omega) (by rw [hi]; omega) (by rw [hi0]; omega)
    (by rw [hi0]; omega)
  have h6 : (idx x f u).val / 2 ^ 20 % 4 = bitsToNat f := by rw [hi]; omega
  rw [h6] at h
  rw [h]
  split_ifs
  · rw [zero_mul]
  · rw [one_mul]

/-- **The masks are invisible to every claim through `kerPoint`** (`V5zCore.Layout.MasksInvisible`): the lanes
`a = 1` by the claim's lane bit `0`, the lanes `a = 0` by (C1). -/
theorem masksInvisible : kerLayout.MasksInvisible := by
  show ∀ (r : Fin kerLayout.maskDim → K) (p : Fin 25 → E), (maskT r).eval (kerPoint p) = 0
  intro r p
  rw [eval_eq]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hu : u 0 = true
  · rw [cubeEq_odd_zero (pL_kerPoint_zero p) hu, zero_mul]
  · have hu' : u 0 = false := by simpa using hu
    have hphi : phi (toGrid (maskT r)) (pX (kerPoint p)) (pF (kerPoint p)) u =
        phi (kapGrid fun x _ ↦ toGrid (maskT r) x slot0 u) (pX (kerPoint p)) (pF (kerPoint p)) u := by
      simp only [phi, kapGrid]
      exact Finset.sum_congr rfl fun f _ ↦ congrArg (cubeEq (pF (kerPoint p)) f * ·)
        (Finset.sum_congr rfl fun x _ ↦ by rw [maskT_even r hu' x f])
    rw [hphi, phi_kapGrid, eκ_kerPoint, zero_mul, mul_zero]

end

end V5zCore.MaskKer
