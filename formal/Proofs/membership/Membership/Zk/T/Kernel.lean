module

public import Membership.Zk.T.Cancel

/-!
# `T`'s slot constants: (C1), (C2)

`docs/ZK_PLAIN_WHIR.md` §9.1. `T`'s claim reads the slots at `limbCoordinates`
`(c₁, c₂) = (Y² / (1 + Y²), Y / (1 + Y))` (`Spec.Membership.Verifier`), `Y` the generator of `E`
over `K` (`Y³ = Y + 1`):

* **(C1)** `eKap c₁ c₂ = 0` (`eKap_limb`): the `κ`-masks are invisible to the claim; and the slot
  `(0, 0)` is read with a nonzero weight (`fstar_limb`).
* **(C2)** `cTwo 20 y ≠ 0` at every point `y = K.ofBits π`, `π < 2^23`, of level `0`'s domain
  (`cTwo_ofBits_ne_zero`): the `κ`-masks reach every row. `Ŵ_20(y)`, `Ŵ_21(y)` depend on bits
  `20 … 22` of `π` only, through five values of the subspace polynomials at the basis, computed by
  their recursion; clearing the denominators leaves eight cases of `K` arithmetic, evaluated by the
  kernel (`decide +kernel`), as in the previous Lean (`b928045d:formal/legacy/MaskKer/C2.lean`).
-/

@[expose] public section

namespace Membership.Zk.T

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanPcs LeanPcs.Zk LeanPcs.ZkAlg

/-! ## (C1) -/

/-- `Y³ = Y + 1`. -/
theorem ey_cube : Spec.Membership.ey * Spec.Membership.ey * Spec.Membership.ey =
    Spec.Membership.ey + 1 := by
  decide +kernel

theorem one_add_ey_ne_zero : 1 + Spec.Membership.ey ≠ 0 := by decide +kernel

theorem one_add_ey_sq_ne_zero : 1 + Spec.Membership.ey * Spec.Membership.ey ≠ 0 := by
  decide +kernel

theorem ey_ne_zero : Spec.Membership.ey ≠ 0 := by decide +kernel

/-- `2 = 0` in `E`. -/
theorem two_eq_zero_E' : (2 : E) = 0 := CharTwo.two_eq_zero

/-- `T`'s first slot constant. -/
noncomputable def c₁T : E := Spec.Membership.limbCoordinates.1.1

/-- `T`'s second slot constant. -/
noncomputable def c₂T : E := Spec.Membership.limbCoordinates.1.2

theorem c₁T_eq : c₁T = Spec.Membership.ey * Spec.Membership.ey *
    (1 + Spec.Membership.ey * Spec.Membership.ey)⁻¹ := rfl

theorem c₂T_eq : c₂T = Spec.Membership.ey * (1 + Spec.Membership.ey)⁻¹ := rfl

/-- The slot constants, denominators cleared. -/
theorem limb_eqs : c₁T * (1 + Spec.Membership.ey * Spec.Membership.ey) =
      Spec.Membership.ey * Spec.Membership.ey ∧
    c₂T * (1 + Spec.Membership.ey) = Spec.Membership.ey := by
  have h1 := one_add_ey_sq_ne_zero
  have h2 := one_add_ey_ne_zero
  rw [c₁T_eq, c₂T_eq]
  exact ⟨by rw [mul_assoc, inv_mul_cancel₀ h1, mul_one], by rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]⟩

/-- **(C1)**: `κ` is invisible at `T`'s slot constants. -/
theorem eKap_limb : eKap c₁T c₂T = 0 := by
  rw [eKap_eq]
  obtain ⟨e0, e1⟩ := limb_eqs
  set Y := Spec.Membership.ey
  have hY3 := ey_cube
  have hD : ((1 - c₁T) + c₁T * c₂T) * ((1 + Y * Y) * (1 + Y)) = 0 := by
    linear_combination (-(1 + Y) + c₂T * (1 + Y)) * e0 + Y * Y * e1 + hY3 +
      (1 + Y) * two_eq_zero_E'
  exact (mul_eq_zero.1 hD).resolve_right (mul_ne_zero one_add_ey_sq_ne_zero one_add_ey_ne_zero)

/-- The slot `(0, 0)` is read with a nonzero weight at `T`'s slot constants. -/
theorem fstar_limb : eqb c₂T false * eqb c₁T false ≠ 0 := by
  rw [eqb_false, eqb_false]
  obtain ⟨e0, e1⟩ := limb_eqs
  refine mul_ne_zero (fun h ↦ one_ne_zero (α := E) ?_) (fun h ↦ one_ne_zero (α := E) ?_)
  · linear_combination (1 + Spec.Membership.ey) * h + e1
  · linear_combination (1 + Spec.Membership.ey * Spec.Membership.ey) * h + e0

/-! ## The subspace polynomials at the basis, by their recursion -/

/-- `W_i(e_c)` for `c = i, …, 22`, head first (`W_i(e_c) = 0` for `c < i` is dropped). -/
def wTail : ℕ → List K
  | 0 => (List.range 23).map basisVec
  | i + 1 => match wTail i with
    | [] => []
    | p :: rest => rest.map fun w ↦ w * w + p * w

theorem wTail_length : ∀ i, i ≤ 23 → (wTail i).length = 23 - i
  | 0, _ => by simp [wTail]
  | i + 1, h => by
    have ih := wTail_length i (by omega)
    obtain ⟨p, rest, hpr⟩ : ∃ p rest, wTail i = p :: rest := by
      cases hw : wTail i with
      | nil => rw [hw] at ih; simp at ih; omega
      | cons p rest => exact ⟨p, rest, rfl⟩
    simp only [wTail, hpr, List.length_map]
    rw [hpr] at ih
    simp at ih
    omega

theorem vanishingAt_zero_index (a : K) : vanishingAt 0 a = a := by
  simp [vanishingAt]

/-- **The recursion computes the subspace polynomials at the basis.** -/
theorem wTail_getD : ∀ i, i ≤ 22 → ∀ c, i ≤ c → c < 23 →
    (wTail i).getD (c - i) 0 = vanishingAt i (basisVec c)
  | 0, _, c, _, hc => by
    simp [wTail, List.getD_eq_getElem?_getD, hc, vanishingAt_zero_index]
  | i + 1, h, c, hic, hc => by
    have hl := wTail_length i (by omega)
    have h0 := wTail_getD i (by omega) i le_rfl (by omega)
    have h1 := wTail_getD i (by omega) c (by omega) hc
    obtain ⟨p, rest, hpr⟩ : ∃ p rest, wTail i = p :: rest := by
      cases hw : wTail i with
      | nil => rw [hw] at hl; simp at hl; omega
      | cons p rest => exact ⟨p, rest, rfl⟩
    rw [hpr] at hl h0 h1
    simp only [Nat.sub_self, List.getD_cons_zero] at h0
    have hci : c - i = (c - (i + 1)) + 1 := by omega
    rw [hci, List.getD_cons_succ] at h1
    simp only [List.length_cons] at hl
    have hk : c - (i + 1) < rest.length := by omega
    simp only [wTail, hpr]
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      ← List.getD_eq_getElem rest 0 hk, h1, h0, vanishingAt_succ]
    ring

/-! ## Additivity: only bits `20–22` matter -/

theorem vanishingAt_ite (i : ℕ) (b : Bool) (x : K) :
    vanishingAt i (if b then x else 0) = if b then vanishingAt i x else 0 := by
  cases b <;> simp

theorem vanishingAt_ofBits (i π : ℕ) (hπ : π < 2 ^ 23) :
    vanishingAt i (K.ofBits π) =
      ∑ c ∈ Finset.range 23, if π.testBit c then vanishingAt i (basisVec c) else 0 := by
  rw [ofBits_eq_sum hπ]
  let φ : K →+ K :=
    { toFun := vanishingAt i, map_zero' := vanishingAt_zero i, map_add' := vanishingAt_add i }
  have := map_sum φ (fun c ↦ if π.testBit c then basisVec c else 0) (Finset.range 23)
  simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  rw [this]
  exact Finset.sum_congr rfl fun c _ ↦ vanishingAt_ite i _ _

theorem vanishingAt_basisVec_lt {i c : ℕ} (hc : c < i) : vanishingAt i (basisVec c) = 0 :=
  (vanishingAt_eq_zero_iff i _).2
    (Finset.mem_image.2 ⟨2 ^ c, Finset.mem_range.2 (Nat.pow_lt_pow_right (by norm_num) hc), rfl⟩)

/-- `W_i(y)` for `i ≥ 20` from bits `20–22`. -/
theorem vanishingAt_ofBits_top (i π : ℕ) (hi : 20 ≤ i) (hπ : π < 2 ^ 23) :
    vanishingAt i (K.ofBits π) =
      (if π.testBit 20 then vanishingAt i (basisVec 20) else 0) +
        (if π.testBit 21 then vanishingAt i (basisVec 21) else 0) +
          (if π.testBit 22 then vanishingAt i (basisVec 22) else 0) := by
  have hz : ∑ c ∈ Finset.range 20, (if π.testBit c then vanishingAt i (basisVec c) else 0) = 0 :=
    Finset.sum_eq_zero fun c hc ↦ by
      rw [vanishingAt_basisVec_lt (by have := Finset.mem_range.1 hc; omega)]
      simp
  rw [vanishingAt_ofBits i π hπ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, hz,
    zero_add]

/-! ## The eight cases, evaluated -/

/-- `W_20(e_20)`. -/
def wa : K := (wTail 20).getD 0 0
/-- `W_20(e_21)`. -/
def wA1 : K := (wTail 20).getD 1 0
/-- `W_20(e_22)`. -/
def wA2 : K := (wTail 20).getD 2 0
/-- `W_21(e_21)`. -/
def wd : K := (wTail 21).getD 0 0
/-- `W_21(e_22)`. -/
def wD2 : K := (wTail 21).getD 1 0

/-- `W_20(y)` from bits `20–22` of `y`. -/
def wv20 (b20 b21 b22 : Bool) : K :=
  (if b20 then wa else 0) + (if b21 then wA1 else 0) + (if b22 then wA2 else 0)

/-- `W_21(y)` from bits `21`, `22` of `y` (`W_21(e_20) = 0`). -/
def wv21 (b21 b22 : Bool) : K := (if b21 then wd else 0) + (if b22 then wD2 else 0)

/-- `W_20(e_20) W_21(e_21) · c2(y)`, the denominators cleared. -/
def c2Num (b20 b21 b22 : Bool) : K := wa * wd + wa * wv21 b21 b22 + wv20 b20 b21 b22 * wv21 b21 b22

/-- **The eight cases** of (C2), by kernel evaluation. -/
theorem c2Num_ne_zero : ∀ b20 b21 b22 : Bool, c2Num b20 b21 b22 ≠ 0 := by
  decide +kernel

theorem wa_eq : wa = vanishingAt 20 (basisVec 20) := by
  exact wTail_getD 20 (by norm_num) 20 le_rfl (by norm_num)
theorem wA1_eq : wA1 = vanishingAt 20 (basisVec 21) := by
  exact wTail_getD 20 (by norm_num) 21 (by norm_num) (by norm_num)
theorem wA2_eq : wA2 = vanishingAt 20 (basisVec 22) := by
  exact wTail_getD 20 (by norm_num) 22 (by norm_num) (by norm_num)
theorem wd_eq : wd = vanishingAt 21 (basisVec 21) := by
  exact wTail_getD 21 (by norm_num) 21 le_rfl (by norm_num)
theorem wD2_eq : wD2 = vanishingAt 21 (basisVec 22) := by
  exact wTail_getD 21 (by norm_num) 22 (by norm_num) (by norm_num)

/-! ## (C2) -/

/-- **`c2` in closed form**: `1 + Ŵ_21(y) + Ŵ_20(y) Ŵ_21(y)`. -/
theorem cTwo_eq (y : K) :
    cTwo 20 y = 1 + normVanishingAt 21 y + normVanishingAt 20 y * normVanishingAt 21 y := by
  have k00 : kap false false = 1 := rfl
  have k10 : kap true false = 0 := rfl
  have k01 : kap false true = 1 := rfl
  have k11 : kap true true = 1 := rfl
  simp only [cTwo, sum_bool, k00, k10, k01, k11, Bool.false_eq_true, ↓reduceIte]
  ring

/-- **(C2) = (K3a)** on `T`'s domain of level `0`: `⟨X(y), κ⟩ ≠ 0` at every leaf `y = K.ofBits π`,
`π < 2^23`. -/
theorem cTwo_ofBits_ne_zero (π : ℕ) (hπ : π < 2 ^ 23) : cTwo 20 (K.ofBits π) ≠ 0 := by
  intro h
  have ha : vanishingAt 20 (basisVec 20) ≠ 0 := vanishingAt_basisVec_ne_zero (by norm_num)
  have hd : vanishingAt 21 (basisVec 21) ≠ 0 := vanishingAt_basisVec_ne_zero (by norm_num)
  rw [cTwo_eq] at h
  simp only [normVanishingAt] at h
  apply c2Num_ne_zero (π.testBit 20) (π.testBit 21) (π.testBit 22)
  have h20 := vanishingAt_ofBits_top 20 π le_rfl hπ
  have h21 := vanishingAt_ofBits_top 21 π (by norm_num) hπ
  rw [vanishingAt_basisVec_lt (by norm_num : 20 < 21), ← wd_eq, ← wD2_eq] at h21
  rw [← wa_eq, ← wA1_eq, ← wA2_eq] at h20
  rw [← wa_eq, ← wd_eq, h20, h21] at h
  rw [← wa_eq] at ha
  rw [← wd_eq] at hd
  have key : c2Num (π.testBit 20) (π.testBit 21) (π.testBit 22) =
      wa * wd * (1 + wv21 (π.testBit 21) (π.testBit 22) * wd⁻¹ +
        wv20 (π.testBit 20) (π.testBit 21) (π.testBit 22) * wa⁻¹ *
          (wv21 (π.testBit 21) (π.testBit 22) * wd⁻¹)) := by
    unfold c2Num
    field_simp
  rw [key]
  convert mul_zero (wa * wd) using 2
  convert h using 2 <;> simp [wv20, wv21]

/-- info: 'Membership.Zk.T.cTwo_ofBits_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cTwo_ofBits_ne_zero

end Membership.Zk.T

end
