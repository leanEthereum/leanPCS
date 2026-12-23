-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-D; `docs/ZK_PLAIN_WHIR.md` §9.1, (C2) = (K3a);
-- `crates/pcs_claim/src/mask.rs`, `k3a_holds`, `the_layout_constants_meet_k3a`). Built on leanerVM `mumbai`'s
-- (6175f1a0, MIT OR Apache-2.0) subspace polynomials (`vanishingAt_succ`, `vanishingAt_add`, `ofBits_eq_sum`).
import MaskKer.Basic
import LeanVM.Protocol.Whir.Subspace

/-!
# (C2) = (K3a): `⟨X(y), κ⟩ ≠ 0` on `T`'s encoding domain, by kernel evaluation

`c2 y = Σ_f κ_f X_f(y) = 1 + Ŵ_21(y) + Ŵ_20(y) Ŵ_21(y)` (`c2_eq`; `κ = (1, 0, 1, 1)`, `X(y) = (1, Ŵ_20, Ŵ_21,
Ŵ_20 Ŵ_21)(y)`). On the domain points `y = K.ofBits π`, `π < 2^23` (level 0's leaves of `T` at `2^28` words, rate
`1/2`), it is never zero (`c2_ofBits_ne_zero`).

The proof is evaluated by the kernel, nothing assumed: `W_i` is additive (`vanishingAt_add`) and vanishes on
`e_c`, `c < i`, so `W_20(y)`, `W_21(y)` depend on bits `20–22` of `π` only, through the five numbers
`W_20(e_20), W_20(e_21), W_20(e_22), W_21(e_21), W_21(e_22)`. These come from the recursion
`W_{i+1}(a) = W_i(a)^2 + W_i(e_i) W_i(a)` (`vanishingAt_succ`), run on the list `W_i(e_c)`, `c = i … 22`
(`wTail`, `wTail_getD`); clearing the denominators `W_20(e_20)`, `W_21(e_21)` (nonzero,
`vanishingAt_basisVec_ne_zero`) leaves eight cases of `K` arithmetic (`c2Num_ne_zero`, `decide +kernel`).
-/

set_option linter.unusedSectionVars false

namespace V5zCore.MaskKer

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir ZkAlg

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
theorem c2_eq (y : K) : c2 y = 1 + normVanishingAt 21 y + normVanishingAt 20 y * normVanishingAt 21 y := by
  unfold c2 κ prodW Wf
  rw [← Equiv.sum_comp (piFinTwoEquiv (fun _ : Fin 2 ↦ Bool)).symm]
  simp [Fintype.sum_prod_type, Fin.prod_univ_two, piFinTwoEquiv_symm_apply]
  ring

/-- **(C2) = (K3a)** on `T`'s encoding domain: `⟨X(y), κ⟩ ≠ 0` at every level-0 leaf `y = K.ofBits π`,
`π < 2^23`. -/
theorem c2_ofBits_ne_zero (π : ℕ) (hπ : π < 2 ^ 23) : c2 (K.ofBits π) ≠ 0 := by
  intro h
  have ha : vanishingAt 20 (basisVec 20) ≠ 0 := vanishingAt_basisVec_ne_zero (by norm_num)
  have hd : vanishingAt 21 (basisVec 21) ≠ 0 := vanishingAt_basisVec_ne_zero (by norm_num)
  rw [c2_eq] at h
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

end V5zCore.MaskKer

/-! ## Axioms -/

/-- info: 'V5zCore.MaskKer.c2Num_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.MaskKer.c2Num_ne_zero

/-- info: 'V5zCore.MaskKer.c2_ofBits_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms V5zCore.MaskKer.c2_ofBits_ne_zero
