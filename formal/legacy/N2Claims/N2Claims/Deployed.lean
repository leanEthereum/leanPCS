-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-E; `docs/membership/V5Z.md` §2 "Claims", `docs/ZK_PLAIN_WHIR.md` §3, §9).
import MaskBad
import PcsQuotient5.Bridge
import N2Claims.Digits

/-!
# (N2) at v5z's deployed claim points, and `W`'s and `T`'s `BadBound` there

The verifier's claims (`PcsQuotient5.claimsAt5` at the deployed `logRows = 22`, so `h = 23`) put, with
`p_k = w_k(s) / (1 + w_k(s))` (`PcsQuotient5.coords5`):

* **`W`'s witness claim** at `embedPoint (c₀, p₁ … p₂₂, c₂₃)` = `haPoint 26 (wData s c₀ c₂₃)` (`witness_point`): its
  in-lane coordinates `0 … 18` (`MaskHA.pLo`) are `c₀, p₁ … p₁₈`;
* **`T`'s copy claim** at `MaskKer.point 24 (p₀ … p₂₂) ε₀ ε₁ digit kind` = `kerPoint (tData s digit kind)`
  (`copy_point`): its position coordinates `0 … 19` (`MaskKer.pX`) are `p₀ … p₁₉`.

For `s ∉ K`, every `p_k ∉ K` (`N2Claims.coord_wIter_notK`) and every `p_k ≠ 1` (`coord_ne_one`), so:

* `W`'s (N2) in WP-C's form (`wN2`: `H ↦ H(P^in)` onto `E`, from `p₁, p₂ ∉ K`);
* `T`'s `N2At` in its low-support form (`tN2`, by `n2At_of`: `p₁, p₂ ∉ K` among the bits `0–10`, `p₁₁ … p₁₉ ≠ 1`,
  `H = V ⊗ 1_0` with `V` on the bits `0–10`);
* **`wLayout_badBound_claim`, `tLayout_badBound_claim`**: `BadBound 1 nq _ (9 / 2^128)` at the deployed points, for
  `|Q| ≤ 254`, and **`claims_badBound`**: the same read off `claimsAt5`'s claims. The one exception, `s ∈ K`, is
  `2^64` of the `2^192` values of `s` (`card_s_inK`): `2^-128`, which v5z counts in `ε_rev`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace N2Claims

open Finset MaskBad ZkAlg V5zCore V5zCore.MaskKer LeanVM.Parameters LeanVM.Protocol PcsQuotient PcsQuotient5
open scoped ENNReal

noncomputable section

/-! ## The verifier's digits are `w_k` -/

theorem digitsOf_eq (t : E) (n : ℕ) : digitsOf t n = (List.range (n + 1)).map fun k ↦ wIter k t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hl : ((List.range (n + 1)).map fun k ↦ wIter k t).getLastD t = wIter n t := by
      rw [List.range_succ, List.map_append]
      simp
    have e1 : digitsOf t (n + 1) =
        digitsOf t n ++ [(digitsOf t n).getLastD t * (digitsOf t n).getLastD t + (digitsOf t n).getLastD t] := by
      unfold digitsOf
      rw [List.range_succ, List.foldl_append]
      rfl
    rw [e1, ih, hl, List.range_succ (n := n + 1), List.map_append, List.map_singleton, wIter_succ]

theorem wAt5_eq {s : E} {h k : ℕ} (hk : k ≤ h) : wAt5 s h k = wIter k s := by
  unfold wAt5
  rw [digitsOf_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem coords5_eq (s : E) (h : ℕ) : coords5 s h = (List.range h).map fun k ↦ coord (wIter k s) := by
  unfold coords5
  refine List.map_congr_left fun k hk ↦ ?_
  rw [List.mem_range] at hk
  rw [wAt5_eq hk.le]
  rfl

/-! ## The deployed claim points -/

/-- **`W`'s data point** at the deployed size: `c₀`, `p₁ … p₂₂`, `c₂₃`. -/
def wData (s c0 c23 : E) : Fin 24 → E := fun k ↦
  if k.val = 0 then c0 else if k.val = 23 then c23 else coord (wIter k.val s)

theorem wData_ofFn (s c0 c23 : E) :
    List.ofFn (wData s c0 c23) = [c0] ++ ((coords5 s 23).drop 1).take 22 ++ [c23] := by
  rw [coords5_eq]
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.length_ofFn] at h1
    rw [List.getElem_ofFn]
    simp only [wData]
    rcases (show k = 0 ∨ (0 < k ∧ k < 23) ∨ k = 23 by omega) with rfl | ⟨hk0, hk⟩ | rfl
    · simp
    · simp only [show k ≠ 0 by omega, show k ≠ 23 by omega, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_singleton, List.getElem_take, List.getElem_drop, List.getElem_map,
        List.getElem_range]
      congr 2
      omega
    · rw [List.getElem_append_right (by simp)]
      simp

/-- **`W`'s witness claim point is `wLayout.point (wData s c₀ c₂₃)`.** -/
theorem witness_point (s c0 c23 : E) :
    PcsQuotient5.MaskHA.embedPoint ([c0] ++ ((coords5 s 23).drop 1).take 22 ++ [c23]) =
      List.ofFn (wLayout.point (wData s c0 c23)) := by
  rw [← wData_ofFn]
  exact PcsQuotient5.MaskHA.embedPoint_ofFn 26 (by norm_num) _

/-- **`T`'s data point** at the deployed size: `p₀ … p₂₂`, the digit and kind coordinates. -/
def tData (s digit kind : E) : Fin 25 → E := fun k ↦
  if k.val < 23 then coord (wIter k.val s) else if k.val = 23 then digit else kind

theorem tData_23 (s d κ : E) : tData s d κ 23 = d := by simp [tData]

theorem tData_24 (s d κ : E) : tData s d κ 24 = κ := by simp [tData]

/-- **`T`'s copy claim point is `tLayout.point (tData s digit kind)`.** -/
theorem copy_point (s d κ : E) :
    PcsQuotient5.MaskKer.point 24 (coords5 s 23) limbCoordinates.1.1 limbCoordinates.1.2 d κ =
      List.ofFn (tLayout.point (tData s d κ)) := by
  have h1 : coords5 s 23 = List.ofFn fun k : Fin 23 ↦ tData s d κ (Fin.castLE (by omega) k) := by
    rw [coords5_eq]
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      simp [tData, h1]
  have := PcsQuotient5.MaskKer.point_ofFn (tData s d κ)
  rw [tData_23, tData_24] at this
  rw [h1]
  exact this

/-! ## (N2) -/

/-- **`W`'s (N2) at the deployed point**, WP-C's form, for `s ∉ K`: `p₁, p₂ ∉ K`. -/
theorem wN2 {s : E} (hs : ¬ InK K s) (c0 c23 : E) :
    Function.Surjective (fun H : (Fin 19 → Bool) → K ↦ mleK H (MaskHA.pLo (e := 19) (wData s c0 c23))) := by
  have h1 := coord_wIter_notK (K := K) 1 hs
  have h2 := coord_wIter_notK (K := K) 2 hs
  unfold InK at h1 h2
  exact mleK_surjective_of_two _ (b₁ := 1) (b₂ := 2) (by decide)
    (by simpa [MaskHA.pLo, wData] using h1) (by simpa [MaskHA.pLo, wData] using h2)

/-- **`N2At` in its low-support form**: two of the position coordinates `0–10` outside `K` and the coordinates
`11–19` not `1` give, for every `e`, a function `H` below `2^11` with `H(P^in) = e` (`H = V ⊗ 1_0`). -/
theorem n2At_of {p : Fin 25 → E} {b₁ b₂ : Fin 11} (hb : b₁ ≠ b₂)
    (h₁ : ¬ InK K (p (Fin.castLE (by omega) b₁))) (h₂ : ¬ InK K (p (Fin.castLE (by omega) b₂)))
    (hone : ∀ b : Fin 9, p ⟨11 + b.val, by omega⟩ ≠ 1) : N2At p := by
  intro e
  let qlo : Fin 11 → E := fun b ↦ p (Fin.castLE (by omega) b)
  let qhi : Fin 9 → E := fun b ↦ p ⟨11 + b.val, by omega⟩
  have hq : (pX (kerPoint p) : Fin (11 + 9) → E) = Fin.append qlo qhi := by
    funext b
    fin_cases b <;> rfl
  have hc : mleK (zeroInd 9) qhi ≠ 0 := by
    rw [mleK_zeroInd]
    exact cubeEq_false_ne_zero _ hone
  obtain ⟨V, hV⟩ := mleK_surjective_of_two qlo hb h₁ h₂ (e * (mleK (zeroInd 9) qhi)⁻¹)
  simp only at hV
  refine ⟨tensor V (zeroInd 9), ?_, ?_⟩
  · rintro x ⟨b, hb, hxb⟩
    show V _ * zeroInd 9 _ = 0
    have : (fun b' : Fin 9 ↦ x (Fin.natAdd 11 b')) ≠ fun _ ↦ false := by
      intro h
      have := congrFun h ⟨b.val - 11, by omega⟩
      have hb' : (Fin.natAdd 11 (⟨b.val - 11, by omega⟩ : Fin 9) : Fin 20) = b := Fin.ext (by simp; omega)
      rw [hb', hxb] at this
      exact Bool.noConfusion this
    simp only [zeroInd, this, ↓reduceIte, mul_zero]
  · show mleK (tensor V (zeroInd 9)) (pX (kerPoint p) : Fin (11 + 9) → E) = e
    rw [hq, mleK_tensor, hV]
    exact inv_mul_cancel_right₀ hc e

/-- **`T`'s (N2) at the deployed point**, `N2At`, for `s ∉ K`: `p₁, p₂ ∉ K`, `p₁₁ … p₁₉ ≠ 1`. -/
theorem tN2 {s : E} (hs : ¬ InK K s) (d κ : E) : N2At (tData s d κ) := by
  refine n2At_of (b₁ := 1) (b₂ := 2) (by decide) ?_ ?_ fun b ↦ ?_
  · simpa [tData] using coord_wIter_notK (K := K) 1 hs
  · simpa [tData] using coord_wIter_notK (K := K) 2 hs
  · have := b.isLt
    simp only [tData]
    split_ifs <;> first | exact coord_ne_one _ | omega

/-! ## `BadBound` at the deployed claim points -/

/-- **`W`'s `BadBound` at the deployed witness claim point**, `s ∉ K`, `|Q| ≤ 254`: `9 / 2^128`. -/
theorem wLayout_badBound_claim {nq : ℕ} (hq : nq + 1 < 2 ^ 8) {s : E} (hs : ¬ InK K s) (c0 c23 : E) :
    wLayout.BadBound 1 nq (wData s c0 c23) (9 / 2 ^ 128) :=
  wLayout_badBound_deployed hq _ (wN2 hs c0 c23)

/-- **`T`'s `BadBound` at the deployed copy claim point**, `s ∉ K`, `|Q| ≤ 254`: `9 / 2^128`. -/
theorem tLayout_badBound_claim {nq : ℕ} (hq : nq + 1 < 2 ^ 8) {s : E} (hs : ¬ InK K s) (d κ : E) :
    tLayout.BadBound 1 nq (tData s d κ) (9 / 2 ^ 128) :=
  tLayout_badBound_deployed hq _ (tN2 hs d κ)

/-- **Both `BadBound`s at the verifier's claims** (`claimsAt5` at the deployed `logRows`), for `s ∉ K`: the witness
claim's point is `W`'s layout point of a data point at which `W`'s `BadBound` holds with `9 / 2^128`, the copy
claim's `T`'s, likewise. -/
theorem claims_badBound {nq : ℕ} (hq : nq + 1 < 2 ^ 8) {stmt α s t r vals nU nV claims}
    (h : claimsAt5 PcsQuotient.logRows stmt α s t r vals nU nV = some claims) (hs : ¬ InK K s) :
    (∃ pW : Fin wLayout.dv → E, claims.witness.point = List.ofFn (wLayout.point pW) ∧
        wLayout.BadBound 1 nq pW (9 / 2 ^ 128)) ∧
      ∃ pT : Fin tLayout.dv → E, claims.copy.point = List.ofFn (tLayout.point pT) ∧
        tLayout.BadBound 1 nq pT (9 / 2 ^ 128) := by
  have e2 : cellVars PcsQuotient.logRows = 24 := rfl
  unfold claimsAt5 at h
  dsimp only at h
  simp only [e2, Nat.reduceSub] at h
  split_ifs at h with hd
  obtain rfl := Option.some.inj h
  refine ⟨⟨wData s (conicC05 t s) t, witness_point s (conicC05 t s) t, wLayout_badBound_claim hq hs _ _⟩, ?_⟩
  exact ⟨_, copy_point s _ _, tLayout_badBound_claim hq hs _ _⟩

/-- **The exception `s ∈ K`**: `2^64` of the `2^192` values of `s` (`2^-128`). -/
theorem card_s_inK : (open scoped Classical in (univ.filter fun s : E ↦ InK K s).card) = 2 ^ 64 := by
  classical
  have : (univ.filter fun x : E ↦ InK K x) = univ.image (algebraMap K E) := by
    ext x; simp [InK, eq_comm]
  rw [this, card_image_of_injective _ (algebraMap K E).injective, card_univ, card_K]

end

end N2Claims
