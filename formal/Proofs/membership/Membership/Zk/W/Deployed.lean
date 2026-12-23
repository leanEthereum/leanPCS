module

public import Membership.Zk.W.Instance

/-!
# `wZkLayout` is `W`'s deployed layout

`w_isWLayout`: `wZkLayout` is `IsWLayout` (`PcsUse.Zk.Layouts`): its table is `Spec.Membership.wTable`
of the data and of masks read at their own positions (`wMaskLow`, `wMaskHigh`), at the deployed
size (`2^26` words, `shortRun = 4096`); its point is `embedPoint`. With the facts of `Instance.lean`
and the bounds (`MembershipErrors`), `W`'s requirement `WLayoutReq` holds (`w_layoutReq`), and one
opening of `W` is zero knowledge (`w_zeroKnowledge`).
-/

@[expose] public section

namespace Membership.Zk.W

open LeanVM LeanVM.Parameters LeanVM.Protocol.Whir LeanPcs LeanPcs.Zk.Masked Spec.Membership

/-- `W`'s short run at the deployed size: `2^(r+3)`, `2^r ≥ 288 + 2` (leanPCS's first-level
queries at `2^26` words). -/
theorem shortRun_w : shortRun (wDataVars + 2) = 4096 := by decide

/-- `D`'s membership by the group's number. -/
theorem partnerDense_contains (g : ℕ) : partnerDense.contains g = gD g := by
  unfold partnerDense gD
  rcases Nat.lt_or_ge g 4 with h | h
  · interval_cases g <;> rfl
  · simp only [List.contains_cons, List.contains_nil, Bool.or_false, decide_eq_false (by omega :
      ¬ g < 4)]
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    omega

/-- `S`'s membership by the group's number. -/
theorem partnerShort_contains (g : ℕ) : partnerShort.contains g = gS g := rfl

/-- A word of `W`'s `h = 0` masks of a lane is the uniform table's word at its own position. -/
theorem wMaskLow_getD (n : ℕ) (masks : Array K) (lane x : ℕ) (hx : x < 2 ^ (inLane n - 1)) :
    (wMaskLow n masks lane).getD x 0 = masks.getD (lane * 2 ^ inLane n + x) 0 := by
  unfold wMaskLow
  simp [Array.getD_eq_getD_getElem?, hx]

/-- A word of `W`'s `h = 1` masks of a lane is the uniform table's word at its own position. -/
theorem wMaskHigh_getD (n : ℕ) (masks : Array K) (lane x : ℕ) (hx : x < 2 ^ (inLane n - 1)) :
    (wMaskHigh n masks lane).getD x 0 =
      masks.getD (lane * 2 ^ inLane n + 2 ^ (inLane n - 1) + x) 0 := by
  unfold wMaskHigh
  simp [Array.getD_eq_getD_getElem?, hx]

/-- A word of a vector's array. -/
theorem vector_getD {m : ℕ} (v : Vector K m) (k : ℕ) (hk : k < m) : v.toArray.getD k 0 = v[k] := by
  simp [Array.getD_eq_getD_getElem?, hk]

/-- Words of a vector at equal positions are equal. -/
theorem vget_congr {m : ℕ} (v : Vector K m) {a b : ℕ} (h : a = b) (ha : a < m) (hb : b < m) :
    v[a] = v[b] := by
  subst h; rfl

/-- **`W`'s table is `wTable`**: the table of the data and the pruned masks, word by word, is
`Spec.Membership.wTable` of the data and of the masks read at their own positions. -/
theorem w_table (data : Vector K (2 ^ wDataVars)) (masks : Vector K (2 ^ (wDataVars + 2))) :
    (LeanPcs.Zk.table data (pruneW masks)).toArray =
      wTable (wDataVars + 2) data.toArray (wMaskLow (wDataVars + 2) masks.toArray)
        (wMaskHigh (wDataVars + 2) masks.toArray) := by
  have hn : wDataVars = 24 := rfl
  have hrun : shortRun (wDataVars + 2) = 4096 := shortRun_w
  have hd : inLane (wDataVars + 2) = 20 := rfl
  have hxl : ∀ y, y < 524288 → y < 2 ^ (inLane (wDataVars + 2) - 1) := fun y hy ↦ by
    rw [hd]; norm_num; omega
  have hk : ∀ k, k < 67108864 → k < 2 ^ (wDataVars + 2) := fun k hk ↦ by rw [hn]; norm_num; omega
  apply Array.ext
  · simp [wTable, hn]
  · intro i h1 h2
    have hi : i < 67108864 := by simpa [hn] using h1
    obtain ⟨lane, x, hx, rfl⟩ : ∃ lane x, x < 1048576 ∧ i = x + 1048576 * lane :=
      ⟨i / 1048576, i % 1048576, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div i _).symm⟩
    have hlane : lane < 64 := by omega
    have e1 : (x + 1048576 * lane) / 1048576 = lane := by omega
    have e2 : (x + 1048576 * lane) % 1048576 = x := by omega
    have e3 : (x + 1048576 * lane) % 524288 = x % 524288 := by omega
    have e4 : (x + 1048576 * lane) / 524288 % 2 = x / 524288 := by omega
    have hlb : (2 : ℕ) ^ (Zk.lowBits + 3) = 4096 := rfl
    have hx26 : ∀ y, y < 524288 → y < 2 ^ (inLane 26 - 1) := fun y hy ↦ by
      rw [show inLane 26 - 1 = 19 from rfl]; norm_num; omega
    have h20 : (2 : ℕ) ^ inLane 26 = 1048576 := rfl
    have h19 : (2 : ℕ) ^ (inLane 26 - 1) = 524288 := rfl
    have hmin : min 4096 524288 = 4096 := rfl
    have hidx : lane * 1048576 + x = x + 1048576 * lane := by rw [Nat.add_comm, Nat.mul_comm]
    simp only [Vector.getElem_toArray, LeanPcs.Zk.table, Vector.getElem_ofFn, pruneW, wTable,
      Array.getElem_ofFn, LeanPcs.Zk.dataWord, wOn, partnerDense_contains, partnerShort_contains,
      Fin.getElem_fin, hrun, hd]
    norm_num only [e1, e2, e3, e4, hn]
    have hlow : x < 524288 → masks[x + 1048576 * lane] = (wMaskLow 26 masks.toArray lane).getD x 0 :=
      fun hxh ↦ by
        rw [wMaskLow_getD 26 masks.toArray lane x (hx26 x hxh), h20,
          vector_getD masks _ (hk _ (by omega))]
        exact vget_congr masks hidx.symm _ _
    have hhigh : ¬ x < 524288 →
        masks[x + 1048576 * lane] = (wMaskHigh 26 masks.toArray lane).getD (x - 524288) 0 :=
      fun hxh ↦ by
        rw [wMaskHigh_getD 26 masks.toArray lane _ (hx26 _ (by omega)), h20, h19,
          vector_getD masks _ (hk _ (by omega))]
        exact vget_congr masks (by omega) _ _
    have h10 : (1 == 0) = false := rfl
    have h11 : (1 == 1) = true := rfl
    rcases Nat.mod_two_eq_zero_or_one lane with hp | hp <;> by_cases hxh : x < 524288
    · -- a data lane, `h = 0`: the short run of masks
      have hx2 : x / 524288 = 0 := by omega
      have hxm : x % 524288 = x := Nat.mod_eq_of_lt hxh
      simp only [hp, hx2, hxm, hlb, not_le.mpr hxh, and_false, ↓reduceIte, beq_self_eq_true,
        Bool.true_or, Bool.true_and, decide_eq_true_eq, hxh, hmin]
      by_cases h4 : x < 4096
      · simp only [h4, ↓reduceIte]
        exact hlow hxh
      · simp only [h4, ↓reduceIte]
    · -- a data lane, `h = 1`: the data
      simp only [hp, not_lt.mp hxh, and_self, ↓reduceIte]
      rw [show x - 524288 + 524288 * (lane / 2) = lane / 2 * 524288 + (x - 524288) by ring,
        ite_eq_right hxh]
    · -- a partner lane, `h = 0`: the short run of masks if the group is in `G`
      have hx2 : x / 524288 = 0 := by omega
      have hxm : x % 524288 = x := Nat.mod_eq_of_lt hxh
      simp only [hp, hx2, hxm, hlb, h10, Bool.false_or, one_ne_zero, false_and, ↓reduceIte, hxh,
        hmin, gG]
      cases hD : gD (lane / 2) <;> cases hS : gS (lane / 2) <;> by_cases h4 : x < 4096 <;>
        simp only [h4, Bool.or_self, Bool.or_true, Bool.true_or, Bool.false_and,
          Bool.true_and, decide_true, decide_false, ↓reduceIte, hRun, Bool.false_eq_true,
          OfNat.ofNat_ne_zero] <;> exact hlow hxh
    · -- a partner lane, `h = 1`: dense in `D`, the first `64` cells in `S`
      have hx2 : x / 524288 = 1 := by omega
      have hxm : x % 524288 = x - 524288 := by omega
      have hlt : x - 524288 < 524288 := by omega
      simp only [hp, hx2, hxm, one_ne_zero, false_and, ↓reduceIte, h11, Bool.true_and, hxh]
      cases hD : gD (lane / 2) <;> cases hS : gS (lane / 2) <;> by_cases h4 : x - 524288 < 64 <;>
        simp only [h4, hlt, Bool.or_self, Bool.or_true, Bool.true_or, Bool.false_and,
          Bool.true_and, decide_true, decide_false, ↓reduceIte, hRun, Bool.false_eq_true,
          OfNat.ofNat_ne_zero] <;> exact hhigh hxh

/-- **`W`'s point is `embedPoint`**: `1` at the top cell coordinate, `0` at the first lane
coordinate, after the first `19` coordinates of the data's point. -/
theorem w_point (p : Vector E wDataVars) : (LeanPcs.Zk.point p).toList = embedPoint p.toList := by
  have hl : p.toList.length = 24 := by rw [Vector.length_toList]; rfl
  have h5 : wDataVars - 5 = 19 := rfl
  have h4 : wDataVars - 4 = 20 := rfl
  have hd : inLane (24 + 2) - 1 = 19 := rfl
  unfold embedPoint
  simp only [hl, hd]
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_append, List.length_take, hl, List.length_cons,
      List.length_nil, List.length_drop]
    rfl
  · intro i h1 h2
    have h2' : i < 26 := by simpa [hl] using h2
    simp only [LeanPcs.Zk.point, Vector.toList_ofFn, List.getElem_ofFn, h5, h4]
    have hw : ∀ k, k < 24 → k < wDataVars := fun k hk ↦ by rw [show wDataVars = 24 from rfl]; exact hk
    rcases lt_or_ge i 19 with h19 | h19
    · have hiw := hw i (by omega)
      simp [h19, hl, Array.getD_eq_getD_getElem?, List.getElem_take, hiw]
    · rcases (show i = 19 ∨ i = 20 ∨ 21 ≤ i by omega) with rfl | rfl | h21
      · simp [hl]
      · simp [hl]
      · have hiw := hw (i - 2) (by omega)
        simp only [show ¬ i < 19 by omega, show i ≠ 19 by omega, show i ≠ 20 by omega,
          ↓reduceIte, Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, hiw,
          getElem?_pos, Option.getD_some]
        rw [List.getElem_append_right (by simp [hl]; omega)]
        simp only [List.length_append, List.length_take, List.length_cons, List.length_nil, hl,
          List.getElem_drop, Vector.getElem_toList]
        exact getElem_congr_idx (by simp; omega)

section Req

attribute [local instance] wZkLayout

/-- **`wZkLayout` is `W`'s deployed layout.** -/
theorem w_isWLayout : IsWLayout where
  valid _ _ := Iff.rfl
  dataLen := rfl
  table data masks := w_table data masks
  point p := w_point p

/-- **`W`'s bad challenges' bounds**: leanPCS's, below `2^-120` and `2^-150`. -/
theorem w_errors : MembershipErrors := by
  show (69 / 2 ^ 192 + 1024 / 2 ^ 256 : ℚ) ≤ 1 / 2 ^ 120 ∧ (2 ^ 36 / 2 ^ 192 : ℚ) ≤ 1 / 2 ^ 150
  constructor <;> norm_num

/-- **What `W`'s layout must satisfy holds** (Lemma 3′): `wZkLayout` is `W`'s deployed layout,
with the facts of leanPCS's zero-knowledge proof and the bounds. -/
theorem w_layoutReq : WLayoutReq :=
  ⟨w_isWLayout, w_facts, w_m2, @w_rare, w_errors⟩

/-- **One opening of `W` in its pruned layout is zero knowledge**: leanPCS's simulator, from the
claim's value, within `zkBound` (at most `3 · 2^-120 + (Q + 2^35)/2^189 + (Q + 2^82)²/2^508`). -/
theorem w_zeroKnowledge :
    ZeroKnowledge zkSimulator zkBound :=
  zeroKnowledge_of_req (.inl w_layoutReq)

/-- info: 'Membership.Zk.W.w_layoutReq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms w_layoutReq

/-- info: 'Membership.Zk.W.w_zeroKnowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms w_zeroKnowledge

end Req

end Membership.Zk.W

end
