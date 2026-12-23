-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Proved
public import Common.FieldLaws
public import Pi1.Sound.Stack

@[expose] public section

/-!
# The row counts the verifier accepts

Round `0`'s range checks (`countZerosE`: for a count `c` of height `r ≤ 31`, `c`'s bits `r + 1 … 31`, and bit `r`
times the bits below) vanish only for counts at most `2^r`: on integers read as the channel reads them (`eK` of a
32-bit word), **`countsFit_of_zeros`** gives `CountsFit`.
-/

namespace Pi1.Ids

open LeanVM.Parameters Spec Spec.Pi1 Pi1.Sound.Code UniSound Pi1.Piop

theorem eK_eq_zero (w : UInt64) : eK w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have := congrArg (fun x : E ↦ x.c0.lane) h
    simpa [eK, eNew] using this
  · rintro rfl
    rfl

/-- `eBits` as integers: bits `s … s + width − 1` of limb `0`. -/
theorem eBits_lane (x : E) (s width : ℕ) (hs : s < 64) (hw : width < 64) :
    (eBits x s width).c0.lane.toNat = x.c0.lane.toNat / 2 ^ s % 2 ^ width := by
  unfold eBits
  have hlt : 2 ^ width < 18446744073709551616 :=
    lt_of_lt_of_eq (Nat.pow_lt_pow_right (by norm_num) hw) (by norm_num)
  have h1le : (1 : UInt64) ≤ (1 : UInt64) <<< width.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_shiftLeft]
    simp [Nat.mod_eq_of_lt hw, Nat.one_shiftLeft, Nat.mod_eq_of_lt hlt, Nat.one_le_two_pow]
  have hm : (((1 : UInt64) <<< width.toUInt64) - 1).toNat = 2 ^ width - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ h1le, UInt64.toNat_shiftLeft]
    simp [Nat.mod_eq_of_lt hw, Nat.one_shiftLeft, Nat.mod_eq_of_lt hlt]
  simp only [show ¬ width ≥ 64 by omega, ↓reduceIte, eK, eNew]
  rw [UInt64.toNat_and, hm, UInt64.toNat_shiftRight, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  simp [Nat.mod_eq_of_lt hs]

theorem eBits_eq_zero (x : E) (s width : ℕ) (hs : s < 64) (hw : width < 64) :
    eBits x s width = 0 ↔ x.c0.lane.toNat / 2 ^ s % 2 ^ width = 0 := by
  have : eBits x s width = eK (eBits x s width).c0.lane := rfl
  rw [this, eK_eq_zero, ← UInt64.toNat_inj, eBits_lane x s width hs hw]
  simp

/-- **One count**: its range checks vanish only if it is at most `2^r`. -/
theorem count_le_of_zeros (x : E) (r : ℕ) (hr : r ≤ 31) (hx : x.c0.lane.toNat < 2 ^ 32)
    (h1 : eBits x (r + 1) 32 = 0) (h2 : eBits x r 1 * eBits x 0 r = 0) : x.c0.lane.toNat ≤ 2 ^ r := by
  set n := x.c0.lane.toNat with hn
  rw [eBits_eq_zero x _ _ (by omega) (by omega), ← hn] at h1
  have hp : 2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
  have hlt : n < 2 ^ (r + 1) := by
    have hq : n / 2 ^ (r + 1) < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hx
    rw [Nat.mod_eq_of_lt hq, Nat.div_eq_zero_iff] at h1
    rcases h1 with h | h
    · exact absurd h (by positivity)
    · exact h
  rcases mul_eq_zero.mp h2 with h | h
  · rw [eBits_eq_zero x _ _ (by omega) (by omega), pow_one, ← hn] at h
    have : n / 2 ^ r < 2 := Nat.div_lt_of_lt_mul (by rw [hp] at hlt; linarith)
    have h0 : n / 2 ^ r = 0 := by
      generalize n / 2 ^ r = q at h this
      omega
    rw [Nat.div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 (by positivity)
    · exact h0.le
  · rw [eBits_eq_zero x _ _ (by omega) (by omega), pow_zero, Nat.div_one, ← hn] at h
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
    have : q < 2 := by
      by_contra hc
      have : 2 ^ r * 2 ≤ 2 ^ r * q := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases q <;> omega

theorem eK_toNat (x : E) (h1 : x.c1 = 0) (h2 : x.c2 = 0) : x = eK x.c0.lane.toNat.toUInt64 := by
  obtain ⟨⟨a⟩, b, c⟩ := x
  simp only at h1 h2
  subst h1 h2
  simp [eK, eNew]
  rfl

/-- **`CountsFit` from round `0`'s range checks**, on integers as the channel reads them. -/
theorem countsFit_of_zeros (S : Shape) (ints : List E) (hlen : ints.length = S.heights.length)
    (hh : ∀ r ∈ S.heights, r ≤ 31) (hint : ∀ x ∈ ints, x.c1 = 0 ∧ x.c2 = 0 ∧ x.c0.lane.toNat < 2 ^ 32)
    (hz : ∀ z ∈ countZerosE S.heights ints, z = 0) : CountsFit S ints := by
  refine ⟨hlen, fun j hj ↦ ?_⟩
  have hx : ints.getD j 0 ∈ ints := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  obtain ⟨h1, h2, h3⟩ := hint _ hx
  have hr : S.heights.getD j 0 ∈ S.heights := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
  have hpair : (S.heights.getD j 0, ints.getD j 0) ∈ S.heights.zip ints := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj, List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp⟩
  have hz1 := hz (eBits (ints.getD j 0) (S.heights.getD j 0 + 1) 32) (List.mem_flatMap.mpr ⟨_, hpair, List.mem_cons_self⟩)
  have hz2 := hz (eBits (ints.getD j 0) (S.heights.getD j 0) 1 * eBits (ints.getD j 0) 0 (S.heights.getD j 0))
    (List.mem_flatMap.mpr ⟨_, hpair, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  exact ⟨_, count_le_of_zeros _ _ (hh _ hr) h3 hz1 hz2, h3, eK_toNat _ h1 h2⟩

/-- **The identity model's counts in range are `Pi1.Sound`'s**, as integers. -/
theorem soundCountsFit (S : Shape) (ints : List E) (h6 : S.heights.length = 6) (h : CountsFit S (ints.take 6)) :
    Pi1.Sound.CountsFit S (Pi1.Sound.countsOf ints) := by
  obtain ⟨hl, hj⟩ := h
  refine ⟨by simp [Pi1.Sound.countsOf] at hl ⊢; omega, fun j hj6 ↦ ?_⟩
  have hjl : j < (ints.take 6).length := by rw [hl, h6]; exact hj6
  obtain ⟨n, hn, hn32, he⟩ := hj j hjl
  have : (Pi1.Sound.countsOf ints).getD j 0 = n := by
    simp only [Pi1.Sound.countsOf, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getD_eq_getElem?_getD] at he
    rw [List.getElem?_eq_getElem hjl] at he ⊢
    simp only [Option.getD_some] at he
    simp only [Option.map_some, Option.getD_some, he, eK, eNew]
    simp
  rw [this]
  exact hn

/-- **Round `0`'s relation**: `Pi1.Sound.RelK` of the words, at the counts as integers. -/
def rel4 (deployment : Security.Pi1.Deployment) : St4 → Stk → Prop := relOfWords (Pi1.Sound.RelK deployment)

theorem not_rel4 (deployment : Security.Pi1.Deployment) (pi : Spec.Bytes) (vals : List E)
    (w : Pi1.Sound.Chain.Words) (h : ¬ Pi1.Sound.RelK deployment pi (Pi1.Sound.countsOf vals) w) :
    ¬ rel4 deployment (pi, vals.take 6) (stk w) :=
  not_relOfWords pi vals w h

end Pi1.Ids

end
