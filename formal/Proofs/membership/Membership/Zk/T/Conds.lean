module

public import Membership.Zk.T.Kernel

/-!
# `T`'s conditions outside leanPCS's bad challenges

leanPCS's bad challenges (`Bad`) are stated for a data point whose last five coordinates are the
lane coordinates; `T`'s data point (`tEmbedPoint`) has its group coordinates at `20 … 24` and an
unused last coordinate. `tShuffle` moves the unused coordinate before the group's, so that leanPCS's
statements read `T`'s point. `tconds_of_not_bad`: for a point that hides the data in `W`'s sense
(`wHides`: two of its first six coordinates outside `K`, none `1`), challenges with no coordinate
in `K` that are not leanPCS's bad ones at the shuffled point, and an out-of-domain point whose slot
coordinates read the `κ`-masks (`eKap ≠ 0`), `T`'s conditions hold.
-/

@[expose] public section

namespace Membership.Zk.T

open LeanVM.Parameters LeanVM.Protocol.Whir LeanPcs LeanPcs.Zk LeanPcs.ZkAlg Membership.Zk.W

variable {d : ℕ}

/-- **`T`'s data point shuffled for leanPCS's statements**: the in-lane coordinates, the unused
last coordinate, then the group's. -/
def tShuffle (p : Vector E (d + 6)) : Vector E (d + 1 + 5) :=
  Vector.ofFn fun i ↦ if i.val < d then p[i.val]'(by omega) else if i.val = d then p[d + 5]
    else p[i.val - 1]'(by omega)

theorem tShuffle_getD_lt (p : Vector E (d + 6)) (k : ℕ) (hk : k < d) :
    (tShuffle p).toList.getD k 0 = p.toList.getD k 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
  simp [tShuffle, hk]

theorem tShuffle_getD_group (p : Vector E (d + 6)) (b : ℕ) (hb : b < 5) :
    (tShuffle p).toList.getD (d + 1 + b) 0 = p.toList.getD (d + b) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
  have h1 : ¬ d + 1 + b < d := by omega
  have h2 : ¬ d + 1 + b = d := by omega
  simp only [tShuffle, Vector.getElem_toList, Vector.getElem_ofFn, h1, h2, ↓reduceIte]
  exact getElem_congr_idx (by omega)

private theorem getD_mem {l : List E} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- **`T`'s conditions hold outside leanPCS's bad challenges** at the shuffled point: for slot
constants with (C1) and a nonzero weight at the slot `(0, 0)`, a point that hides the data in
`W`'s sense, fold challenges of level `0` and an out-of-domain point with no coordinate in `K`,
query positions that give fewer than `2^lowBits` points, (C2) on the rows of level `0`, and an
out-of-domain point that reads the `κ`-masks. -/
theorem tconds_of_not_bad (hd : 12 ≤ d) {c₁ c₂ : E} (hkc : eKap c₁ c₂ = 0)
    (hfs : eqb c₂ false * eqb c₁ false ≠ 0) (p : Vector E (d + 6)) (hp : wHides p = true)
    (αs z : List E) (hα : αs.length = 6) (hz : z.length = d + 1 + 7)
    (hαK : ∀ x ∈ αs, inK x = false) (hzK : ∀ x ∈ z, inK x = false) (Q : List ℕ) (B : ℕ)
    (hQ : Q.length + 2 ≤ 2 ^ lowBits) (hbad : ¬ Bad (tShuffle p) αs z Q)
    (hc2 : ∀ y ∈ rowPoints (inRange B Q), cTwo d y ≠ 0)
    (hkz : eKap (z.getD d 0) (z.getD (d + 1) 0) ≠ 0) :
    TConds c₁ c₂ (fun b : Fin 6 ↦ αs.getD b 0) (fun k : Fin (d + 1 + 7) ↦ z.getD k 0)
      (rowPoints (inRange B Q)) (fun k : Fin (d + 6) ↦ p.toList.getD k 0) := by
  have hαK' : ∀ b : Fin 6, αs.getD b 0 ∉ Set.range (algebraMap K E) := fun b ↦
    notMem_range_of_inK_eq_false (hαK _ (getD_mem (by have := b.2; omega)))
  have hzK' : ∀ k : Fin (d + 1 + 7), z.getD k 0 ∉ Set.range (algebraMap K E) := fun k ↦
    notMem_range_of_inK_eq_false (hzK _ (getD_mem (by have := k.2; omega)))
  have hp1 : ∀ k : Fin (d + 6), p.toList.getD k 0 ≠ 1 := fun k ↦
    ne_one_of_wHides hp (getD_mem (by simp))
  unfold Bad at hbad
  simp only [not_or, not_exists] at hbad
  obtain ⟨h1, h2, h3⟩ := hbad
  have h1' : ∀ b : Fin 5, ¬ IsConjugate (αs.getD (b + 1) 0) (p.toList.getD (d + b) 0) :=
    fun b ↦ by rw [← tShuffle_getD_group p b b.isLt]; exact h1 b
  have hne : vanishingLane (rowPoints Q) ≠ 0 := fun h0 ↦ h3 (by rw [h0]; simp [mleK, mle])
  have hsub : rowPoints (inRange B Q) ⊆ rowPoints Q := fun y ⟨q, hq, hy⟩ ↦
    ⟨q, (List.mem_filter.1 hq).1, hy⟩
  refine ⟨by simp only [runBits, lowBits]; omega, by simp only [hRunBits]; omega, hkc, hfs,
    fun h ↦ hαK' 0 (by rw [show αs.getD (0 : Fin 6) 0 = 0 from h]; exact ⟨0, map_zero _⟩),
    fun b h ↦ h1' b ⟨0, h⟩, fun b h ↦ h2 b ⟨0, h.symm⟩, ?_, hc2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the opened rows on `2^12` cells
    refine interp_of_card (by simp only [runBits, lowBits]; omega) (Q.toFinset.image K.ofBits) ?_
      (rowPoints (inRange B Q)) ?_
    · calc _ ≤ Q.toFinset.card := Finset.card_image_le
        _ ≤ Q.length := List.toFinset_card_le Q
        _ ≤ 2 ^ lowBits := by omega
        _ ≤ 2 ^ runBits := Nat.pow_le_pow_right (by norm_num) (by simp [lowBits, runBits])
    · rintro y hy
      obtain ⟨q, hq, rfl⟩ := hsub hy
      simpa using ⟨q, hq, rfl⟩
  · -- (N1′)
    intro x
    obtain ⟨V, hV⟩ := lowExt_surjective (r := 2) (e := 5) (by norm_num)
      (αB fun b : Fin 6 ↦ αs.getD b 0) (b₁ := 0) (b₂ := 1) (by decide) (hαK' _) (hαK' _)
      (fun b _ ↦ ne_one_of_notMem (hαK' _)) x
    refine ⟨lowExt 2 (by norm_num) V, fun v hv ↦ ?_, hV⟩
    by_contra hne
    have h4 : bitsToNat v < 4 := by simpa using lt_of_lowExt_ne_zero hne
    simp [inD, gD, h4] at hv
  · -- (N2)
    intro x
    obtain ⟨b₁, b₂, hb, h₁, h₂⟩ := exists_two_notK_six (by omega) p hp
    exact lowExt_surjective (r := hRunBits) (by simp only [hRunBits]; omega) _ hb
      (by simpa [qPos] using h₁) (by simpa [qPos] using h₂)
      (fun b _ ↦ by simpa [qPos] using hp1 ⟨b, by omega⟩) x
  · -- (N3′)
    have h := linearIndependent_linePts_restrict (D := 5) (by norm_num)
      (qG fun k : Fin (d + 6) ↦ p.toList.getD k 0) (αB fun b : Fin 6 ↦ αs.getD b 0)
      (fun b ↦ hαK' b.succ) (fun b ↦ hp1 _) h1' (fun v ↦ inG v = true) sepSupp_inG
    convert h using 1
    funext i
    rcases i with i | t <;> rfl
  · -- the out-of-domain point on `2^12` cells
    intro v
    have hU := vanishingLane_mem' hne
    have hU' : vanishingLane (rowPoints Q) ∈ GQ (hatW lowBits) (rowPoints (inRange B Q)) :=
      fun y hy ↦ hU y (hsub hy)
    obtain ⟨V, hV⟩ := mleK_surjective_of_two (fun b : Fin 3 ↦ z.getD (lowBits + b) 0)
      (b₁ := 0) (b₂ := 1) (by decide) (hzK' ⟨lowBits + 0, by simp [lowBits]; omega⟩)
      (hzK' ⟨lowBits + 1, by simp [lowBits]; omega⟩)
      (v / (mleK (vanishingLane (rowPoints Q)) (fun b : Fin lowBits ↦ z.getD b 0) *
        ∏ b : Fin (d - runBits), (1 - z.getD (runBits + b) 0)))
    refine ⟨tensor (vanishingLane (rowPoints Q)) V, ?_, ?_⟩
    · have := tensor_mem_GQ (Whi := fun (i : Fin 3) (y : K) ↦ normVanishingAt (lowBits + i) y)
        hU' V
      rw [hatW_append] at this
      exact this
    · have hprod : ∏ b : Fin (d - runBits), (1 - z.getD (runBits + b) 0) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun b _ ↦ sub_ne_zero.2 (Ne.symm (ne_one_of_notMem
          (hzK' ⟨runBits + b, by have := b.2; omega⟩)))
      rw [mleK_lowExt]
      have hsplit : (fun b : Fin runBits ↦ wPos (fun k : Fin (d + 1 + 7) ↦ z.getD k 0)
          (Fin.castLE (by simp only [runBits, lowBits]; omega) b)) =
          Fin.append (fun b : Fin lowBits ↦ z.getD b 0)
            (fun b : Fin 3 ↦ z.getD (lowBits + b) 0) := by
        funext b
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp [wPos]
      have hU0 : mleK (vanishingLane (rowPoints Q)) (fun b : Fin lowBits ↦ z.getD b 0) ≠ 0 := h3
      rw [hsplit, mleK_tensor, show mleK V _ = _ from hV]
      have hp' : (∏ b : Fin (d - runBits), (1 - wPos (fun k : Fin (d + 1 + 7) ↦ z.getD k 0)
          ⟨runBits + b.val, by omega⟩)) =
          ∏ b : Fin (d - runBits), (1 - z.getD (runBits + b) 0) := rfl
      rw [hp']
      field_simp
  · exact hkz
  · -- (N5′)
    have h := linearIndependent_linePts_restrict (D := 6) (by norm_num)
      (fun b : Fin 6 ↦ z.getD (d + 1 + 1 + b) 0) (fun b : Fin 6 ↦ αs.getD b 0) hαK'
      (fun b ↦ ne_one_of_notMem (hzK' ⟨d + 1 + 1 + b, by omega⟩))
      (fun b hc ↦ h2 b (isConjugate_comm hc)) (fun u ↦ inLT u = true) sepSupp_inLT
    convert h using 1
    funext i
    rcases i with i | t <;> rfl

end Membership.Zk.T

end
