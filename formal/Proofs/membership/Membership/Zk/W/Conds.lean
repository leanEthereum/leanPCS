module

public import Membership.Zk.W.Cancel
import LeanPcs.ToMathlib.List
import Membership.Zk.W.Sep
public import LeanPcs.Zk.Step.LeafEnv
import LeanPcs.Zk.Alg.BadConds
import LeanPcs.Zk.Alg.Interp
import LeanPcs.Field

/-!
# `W`'s conditions outside leanPCS's bad challenges

`wconds_of_not_bad`: for a point that hides the data in `W`'s sense (`wHides`) and challenges with
no coordinate in `K` that are not leanPCS's bad ones (`Bad`), the conditions of `W`'s pruned
cancelling masks (`WConds`) hold. Nothing beyond leanPCS's good challenges is asked of the
challenges (`docs/membership.md` §6.4: (N1′) needs `α_1, α_2 ∉ K`; (N3′) and (N5′)'s triangular
separation needs no `α_b` conjugate to the matching coordinate of the point, and no coordinate `1`);
of the data's point, `wHides` asks two of its first six coordinates outside `K` (the claim's moves
on `2^6` cells, (N2)) and no coordinate `1` (the separating products' `eq(t_b, 0)` factors).
-/

@[expose] public section

namespace Membership.Zk.W

open Spec.Field LeanPcs.Protocol.Whir LeanPcs Spec.LeanPcs LeanPcs.Zk Spec.LeanPcs.Zk LeanPcs.ZkAlg LeanPcs.Field

/-- **A data point hides the data in `W`'s layout**: two of its first six coordinates are outside
`K`, and none of its coordinates is `1`. -/
def wHides {n : ℕ} (p : Vector E n) : Bool :=
  decide (2 ≤ ((p.toList.take 6).filter fun x ↦ !inK x).length) && p.toList.all (· != 1)

/-- A point that hides the data in `W`'s layout hides it in leanPCS's (`n ≥ 11`). -/
theorem hides_of_wHides {n : ℕ} (hn : 11 ≤ n) {p : Vector E n} (h : wHides p = true) :
    hides p = true := by
  have h1 : 2 ≤ ((p.toList.take 6).filter fun x ↦ !inK x).length := by
    simp only [wHides, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  simp only [hides, decide_eq_true_eq]
  refine le_trans h1 (List.Sublist.length_le (List.Sublist.filter _ ?_))
  exact (List.take_sublist_take_left (by omega))

/-- No coordinate of a point that hides the data in `W`'s layout is `1`. -/
theorem ne_one_of_wHides {n : ℕ} {p : Vector E n} (h : wHides p = true) {x : E}
    (hx : x ∈ p.toList) : x ≠ 1 := by
  simp only [wHides, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  exact h.2 x hx

/-- The point of coordinates outside `K` hides the data in `W`'s layout. -/
theorem wHides_hidingPoint {n : ℕ} (hn : 6 ≤ n) : wHides (hidingPoint n) = true := by
  have h : (!inK outsideK) = true := by decide
  have h1 : (outsideK != 1) = true := by decide
  unfold wHides
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp only [hidingPoint, Vector.toList_replicate, List.take_replicate, List.filter_replicate,
      h, ↓reduceIte, List.length_replicate]
    omega
  · simp only [hidingPoint, Vector.toList_replicate, List.all_eq_true, List.mem_replicate]
    rintro x ⟨-, rfl⟩
    exact h1

/-- A list with two elements that satisfy `q` has two positions that do. -/
private theorem exists_two_pos {L : List E} {q : E → Bool} (h : 2 ≤ (L.filter q).length) :
    ∃ i j : ℕ, ∃ (hi : i < L.length) (hj : j < L.length), i ≠ j ∧ q L[i] = true ∧
      q L[j] = true := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    by_cases hx : q x = true
    · rw [List.filter_cons_of_pos hx, List.length_cons] at h
      have h1 : 0 < (L.filter q).length := by omega
      obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos h1
      rw [List.mem_filter] at hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy.1
      exact ⟨0, j + 1, by simp, by simp [hj], by omega, hx, hy.2⟩
    · rw [List.filter_cons_of_neg hx] at h
      obtain ⟨i, j, hi, hj, hij, hqi, hqj⟩ := ih h
      exact ⟨i + 1, j + 1, by simp [hi], by simp [hj], by omega, hqi, hqj⟩

/-- A point that hides the data in `W`'s layout has two distinct coordinates among its first six
outside `K`. -/
theorem exists_two_notK_six {n : ℕ} (hn : 6 ≤ n) (p : Vector E n) (hp : wHides p = true) :
    ∃ b₁ b₂ : Fin 6, b₁ ≠ b₂ ∧ p.toList.getD b₁ 0 ∉ Set.range (algebraMap K E) ∧
      p.toList.getD b₂ 0 ∉ Set.range (algebraMap K E) := by
  have h : 2 ≤ ((p.toList.take 6).filter fun x ↦ !inK x).length := by
    simp only [wHides, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1
  obtain ⟨i, j, hi, hj, hij, hqi, hqj⟩ := exists_two_pos h
  have hlen : (p.toList.take 6).length = 6 := by simp; omega
  have key : ∀ (k : ℕ) (hk : k < (p.toList.take 6).length),
      (!inK (p.toList.take 6)[k]) = true → p.toList.getD k 0 ∉ Set.range (algebraMap K E) := by
    intro k hk hq
    have hk' : k < p.toList.length := by simp at hk ⊢; omega
    rw [List.getD_eq_getElem _ _ hk']
    refine notMem_range_of_inK_eq_false ?_
    simpa [List.getElem_take] using hq
  exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, fun h ↦ hij (by simpa using h), key i hi hqi,
    key j hj hqj⟩

/-- A nonzero `vanishingLane` is a lane that vanishes on the points (as `LeanPcs.Zk.Alg.BadConds`). -/
theorem vanishingLane_mem' {Y : Set K} (h : vanishingLane Y ≠ 0) :
    vanishingLane Y ∈ GQ (hatW lowBits) Y := by
  by_cases hex : ∃ U ∈ GQ (hatW lowBits) Y, U ≠ 0
  · simp only [vanishingLane, hex, ↓reduceDIte]
    exact hex.choose_spec.1
  · exact absurd (by simp [vanishingLane, hex]) h

/-- **(N1′) from the fold challenges**: when every fold challenge is outside `K`, the weights
`eq(α_B, ·)` of the groups of `D` (the first four) span `E` over `K`. -/
theorem spanD_of_notK {α : Fin 6 → E} (hα : ∀ b, α b ∉ Set.range (algebraMap K E)) (x : E) :
    ∃ V : (Fin 5 → Bool) → K, (∀ v, inD v = false → V v = 0) ∧ mleK V (αB α) = x := by
  obtain ⟨V, hV⟩ := lowExt_surjective (r := 2) (e := 5) (by norm_num) (αB α) (b₁ := 0) (b₂ := 1)
    (by decide) (hα _) (hα _) (fun b _ ↦ ne_one_of_notMem (hα _)) x
  refine ⟨lowExt 2 (by norm_num) V, fun v hv ↦ ?_, hV⟩
  by_contra hne
  have h4 : bitsToNat v < 4 := by simpa using lt_of_lowExt_ne_zero hne
  simp [inD, gD, h4] at hv

/-- **The opened rows on `2^12` cells**: lanes of the first `2^12` cells take any values on the
rows `Y` of at most `2^lowBits` opened positions. -/
theorem interp_rowPoints {Q : List ℕ} (hQ : Q.length + 2 ≤ 2 ^ lowBits) {Y : Set K}
    (hY : Y ⊆ rowPoints Q) :
    ∀ t : K → K, ∃ A : (Fin runBits → Bool) → K, ∀ y ∈ Y, laneEval (hatW runBits) A y = t y := by
  refine interp_of_card (by simp only [runBits, lowBits]; omega) (Q.toFinset.image K.ofBits) ?_
    Y ?_
  · calc _ ≤ Q.toFinset.card := Finset.card_image_le
      _ ≤ Q.length := List.toFinset_card_le Q
      _ ≤ 2 ^ lowBits := by omega
      _ ≤ 2 ^ runBits := Nat.pow_le_pow_right (by norm_num) (by simp [lowBits, runBits])
  · rintro y hy
    obtain ⟨q, hq, rfl⟩ := hY hy
    simpa using ⟨q, hq, rfl⟩

/-- **The out-of-domain point on `2^12` cells**: lanes of the first `2^12` cells that vanish on
the rows `Y ⊆ rowPoints Q` reach every value at a point `w` of the coordinates of `z`, none in
`K`, when the rows' vanishing lane is not zero at `z`'s first coordinates: that lane tensored with
a lane of the next three coordinates. -/
theorem odd_of_notK {m : ℕ} (hm : runBits ≤ m) {Q : List ℕ} {Y : Set K} (hY : Y ⊆ rowPoints Q)
    {z : List E} (hz : m ≤ z.length) (hzK : ∀ x ∈ z, inK x = false)
    (h3 : mleK (vanishingLane (rowPoints Q)) (fun b : Fin lowBits ↦ z.getD b 0) ≠ 0)
    (w : Fin m → E) (hw : ∀ b, w b = z.getD b 0) :
    ∀ v : E, ∃ G ∈ GQ (hatW runBits) Y, mleK (lowExt runBits hm G) w = v := by
  have hzK' : ∀ k, k < m → z.getD k 0 ∉ Set.range (algebraMap K E) := fun k hk ↦
    notMem_range_of_inK_eq_false (hzK _ (List.getD_mem (by omega)))
  have hne : vanishingLane (rowPoints Q) ≠ 0 := fun h0 ↦ h3 (by rw [h0]; simp [mleK, mle])
  intro v
  have hU := vanishingLane_mem' hne
  have hU' : vanishingLane (rowPoints Q) ∈ GQ (hatW lowBits) Y := fun y hy ↦ hU y (hY hy)
  obtain ⟨V, hV⟩ := mleK_surjective_of_two (fun b : Fin 3 ↦ z.getD (lowBits + b) 0)
    (b₁ := 0) (b₂ := 1) (by decide) (hzK' (lowBits + 0) (by simp only [runBits] at hm; omega))
    (hzK' (lowBits + 1) (by simp only [runBits] at hm; omega))
    (v / (mleK (vanishingLane (rowPoints Q)) (fun b : Fin lowBits ↦ z.getD b 0) *
      ∏ b : Fin (m - runBits), (1 - z.getD (runBits + b) 0)))
  refine ⟨tensor (vanishingLane (rowPoints Q)) V, ?_, ?_⟩
  · have := tensor_mem_GQ (Whi := fun (i : Fin 3) (y : K) ↦ normVanishingAt (lowBits + i) y)
      hU' V
    rw [hatW_append] at this
    exact this
  · have hprod : ∏ b : Fin (m - runBits), (1 - z.getD (runBits + b) 0) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun b _ ↦ sub_ne_zero.2 (Ne.symm (ne_one_of_notMem
        (hzK' (runBits + b) (by have := b.2; omega))))
    rw [mleK_lowExt]
    have hsplit : (fun b : Fin runBits ↦ w (Fin.castLE hm b)) =
        Fin.append (fun b : Fin lowBits ↦ z.getD b 0)
          (fun b : Fin 3 ↦ z.getD (lowBits + b) 0) := by
      funext b
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;> simp [hw]
    rw [hsplit, mleK_tensor, show mleK V _ = _ from hV]
    have hp' : (∏ b : Fin (m - runBits), (1 - w ⟨runBits + b.val, by omega⟩)) =
        ∏ b : Fin (m - runBits), (1 - z.getD (runBits + b) 0) :=
      Finset.prod_congr rfl fun b _ ↦ by rw [hw]
    rw [hp']
    field_simp

/-- **The conditions of `W`'s pruned cancelling masks hold outside the bad challenges**: for a
point that hides the data in `W`'s layout, fold challenges of level `0` and an out-of-domain point
with no coordinate in `K`, and query positions that give fewer than `2^lowBits` points. -/
theorem wconds_of_not_bad {e : ℕ} (he : 12 ≤ e) (he' : e + 7 ≤ 64) (p : Vector E (e + 5))
    (hp : wHides p = true) (αs z : List E) (hα : αs.length = 6) (hz : z.length = e + 7)
    (hαK : ∀ x ∈ αs, inK x = false) (hzK : ∀ x ∈ z, inK x = false) (Q : List ℕ)
    (hQ : Q.length + 2 ≤ 2 ^ lowBits) (hbad : ¬ Bad p αs z Q) :
    WConds (fun b : Fin 6 ↦ αs.getD b 0) (fun k : Fin (e + 7) ↦ z.getD k 0) (rowPoints Q)
      (fun k : Fin (e + 5) ↦ p.toList.getD k 0) := by
  have hbase := conds_of_not_bad (by omega) he' p (hides_of_wHides (by omega) hp) αs z hα hz
    hαK hzK Q hQ hbad
  have hαK' : ∀ b : Fin 6, αs.getD b 0 ∉ Set.range (algebraMap K E) := fun b ↦
    notMem_range_of_inK_eq_false (hαK _ (List.getD_mem (by have := b.2; omega)))
  have hzK' : ∀ k : Fin (e + 7), z.getD k 0 ∉ Set.range (algebraMap K E) := fun k ↦
    notMem_range_of_inK_eq_false (hzK _ (List.getD_mem (by have := k.2; omega)))
  have hp1 : ∀ k : Fin (e + 5), p.toList.getD k 0 ≠ 1 := fun k ↦
    ne_one_of_wHides hp (List.getD_mem (by simp))
  unfold Bad at hbad
  simp only [not_or, not_exists] at hbad
  obtain ⟨h1, h2, h3⟩ := hbad
  refine ⟨hbase, by simp only [runBits, lowBits]; omega, by simp only [hRunBits]; omega, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact interp_rowPoints hQ subset_rfl
  · -- (N1′)
    exact spanD_of_notK hαK'
  · -- (N2)
    intro x
    obtain ⟨b₁, b₂, hb, h₁, h₂⟩ := exists_two_notK_six (by omega) p hp
    exact lowExt_surjective (r := hRunBits) (by simp only [hRunBits]; omega) _ hb
      (by simpa [pLo] using h₁) (by simpa [pLo] using h₂)
      (fun b _ ↦ by simpa [pLo] using hp1 ⟨b, by omega⟩) x
  · -- (N3′)
    have h := linearIndependent_linePts_restrict (D := 5) (by norm_num)
      (pB fun k : Fin (e + 5) ↦ p.toList.getD k 0) (αB fun b : Fin 6 ↦ αs.getD b 0)
      (fun b ↦ hαK' b.succ) (fun b ↦ hp1 _) h1 (fun v ↦ inG v = true) sepSupp_inG
    convert h using 1
    funext i
    rcases i with i | t <;> rfl
  · exact odd_of_notK _ subset_rfl (by omega) hzK h3 _ fun _ ↦ rfl
  · -- (N5′)
    have h := linearIndependent_linePts_restrict (D := 6) (by norm_num)
      (fun b : Fin 6 ↦ z.getD (e + 1 + b) 0) (fun b : Fin 6 ↦ αs.getD b 0) hαK'
      (fun b ↦ ne_one_of_notMem (hzK' ⟨e + 1 + b, by omega⟩))
      (fun b hc ↦ h2 b (isConjugate_comm hc)) (fun u ↦ inL u = true) sepSupp_inL
    convert h using 1
    funext i
    rcases i with i | t <;> rfl

end Membership.Zk.W

end
