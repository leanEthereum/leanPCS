module

public import Membership.Zk.T.Instance

/-!
# The algebra of `T`'s pruned layout (Lemma 6′)

`ZkLayoutFacts` for `tZkLayout`, from `T`'s cells (`Cells.lean`), its conditions outside leanPCS's
bad challenges (`Conds.lean`), its constructions (`Cancel.lean`) and the masks that realize them
(`Table.lean`).
-/

@[expose] public section

namespace Membership.Zk.T

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open LeanPcs LeanPcs.Zk LeanPcs.ZkAlg LeanPcs.Zk.Masked Membership.Zk.W Spec.Membership

section Facts

attribute [local instance] tZkLayout

/-- `T`'s data point as a function. -/
def qOf (p : Vector E (20 + 6)) : Fin (20 + 6) → E := fun k ↦ p.toList.getD k 0

/-- **`T`'s point is `tPointFn`** at `T`'s slot constants. -/
theorem tPt_toList (p : Vector E (20 + 6)) :
    (tPt p).toList = List.ofFn (tPointFn (d := 20) c₁T c₂T (qOf p)) := by
  have hl : p.toList.length = 26 := by simp
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < 28 := by simpa using h1
  simp only [tPt, Vector.toList_ofFn, List.getElem_ofFn, tEmbedPoint, kernelBits_t, tPointFn, qOf]
  rcases lt_or_ge i 20 with h | h
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_append_left, hl]
    rw [Vector.getElem?_eq_getElem (by omega)]; rfl
  · rcases (show i = 20 ∨ i = 21 ∨ i = 22 ∨ 23 ≤ i by omega) with rfl | rfl | rfl | h'
    · simp [List.getD_eq_getElem?_getD, hl, c₁T]
    · simp [List.getD_eq_getElem?_getD, hl, c₂T]
    · simp [List.getD_eq_getElem?_getD, hl]
    · simp only [show ¬ i < 20 by omega, show ¬ i = 20 by omega, show ¬ i = 20 + 1 by omega,
        show ¬ i = 20 + 2 by omega, ↓reduceDIte, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [hl]; omega)]
      simp only [List.length_append, List.length_take, hl, List.length_cons, List.length_nil,
        List.getElem?_take, List.getElem?_drop]
      have : i - (min 20 26 + (2 + 1)) < 25 - 20 := by omega
      simp only [this, ↓reduceIte]
      congr 2
      omega

/-- `T`'s table by cells. -/
theorem cells_tTab (data : Vector K tDataLen) (masks : Vector K (2 ^ (20 + 1 + 5 + 2)))
    (x : Fin (20 + 1) → Bool) (h : Bool) (u : Fin 6 → Bool) :
    cell (tTab (n := 20 + 1 + 5) data masks) x h u =
      tCells (tD (tDataOf data.toArray)) (tS masks.toArray) (tA masks.toArray) x h u := by
  rw [cell_tTab, tWord_eq]

/-- **The claim reads the data alone**: `T`'s table at its point is the data's lanes `a = 0`. -/
theorem eval_tTab_point (data : Vector K tDataLen) (masks : Vector K (2 ^ (20 + 1 + 5 + 2)))
    (p : Vector E (20 + 6)) :
    Masked.evalWords (tTab (n := 20 + 1 + 5) data masks) (tPt p).toList =
      ∑ u : Fin 6 → Bool, cubeEq (fun b ↦ tPointFn (d := 20) c₁T c₂T (qOf p) (laneC b)) u *
        (if u 0 = false then dsAt (tD (tDataOf data.toArray)) (fun _ _ _ _ ↦ 0) u
          (tPointFn (d := 20) c₁T c₂T (qOf p)) else 0) := by
  rw [tPt_toList]
  show multilinearEval _ _ = _
  rw [multilinearEval_toList, tableEval_tCells _ _ _ _ (cells_tTab data masks), tPointFn_d,
    tPointFn_hC, eKap_limb]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  cases hu : u 0
  · simp [dsAt, dsPart, hu]
  · have : cubeEq (fun b ↦ tPointFn (d := 20) c₁T c₂T (qOf p) (laneC b)) u = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [hu, tPointFn_laneC_zero])
    simp [this]

/-- `T`'s data lies in the groups below `25`. -/
theorem tD_high (dt : TData) (v : Fin 5 → Bool) (hv : ¬ bitsToNat v < 25) (x'' : Fin 20 → Bool)
    (f₀ f₁ : Bool) : tD dt v x'' f₀ f₁ = 0 := by
  have h1 : ¬ bitsToNat v < 24 := by omega
  have h2 : ¬ (bitsToNat v = 24 ∧ bitsToNat x'' = 0) := fun h ↦ by omega
  unfold tD TData.word
  simp only [h1, h2, ↓reduceIte, ite_self]

theorem replicate_getD (n i : ℕ) : (Array.replicate n (0 : K))[i]?.getD 0 = 0 := by
  by_cases h : i < n <;> simp [h]

/-- No data, no data words. -/
theorem tD_zero : tD (tDataOf (Vector.replicate tDataLen (0 : K)).toArray) = fun _ _ _ _ ↦ 0 := by
  funext v x'' f₀ f₁
  unfold tD TData.word tDataOf
  simp only [getD_ofFn']
  split_ifs <;> (try simp only [getD_ofFn']) <;> (try split_ifs) <;> (try simp only [getD_ofFn'])
    <;> (try split_ifs) <;> simp [replicate_getD]

/-- **Masks realizing `T`'s cells**: free words `S` and `κ`-masks `A` on the lanes `T`'s pruned
layout masks are the cells of `T`'s table of any data and some masks. -/
theorem exists_masks_cells (S : (Fin 5 → Bool) → (Fin 20 → Bool) → Bool → Bool → K)
    (A : (Fin 6 → Bool) → (Fin 20 → Bool) → K)
    (hS : ∀ v x'' f₀ f₁, S v x'' f₀ f₁ ≠ 0 →
      inD v = true ∨ (inS v = true ∧ bitsToNat x'' < 2 ^ hRunBits))
    (hA : ∀ u x, A u x ≠ 0 → inLT u = true ∧ bitsToNat x < 2 ^ runBits) :
    ∃ masks : Vector K (2 ^ (20 + 1 + 5 + 2)), ∀ (data : Vector K tDataLen) x h u,
      cell (tTab (n := 20 + 1 + 5) data masks) x h u =
        tCells (tD (tDataOf data.toArray)) S A x h u := by
  have hon1 : ∀ (v : Fin 5 → Bool) (x'' : Fin 20 → Bool), (inD v = true ∨
      (inG v = true ∧ bitsToNat x'' < 4096)) → tOn (2 * bitsToNat v + 1) (bitsToNat x'') = true := by
    intro v x'' h
    have h2 : (2 * bitsToNat v + 1) / 2 = bitsToNat v := by omega
    have h3 : (2 * bitsToNat v + 1) % 2 = 1 := by omega
    have hX := bitsToNat_lt x''
    simp only [tOn, h2, h3, tLaneMasked, one_ne_zero, ↓reduceIte, partnerMasked,
      partnerDense_contains, partnerShort_contains, Bool.and_eq_true, decide_eq_true_eq,
      maskedInChunk_t]
    rcases h with h | ⟨h, hx⟩
    · have hg : bitsToNat v < 4 := by simpa [inD, gD] using h
      refine ⟨by simp [gD, hg], ?_⟩
      simp only [hg, ↓reduceIte]; omega
    · refine ⟨by simpa [inG, gG] using h, ?_⟩
      split_ifs <;> omega
  have hon0 : ∀ (v : Fin 5 → Bool) (x'' : Fin 20 → Bool), bitsToNat v < 25 →
      bitsToNat x'' < 4096 → tOn (2 * bitsToNat v) (bitsToNat x'') = true := by
    intro v x'' hv hx
    have h2 : 2 * bitsToNat v / 2 = bitsToNat v := by omega
    have h3 : 2 * bitsToNat v % 2 = 0 := by omega
    simp only [tOn, h2, h3, tLaneMasked, ↓reduceIte, tDataGroups, maskEmptyGroups, Bool.or_false,
      Bool.and_eq_true, decide_eq_true_eq, maskedInChunk_t]
    refine ⟨hv, ?_⟩
    split_ifs <;> omega
  have hW1 : ∀ v x'' f₀ f₁, S v x'' f₀ f₁ + kap f₀ f₁ * A (Fin.cons true v) x'' ≠ 0 →
      tOn (2 * bitsToNat v + 1) (bitsToNat x'') = true := by
    intro v x'' f₀ f₁ hne
    by_cases hs : S v x'' f₀ f₁ = 0
    · have hA' : A (Fin.cons true v) x'' ≠ 0 := by
        intro h0; apply hne; simp [hs, h0]
      obtain ⟨hL, hx⟩ := hA _ _ hA'
      exact hon1 v x'' (.inr ⟨by simpa [inLT] using hL, by simpa [runBits, lowBits] using hx⟩)
    · rcases hS v x'' f₀ f₁ hs with h | ⟨h, hx⟩
      · exact hon1 v x'' (.inl h)
      · refine hon1 v x'' (.inr ⟨by
          have : gS (bitsToNat v) = true := h
          simp [inG, gG, this], by simp [hRunBits] at hx; omega⟩)
  have hμ1 : ∀ v x'', A (Fin.cons false v) x'' ≠ 0 →
      tOn (2 * bitsToNat v) (bitsToNat x'') = true := by
    intro v x'' hne
    obtain ⟨hL, hx⟩ := hA _ _ hne
    exact hon0 v x'' (by simpa [inLT] using hL) (by simpa [runBits, lowBits] using hx)
  obtain ⟨masks, hW, hμ⟩ := exists_masks_T
    (fun v x'' f₀ f₁ ↦ S v x'' f₀ f₁ + kap f₀ f₁ * A (Fin.cons true v) x'')
    (fun v x'' ↦ A (Fin.cons false v) x'') hW1 hμ1
  refine ⟨masks, fun data x h u ↦ ?_⟩
  rw [cells_tTab]
  unfold tCells dsPart
  cases hu : u 0
  · have hu' : Fin.cons false (Fin.tail u) = u := by rw [← hu]; exact Fin.cons_self_tail u
    have hA' : tA masks.toArray u (pos x) = A u (pos x) := by
      have := congrFun (hμ (Fin.tail u)) (pos x)
      rw [hu'] at this
      exact this
    simp only [↓reduceIte, hA']
  · have hu' : Fin.cons true (Fin.tail u) = u := by rw [← hu]; exact Fin.cons_self_tail u
    have hA0 : tA masks.toArray u (pos x) = 0 := by simp [tA, hu]
    simp only [Bool.true_eq_false, ↓reduceIte, hA0, mul_zero, add_zero, hW, hu']

end Facts

end Membership.Zk.T

end
