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

/-- An admitted shape is `T`'s: `2^(20 + 6)` data words. -/
theorem valid_eq {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) :
    n = 20 + 6 ∧ logInvRate = 1 := hv

/-- **The claim reads the data alone** (C1). -/
theorem t_layoutEval (data : Vector K tDataLen) (masks : Vector K (2 ^ (20 + 1 + 5 + 2)))
    (p : Vector E (20 + 6)) :
    Masked.evalWords (tTab (n := 20 + 1 + 5) data masks) (tPt p).toList =
      Masked.evalWords (tTab (n := 20 + 1 + 5) data (Vector.replicate _ 0)) (tPt p).toList := by
  rw [eval_tTab_point, eval_tTab_point]

/-- The rows of level `0` of `T` are in `T`'s domain, where (C2) holds. -/
theorem c2_inRange (Q : List ℕ) : ∀ y ∈ rowPoints (inRange (2 ^ (20 + 1 + 1 + 1)) Q),
    cTwo 20 y ≠ 0 := by
  rintro y ⟨π, hπ, rfl⟩
  exact cTwo_ofBits_ne_zero π (by simpa [inRange] using (List.mem_filter.1 hπ).2)

/-- **Lemma 6′'s cancelling masks in `T`'s layout.** -/
theorem t_cancel (p : Vector E (20 + 6)) (z : List E) (coins : Masked.Level0Coins)
    (hgood : ZkLayout.good (20 + 6) 1 p z coins) (data : Vector K tDataLen)
    (hdata : ZkLayout.value data p = 0) :
    ∃ masks : Vector K (2 ^ (20 + 6 + 2)),
      Masked.Invisible (20 + 6 + 2) 1 (ZkLayout.point p).toList z coins (ZkLayout.table data masks) := by
  obtain ⟨⟨-, hα, hz, hαK, hzK, hQ, hbad⟩, hw, hkz⟩ := hgood
  have hbad' : ¬ Bad (tShuffle (d := 20) p) coins.alphas z coins.queries := by
    have := hbad 21 rfl
    rwa [show (Masked.Level0Coins.toZk coins).alphas = coins.alphas from rfl, tShuffleN_eq] at this
  have hN := tconds_of_not_bad (d := 20) (by norm_num) eKap_limb fstar_limb p hw coins.alphas z hα
    hz hαK hzK coins.queries (2 ^ (20 + 1 + 1 + 1)) hQ hbad' (c2_inRange _) hkz
  obtain ⟨S, A, hS, hA, hview⟩ := exists_cells_cancelling (R := 1) (by norm_num) coins.queries hN
    (tD (tDataOf data.toArray)) (fun v x'' f₀ f₁ hv ↦ tD_high _ v hv x'' f₀ f₁)
  obtain ⟨masks, hcells⟩ := exists_masks_cells S A hS hA
  have hP : tableEval (tTab (n := 20 + 1 + 5) data masks) (tPointFn c₁T c₂T (qOf p)) = 0 := by
    rw [← multilinearEval_toList, ← tPt_toList]
    exact (t_layoutEval data masks p).trans hdata
  have hv := hview (tTab data masks) (hcells data) hP
  rw [LeanPcs.Zk.ofFn_getD z hz, LeanPcs.Zk.ofFn_getD coins.alphas hα] at hv
  refine ⟨masks, ?_⟩
  rw [show (ZkLayout.point p).toList = _ from tPt_toList p]
  exact invisible_of_zk (LeanPcs.Zk.invisible_of_viewVanishes hα hv)

/-- **Lemma 6′'s row-moving masks in `T`'s layout.** -/
theorem t_moveBlock (p : Vector E (20 + 6)) (z : List E) (coins : Masked.Level0Coins) (leaf : Nat)
    (hgood : ZkLayout.good (20 + 6) 1 p z { coins with queries := leaf :: coins.queries })
    (hleaf : leaf < 2 ^ (20 + 6 - 4 + 1))
    (hq : ∀ q ∈ coins.queries, q < 2 ^ (20 + 6 - 4 + 1) ∧ q ≠ leaf)
    (block : List K) (hblock : block.length = 17) :
    ∃ masks : Vector K (2 ^ (20 + 6 + 2)),
      Masked.Invisible (20 + 6 + 2) 1 (ZkLayout.point p).toList z coins
        (ZkLayout.table (Vector.replicate _ 0) masks) ∧
      ZkLayout.rowBlock (LeanVM.Prover.stackWordFast (20 + 6 + 2) 1
        (ZkLayout.table (Vector.replicate _ 0) masks).toArray leaf) = block := by
  obtain ⟨⟨-, hα, hz, hαK, hzK, hQ, hbad⟩, hw, hkz⟩ := hgood
  have hbad' : ¬ Bad (tShuffle (d := 20) p) coins.alphas z (leaf :: coins.queries) := by
    have := hbad 21 rfl
    rwa [show (Masked.Level0Coins.toZk { coins with queries := leaf :: coins.queries }).alphas =
      coins.alphas from rfl, tShuffleN_eq] at this
  have hin : inRange (2 ^ (20 + 1 + 1 + 1)) (leaf :: coins.queries) = leaf :: coins.queries := by
    refine List.filter_eq_self.2 fun q hq' ↦ ?_
    rcases List.mem_cons.1 hq' with rfl | hq'
    · simpa using hleaf
    · simpa using (hq q hq').1
  have hN := tconds_of_not_bad (d := 20) (by norm_num) eKap_limb fstar_limb p hw coins.alphas z hα
    hz hαK hzK (leaf :: coins.queries) (2 ^ (20 + 1 + 1 + 1)) hQ hbad' (c2_inRange _) hkz
  rw [hin] at hN
  obtain ⟨A, hA, hview⟩ := exists_cells_moving_row (R := 1) (by norm_num) (by norm_num)
    coins.queries leaf hleaf hq hN (fun i : Fin 17 ↦ block.getD i 0)
  obtain ⟨masks, hcells⟩ := exists_masks_cells (fun _ _ _ _ ↦ 0) A (fun _ _ _ _ h ↦ absurd rfl h) hA
  have hc : ∀ x h u, cell (tTab (n := 20 + 1 + 5) (Vector.replicate _ 0) masks) x h u =
      tCells (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) A x h u := fun x h u ↦ by
    rw [hcells, tD_zero]
  obtain ⟨hv, hτ⟩ := hview _ hc
  rw [LeanPcs.Zk.ofFn_getD z hz, LeanPcs.Zk.ofFn_getD coins.alphas hα] at hv
  refine ⟨masks, ?_, ?_⟩
  · rw [show (ZkLayout.point p).toList = _ from tPt_toList p]
    exact invisible_of_zk (LeanPcs.Zk.invisible_of_viewVanishes hα hv)
  have hb : List.ofFn (fun i : Fin 17 ↦ block.getD i 0) = block :=
    List.ext_getElem (by simp [hblock]) fun i _ h2 ↦ by
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
  · exact hτ.trans hb

end Facts

end Membership.Zk.T

end
