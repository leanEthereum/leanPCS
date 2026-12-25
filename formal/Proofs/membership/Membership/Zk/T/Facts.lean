module

public import Membership.Zk.T.Instance
import Base.Facts

/-!
# The algebra of `T`'s pruned layout (Lemma 6′)

`ZkLayoutFacts` for `tZkLayout`, from `T`'s cells (`Cells.lean`), its conditions outside leanPCS's
bad challenges (`Conds.lean`), its constructions (`Cancel.lean`) and the masks that realize them
(`Table.lean`).
-/

@[expose] public section

namespace Membership.Zk.T

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Base.Ntt (bitsOf)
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
  · simp only [Nat.reduceAdd, Nat.reduceSub, List.append_assoc, List.cons_append, List.nil_append,
        List.getD_eq_getElem?_getD, List.length_take, hl, Nat.reduceLeDiff, inf_of_le_left, h, List.getElem?_append_left,
        getElem?_pos, List.getElem_take, Vector.getElem_toList, Option.getD_some, ↓reduceDIte, Vector.getElem?_toList]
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
  simp only [Base.getD_ofFn']
  split_ifs <;> (try simp only [Base.getD_ofFn']) <;> (try split_ifs) <;> (try simp only [Base.getD_ofFn'])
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

/-- The lane `1` (the partner lane of group `0`). -/
def lane1 : Fin 6 → Bool := Fin.cons true fun _ ↦ false

/-- The lane `0` (the data lane of group `0`). -/
def lane0 : Fin 6 → Bool := Fin.cons false fun _ ↦ false

/-- Free words on the slot `(0, 0)` of the partner lane of group `0`, on its first `2^12` cells. -/
def freeOne (H : (Fin runBits → Bool) → K) : (Fin 5 → Bool) → (Fin 20 → Bool) → Bool → Bool → K :=
  fun v x'' f₀ f₁ ↦ if v = (fun _ ↦ false) ∧ f₀ = false ∧ f₁ = false then
    lowExt runBits (by simp [runBits, lowBits]) H x'' else 0

theorem freeOne_supp (H : (Fin runBits → Bool) → K) (v : Fin 5 → Bool) (x'' : Fin 20 → Bool)
    (f₀ f₁ : Bool) (h : freeOne H v x'' f₀ f₁ ≠ 0) :
    inD v = true ∨ (inS v = true ∧ bitsToNat x'' < 2 ^ hRunBits) := by
  refine .inl ?_
  by_contra hD
  apply h
  have hv : v ≠ fun _ ↦ false := by
    rintro rfl
    exact hD (by simp [inD, gD, bitsToNat])
  simp [freeOne, hv]

/-- The table of no data and the free words `freeOne H` at a point, by lanes. -/
theorem eval_freeOne (H : (Fin runBits → Bool) → K) (masks : Vector K (2 ^ (20 + 1 + 5 + 2)))
    (hcells : ∀ (data : Vector K tDataLen) x h u, cell (tTab (n := 20 + 1 + 5) data masks) x h u =
      tCells (tD (tDataOf data.toArray)) (freeOne H) (fun _ _ ↦ 0) x h u)
    (w : Fin (20 + 1 + 7) → E) :
    tableEval (tTab (n := 20 + 1 + 5) (Vector.replicate _ 0) masks) w =
      cubeEq (fun b ↦ w (laneC b)) lane1 * (eqb (w hC) false * (eqb (w ⟨20, by omega⟩) false *
        mleK (lowExt runBits (by simp [runBits, lowBits]) H) (wPos w))) := by
  rw [tableEval_tCells _ _ _ _ fun x h u ↦ by rw [hcells, tD_zero]]
  rw [Finset.sum_eq_single lane1 (fun u _ hu ↦ ?_) (by simp)]
  · simp [dsAt, dsPart, lane1, freeOne, mleK_zero]
  · cases hu0 : u 0
    · simp [dsAt, dsPart, hu0, mleK_zero]
    · have : Fin.tail u ≠ fun _ ↦ false := by
        intro h; apply hu; rw [← Fin.cons_self_tail u, hu0, h]; rfl
      simp [dsAt, dsPart, hu0, freeOne, this, mleK_zero]

/-- A point with no coordinate in `K` reads the partner lane of group `0` with a nonzero weight. -/
theorem weight_lane1 (w : Fin (20 + 1 + 7) → E) (hw : ∀ k, w k ∉ Set.range (algebraMap K E)) :
    cubeEq (fun b ↦ w (laneC b)) lane1 * (eqb (w hC) false * eqb (w ⟨20, by omega⟩) false) ≠ 0 := by
  have hne1 : ∀ k, 1 - w k ≠ 0 := fun k h ↦ hw k ⟨1, by rw [map_one]; exact (sub_eq_zero.mp h)⟩
  have hne0 : ∀ k, w k ≠ 0 := fun k h ↦ hw k ⟨0, by rw [map_zero]; exact h.symm⟩
  refine mul_ne_zero ?_ (mul_ne_zero (hne1 _) (hne1 _))
  rw [lane1, cubeEq_cons]
  refine mul_ne_zero (by simpa using hne0 (laneC 0)) ?_
  exact Finset.prod_ne_zero_iff.2 fun b _ ↦ by simpa [αB] using hne1 (laneC b.succ)

/-- **Masks alone set `T`'s out-of-domain value**, on the free words of the partner lane of group
`0`. -/
theorem t_existsOodMask (z : List E) (hlen : z.length = 20 + 6 + 2)
    (hall : (z.all fun x ↦ !inK x) = true) (data : Vector K tDataLen) :
    ∃ masks : Vector K (2 ^ (20 + 6 + 2)),
      Masked.evalWords (tTab (n := 20 + 6) data masks) z = 0 := by
  set zf : Fin (20 + 1 + 7) → E := fun k ↦ z.getD k 0
  have hout : ∀ k, zf k ∉ Set.range (algebraMap K E) := fun k ↦ by
    refine notMem_range_of_inK_eq_false ?_
    have := List.all_eq_true.mp hall (zf k) (by
      show z.getD k 0 ∈ z
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    simpa using this
  set v := LeanPcs.Zk.evalWords (tTab (n := 20 + 6) data (Vector.replicate _ 0)) z
  have hc := weight_lane1 zf hout
  obtain ⟨H, hH⟩ := lowExt_surjective (r := runBits) (e := 20) (by simp [runBits, lowBits])
    (wPos zf) (b₁ := 0) (b₂ := 1) (by decide) (hout _) (hout _)
    (fun _ _ ↦ ne_one_of_notMem (hout _))
    (v / (cubeEq (fun b ↦ zf (laneC b)) lane1 * (eqb (zf hC) false * eqb (zf ⟨20, by omega⟩) false)))
  obtain ⟨masks, hcells⟩ := exists_masks_cells (freeOne H) (fun _ _ ↦ 0) (freeOne_supp H)
    (fun _ _ h ↦ absurd rfl h)
  refine ⟨masks, ?_⟩
  have hsplit : tTab (n := 20 + 6) data masks = LeanPcs.Zk.addWords
      (tTab (n := 20 + 6) data (Vector.replicate _ 0))
      (tTab (n := 20 + 6) (Vector.replicate _ 0) masks) := by
    rw [← tTab_add, LeanPcs.Zk.addWords_zero, LeanPcs.Zk.zero_addWords]
  show LeanPcs.Zk.evalWords (tTab (n := 20 + 6) data masks) z = 0
  rw [hsplit, LeanPcs.Zk.evalWords_add]
  have h2 : LeanPcs.Zk.evalWords (tTab (n := 20 + 6) (Vector.replicate _ 0) masks) z = v := by
    show multilinearEval _ _ = _
    rw [← LeanPcs.Zk.ofFn_getD z hlen, multilinearEval_toList, eval_freeOne H masks hcells, hH]
    have key : ∀ a b c v : E, a * (b * c) ≠ 0 → a * (b * (c * (v / (a * (b * c))))) = v := by
      intro a b c v h
      rw [show a * (b * (c * (v / (a * (b * c))))) = (a * (b * c)) * (v / (a * (b * c))) by ring,
        mul_div_cancel₀ _ h]
    exact key _ _ _ _ hc
  rw [h2, CharTwo.add_self_eq_zero]

/-- `κ`-bumps at the first cell of the data lanes of the groups `0 … 16`. -/
def bumps (t : Fin 17 → K) : (Fin 6 → Bool) → (Fin 20 → Bool) → K := fun u x'' ↦
  if h : u 0 = false ∧ bitsToNat (Fin.tail u) < 17 ∧ x'' = (fun _ ↦ false) then
    t ⟨bitsToNat (Fin.tail u), h.2.1⟩ else 0

theorem bumps_supp (t : Fin 17 → K) (u : Fin 6 → Bool) (x'' : Fin 20 → Bool)
    (h : bumps t u x'' ≠ 0) : inLT u = true ∧ bitsToNat x'' < 2 ^ runBits := by
  unfold bumps at h
  split_ifs at h with hc
  · obtain ⟨h0, hg, rfl⟩ := hc
    refine ⟨by simp [inLT, h0]; omega, by simp [bitsToNat, runBits, lowBits]⟩
  · exact absurd rfl h

/-- **Shifts by masks of no data, free, in `T`'s layout**: `2^1088` masks whose tables of no data
have pairwise different rows at a leaf of level `0`, by the `κ`-masks of the data lanes of the
groups `0 … 16` at their first cell ((C2): the `κ`-masks reach every row). -/
theorem t_freeRows (x : Nat) (hx : x < 2 ^ (20 + 6 - 4 + 1)) :
    ∃ (T : Type) (_ : Fintype T) (κ : T → Vector K (2 ^ (20 + 6 + 2))),
      2 ^ 1088 ≤ Fintype.card T ∧
        ∀ t t', LeanVM.Prover.stackWordFast (20 + 6 + 2) 1
            (tTab (n := 20 + 6) (Vector.replicate _ 0) (κ t)).toArray x =
          LeanVM.Prover.stackWordFast (20 + 6 + 2) 1
            (tTab (n := 20 + 6) (Vector.replicate _ 0) (κ t')).toArray x → t = t' := by
  choose κ hκ using fun t : Fin 17 → K ↦
    exists_masks_cells (fun _ _ _ _ ↦ 0) (bumps t) (fun _ _ _ _ h ↦ absurd rfl h) (bumps_supp t)
  refine ⟨Fin 17 → K, inferInstance, κ, ?_, fun t t' h ↦ ?_⟩
  · rw [Fintype.card_fun, K.card, Fintype.card_fin, ← pow_mul]
  · have hc : ∀ t, ∀ x h u, cell (tTab (n := 20 + 1 + 5) (Vector.replicate _ 0) (κ t)) x h u =
        tCells (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (bumps t) x h u := fun t x h u ↦ by
      rw [hκ t, tD_zero]
    have hrow0 : ∀ u y, rowDS (d := 20) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) u y = 0 := fun u y ↦ by
      simp [rowDS, dsPart, laneEval, LeanPcs.ZkAlg.novel]
    have hlane : ∀ t (g : Fin 17) y, laneEval (hatW 20)
        (bumps t (Fin.cons false (bitsOf 5 g.val))) y = t g := fun t g y ↦ by
      have hg : bitsToNat (bitsOf 5 g.val) = g.val := bitsToNat_testBit (by omega)
      unfold laneEval LeanPcs.ZkAlg.novel
      rw [Finset.sum_eq_single (fun _ ↦ false) (fun x'' _ hx'' ↦ ?_) (by simp)]
      · simp only [bumps, Fin.cons_zero, Fin.tail_cons, hg, true_and, and_true]
        rw [dite_eq_left (by omega)]
        simp [prodW]
      · simp [bumps, hx'']
    funext g
    have hb := LeanPcs.Zk.M2.laneAt_eq_of_bytes_eq (e := 20 + 1) (by norm_num) 1 _ _ hx hx
      (congrArg (List.flatMap K.toBytes) h) (Fin.cons false (bitsOf 5 g.val))
    rw [laneAt_tCells _ _ _ _ (hc t), laneAt_tCells _ _ _ _ (hc t'), hrow0, zero_add, zero_add,
      hlane, hlane] at hb
    exact mul_left_cancel₀ (cTwo_ofBits_ne_zero x (by simpa using hx)) hb

/-- Data on the first `2^6` positions of the slot `0` of group `0`. -/
def lowData (H : (Fin hRunBits → Bool) → K) : Vector K tDataLen :=
  Vector.ofFn fun i ↦ if i.val < 64 then H (bitsOf hRunBits i.val) else 0

theorem lowData_getD (H : (Fin hRunBits → Bool) → K) (i : ℕ) :
    (lowData H).toArray.getD i 0 = if i < 64 then H (bitsOf hRunBits i) else 0 := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hi : i < tDataLen
  · rw [Vector.getElem?_toArray, Vector.getElem?_eq_getElem hi, Option.getD_some]
    simp [lowData]
  · rw [Vector.getElem?_toArray, Vector.getElem?_eq_none (by omega)]
    have : ¬ i < 64 := by simp [tDataLen, tKernel, kernelBits, logRows] at hi; omega
    simp [this]

/-- **`lowData`'s cells**: on the slot `(0, 0)` of group `0`, the table of its first `2^6` cells. -/
theorem tD_lowData (H : (Fin hRunBits → Bool) → K) (v : Fin 5 → Bool) (x'' : Fin 20 → Bool)
    (f₀ f₁ : Bool) :
    tD (tDataOf (lowData H).toArray) v x'' f₀ f₁ =
      if v = (fun _ ↦ false) ∧ f₀ = false ∧ f₁ = false then
        lowExt hRunBits (by simp [hRunBits]) H x'' else 0 := by
  have hX := bitsToNat_lt x''
  have hv := bitsToNat_lt v
  have hv0 : v = (fun _ ↦ false) ↔ bitsToNat v = 0 := by
    constructor
    · rintro rfl; simp [bitsToNat]
    · intro h; rw [← bitsOf_bitsToNat v, h]; funext b; simp [Base.Ntt.bitsOf]
  have hlow : lowExt hRunBits (by simp [hRunBits]) H x'' =
      if bitsToNat x'' < 64 then H (bitsOf hRunBits (bitsToNat x'')) else 0 := by
    unfold lowExt
    by_cases h : bitsToNat x'' < 64
    · have hb : ∀ b : Fin 20, hRunBits ≤ b.val → x'' b = false := fun b hb ↦ by
        rw [← testBit_bitsToNat x'' b]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h
          (by have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hb; simpa [hRunBits] using this))
      rw [ite_eq_left hb, ite_eq_left h]
      congr 1; funext b
      simp only [Base.Ntt.bitsOf]
      exact (testBit_bitsToNat x'' (Fin.castLE (by simp [hRunBits]) b)).symm
    · have hb : ¬ ∀ b : Fin 20, hRunBits ≤ b.val → x'' b = false := fun hb ↦
        h (by simpa [hRunBits] using bitsToNat_lt_of_high (r := hRunBits) x'' hb)
      rw [ite_eq_right hb, ite_eq_right h]
  have hsl : ∀ F : ℕ, slotLimb F < 3 := fun F ↦ by unfold slotLimb; split_ifs <;> omega
  unfold tD
  by_cases h11 : f₀ = true ∧ f₁ = true
  · obtain ⟨rfl, rfl⟩ := h11
    simp
  · rw [ite_eq_right h11]
    have hF : slotLimb (f₀.toNat + 2 * f₁.toNat) = 0 ↔ f₀ = false ∧ f₁ = false := by
      cases f₀ <;> cases f₁ <;> simp [slotLimb] at h11 ⊢
    set F := f₀.toNat + 2 * f₁.toNat
    unfold TData.word tDataOf
    rw [kernelBits_t]
    norm_num only
    by_cases hg : bitsToNat v < 24
    · rw [ite_eq_left hg, Base.getD_ofFn' _ _ _, dite_eq_left (by omega), Base.getD_ofFn' _ _ _,
        dite_eq_left (hsl F), Base.getD_ofFn' _ _ _, dite_eq_left (by omega), lowData_getD]
      simp only
      by_cases hc : v = (fun _ ↦ false) ∧ f₀ = false ∧ f₁ = false
      · have hv' : bitsToNat v = 0 := hv0.1 hc.1
        have hF' : slotLimb F = 0 := hF.2 hc.2
        rw [ite_eq_left hc, hv', hF', hlow]
        simp only [zero_add, Nat.zero_div, mul_zero, Nat.zero_mod, zero_mul]
      · rw [ite_eq_right hc]
        have : ¬ (3 * (bitsToNat v / 8) + slotLimb F) * 8388608 +
            (bitsToNat v % 8 * 1048576 + bitsToNat x'') < 64 := by
          intro hlt
          apply hc
          have h1 : bitsToNat v / 8 = 0 := by omega
          have h2 : slotLimb F = 0 := by omega
          have h3 : bitsToNat v % 8 = 0 := by omega
          exact ⟨hv0.2 (by omega), hF.1 h2⟩
        rw [ite_eq_right this]
    · rw [ite_eq_right hg]
      have hc : ¬ (v = (fun _ ↦ false) ∧ f₀ = false ∧ f₁ = false) := fun h ↦ by
        have := hv0.1 h.1; omega
      rw [ite_eq_right hc]
      split_ifs with h1
      · rw [Base.getD_ofFn' _ _ _, dite_eq_left (hsl F), lowData_getD, ite_eq_right (by omega)]
      · rfl

/-- **At a point that hides the data, some data of `T` takes any value**: data on the first `2^6`
positions of the slot `0` of group `0`. -/
theorem t_existsData (p : Vector E (20 + 6)) (hp : wHides p = true) (value : E) :
    ∃ data : Vector K tDataLen,
      Masked.evalWords (tTab (n := 20 + 6) data (Vector.replicate _ 0)) (tPt p).toList = value := by
  have hp1 : ∀ k : Fin (20 + 6), qOf p k ≠ 1 := fun k ↦
    ne_one_of_wHides hp (by
      show p.toList.getD k 0 ∈ p.toList
      rw [List.getD_eq_getElem _ _ (by simp)]; exact List.getElem_mem _)
  set P := tPointFn (d := 20) c₁T c₂T (qOf p)
  set c0 : E := cubeEq (fun b ↦ P (laneC b)) lane0 * (eqb c₂T false * eqb c₁T false)
  have hc0 : c0 ≠ 0 := by
    refine mul_ne_zero ?_ fstar_limb
    rw [lane0, cubeEq_cons]
    refine mul_ne_zero (by simp [P, tPointFn_laneC_zero]) ?_
    exact Finset.prod_ne_zero_iff.2 fun b _ ↦ by
      simpa [αB, P, tPointFn_laneC_succ, qG] using sub_ne_zero.2 (Ne.symm (hp1 ⟨20 + b, by omega⟩))
  obtain ⟨b₁, b₂, hb, h₁, h₂⟩ := exists_two_notK_six (by omega) p hp
  obtain ⟨H, hH⟩ := lowExt_surjective (r := hRunBits) (e := 20) (by simp [hRunBits]) (qPos (qOf p))
    hb (by simpa [qPos, qOf] using h₁) (by simpa [qPos, qOf] using h₂)
    (fun b _ ↦ hp1 ⟨b, by omega⟩) (value / c0)
  refine ⟨lowData H, ?_⟩
  rw [eval_tTab_point, Finset.sum_eq_single lane0 (fun u _ hu ↦ ?_) (by simp)]
  · have hm : mleK (lowExt hRunBits (by simp [hRunBits]) H) (qPos (qOf p)) = value / c0 := hH
    simp only [Nat.reduceAdd, lane0, Fin.isValue, Fin.cons_zero, ↓reduceIte, dsAt, Fintype.univ_bool, tPointFn_hC,
        Fin.reduceFinMk, dsPart, Fin.tail_cons, tD_lowData, true_and, wPos_tPointFn, Finset.mem_singleton,
        Bool.true_eq_false, not_false_eq_true, Finset.sum_insert, eqb_true, false_and, mleK_zero, mul_zero,
        Finset.sum_singleton, eqb_false, zero_add]
    have h20 : tPointFn (d := 20) c₁T c₂T (qOf p) 20 = c₁T := by simp [tPointFn]
    have hm' : mleK (fun x'' ↦ lowExt hRunBits (by simp [hRunBits]) H x'') (qPos (qOf p)) =
        value / c0 := hm
    rw [h20, hm']
    have : cubeEq (fun b ↦ tPointFn (d := 20) c₁T c₂T (qOf p) (laneC b))
        (Fin.cons false fun _ ↦ false) * ((1 - c₂T) * ((1 - c₁T) * (value / c0))) =
        c0 * (value / c0) := by
      simp only [c0, lane0, eqb_false, P]; ring
    rw [this, mul_div_cancel₀ _ hc0]
  · cases hu0 : u 0
    · have ht : Fin.tail u ≠ fun _ ↦ false := by
        intro h; apply hu; rw [← Fin.cons_self_tail u, hu0, h]; rfl
      simp [hu0, dsAt, dsPart, tD_lowData, ht, mleK_zero]
    · simp

/-- `κ`-masks on the first `2^12` cells of the data lane of group `0`. -/
def kapOne (H : (Fin runBits → Bool) → K) : (Fin 6 → Bool) → (Fin 20 → Bool) → K := fun u x'' ↦
  if u = lane0 then lowExt runBits (by simp [runBits, lowBits]) H x'' else 0

theorem kapOne_supp (H : (Fin runBits → Bool) → K) (u : Fin 6 → Bool) (x'' : Fin 20 → Bool)
    (h : kapOne H u x'' ≠ 0) : inLT u = true ∧ bitsToNat x'' < 2 ^ runBits := by
  unfold kapOne at h
  split_ifs at h with hu
  · subst hu
    exact ⟨by simp [inLT, lane0, bitsToNat], lt_of_lowExt_ne_zero h⟩
  · exact absurd rfl h

/-- **The table of lane `0`'s `κ`-masks `HA` and lane `1`'s free words `HB`** at any point `w`:
lane `0`'s weight times `κ`'s and `HA`'s values, plus lane `1`'s weight times the free slot's and
`HB`'s. -/
theorem tableEval_kapOne_freeOne (HA HB : (Fin runBits → Bool) → K)
    (Δ : Vector K (2 ^ (20 + 1 + 7)))
    (hc : ∀ x h u, cell Δ x h u = tCells (fun _ _ _ _ ↦ 0) (freeOne HB) (kapOne HA) x h u)
    (w : Fin (20 + 1 + 7) → E) :
    tableEval Δ w =
      cubeEq (fun b ↦ w (laneC b)) lane0 * (eKap (w ⟨20, by omega⟩) (w hC) *
        mleK (lowExt runBits (by simp [runBits, lowBits]) HA) (wPos w)) +
      cubeEq (fun b ↦ w (laneC b)) lane1 * (eqb (w hC) false * (eqb (w ⟨20, by omega⟩) false *
        mleK (lowExt runBits (by simp [runBits, lowBits]) HB) (wPos w))) := by
  have hl01 : lane0 ≠ lane1 := fun h ↦ by simpa [lane0, lane1] using congrFun h 0
  rw [tableEval_tCells _ _ _ _ hc, Finset.sum_eq_add lane0 lane1 hl01 (fun u _ hu ↦ ?_)
    (by simp) (by simp)]
  · have k0 : kapOne HA lane0 = lowExt runBits (by simp [runBits, lowBits]) HA := by
      funext x''; simp [kapOne]
    have k1 : kapOne HA lane1 = fun _ ↦ 0 := by
      funext x''; simp [kapOne, Ne.symm hl01]
    rw [k0, k1]
    congr 1
    · simp [dsAt, dsPart, lane0, mleK_zero]
    · simp [dsAt, dsPart, lane1, freeOne, mleK_zero]
  · have hk : kapOne HA u = fun _ ↦ 0 := by funext x''; simp [kapOne, hu.1]
    cases hu0 : u 0
    · simp [dsAt, dsPart, hu0, hk, mleK_zero]
    · have ht : Fin.tail u ≠ fun _ ↦ false := by
        intro h; apply hu.2; rw [← Fin.cons_self_tail u, hu0, h]; rfl
      simp [dsAt, dsPart, hu0, freeOne, ht, hk, mleK_zero]

/-- On the line of the first fold, lane `1`'s weight is zero. -/
theorem cubeEq_linePoint_lane1 (w : Fin (20 + 1 + 7) → E) :
    cubeEq (fun b ↦ linePoint (fun _ ↦ 0) w 1 (laneC b)) lane1 = 0 := by
  rw [lane1, cubeEq_cons]
  simp [linePoint_lane, Rpt]

/-- On the line of the first fold, lane `0`'s weight is that of the other five lane bits. -/
theorem cubeEq_linePoint_lane0 (w : Fin (20 + 1 + 7) → E) :
    cubeEq (fun b ↦ linePoint (fun _ ↦ 0) w 1 (laneC b)) lane0 =
      ∏ b : Fin 5, (1 - w (laneC b.succ)) := by
  rw [lane0, cubeEq_cons]
  simp [linePoint_lane, Rpt, αB, cubeEq]

/-- **Masks set `T`'s first round message and keep the committed value, when the out-of-domain
point reads the `κ`-masks** (`eKap ≠ 0`): the `κ`-masks of lane `0` give the coefficient, the free
words of lane `1` cancel its value at the out-of-domain point. The condition is needed: the first
round message's constant coefficient reads the lanes `a = 0` only, whose masks are `κ`-masks, at
the out-of-domain point's slot coordinates. -/
theorem t_firstMessage (p : Vector E (20 + 6)) (z : List E) (hlen : z.length = 20 + 6 + 2)
    (hood : ∀ x ∈ z, inK x = false) (hkz : eKap (z.getD 20 0) (z.getD 21 0) ≠ 0) (ε : E)
    (hε : ε ≠ 0) (c : E) :
    ∃ masks : Vector K (2 ^ (20 + 6 + 2)),
      Masked.evalWords (tTab (n := 20 + 6) (Vector.replicate _ 0) masks) z = 0 ∧
      (LeanVM.Prover.prodRound (Masked.level0Fold ε (tPt p).toList z
        (tTab (n := 20 + 6) (Vector.replicate _ 0) masks) [])).headD 0 = c := by
  set zf : Fin (20 + 1 + 7) → E := fun k ↦ z.getD k 0
  have hout : ∀ k, zf k ∉ Set.range (algebraMap K E) := fun k ↦
    notMem_range_of_inK_eq_false (hood _ (by
      show z.getD k 0 ∈ z
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))
  have hne1 : ∀ k, 1 - zf k ≠ 0 := fun k h ↦ hout k ⟨1, by rw [map_one]; exact (sub_eq_zero.mp h)⟩
  have hne0 : ∀ k, zf k ≠ 0 := fun k h ↦ hout k ⟨0, by rw [map_zero]; exact h.symm⟩
  have hkz' : eKap (zf ⟨20, by omega⟩) (zf hC) ≠ 0 := hkz
  set g0 : E := ∏ b : Fin 5, (1 - zf (laneC b.succ))
  have hg0 : g0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ ↦ hne1 _
  -- the coefficient's lane `0`
  set cA : E := ε * ((1 - zf (laneC 0)) * (g0 * eKap (zf ⟨20, by omega⟩) (zf hC)))
  have hcA : cA ≠ 0 := mul_ne_zero hε (mul_ne_zero (hne1 _) (mul_ne_zero hg0 hkz'))
  have hsurj : ∀ v : E, ∃ H : (Fin runBits → Bool) → K,
      mleK (lowExt runBits (by simp [runBits, lowBits]) H) (wPos zf) = v := fun v ↦
    lowExt_surjective (r := runBits) (e := 20) (by simp [runBits, lowBits]) (wPos zf)
      (b₁ := 0) (b₂ := 1) (by decide) (hout _) (hout _) (fun _ _ ↦ ne_one_of_notMem (hout _)) v
  obtain ⟨HA, hHA⟩ := hsurj (c / cA)
  -- the value at the out-of-domain point
  set cB : E := cubeEq (fun b ↦ zf (laneC b)) lane1 * (eqb (zf hC) false *
    eqb (zf ⟨20, by omega⟩) false)
  have hcB : cB ≠ 0 := weight_lane1 zf hout
  set vA : E := cubeEq (fun b ↦ zf (laneC b)) lane0 * (eKap (zf ⟨20, by omega⟩) (zf hC) *
    (c / cA))
  obtain ⟨HB, hHB⟩ := hsurj (-vA / cB)
  obtain ⟨masks, hcells⟩ := exists_masks_cells (freeOne HB) (kapOne HA) (freeOne_supp HB)
    (kapOne_supp HA)
  have hc : ∀ x h u, cell (tTab (n := 20 + 1 + 5) (Vector.replicate _ 0) masks) x h u =
      tCells (fun _ _ _ _ ↦ 0) (freeOne HB) (kapOne HA) x h u := fun x h u ↦ by
    rw [hcells, tD_zero]
  have heval := tableEval_kapOne_freeOne HA HB _ hc
  refine ⟨masks, ?_, ?_⟩
  · show multilinearEval _ _ = _
    rw [← LeanPcs.Zk.ofFn_getD z hlen, multilinearEval_toList, heval, hHA, hHB]
    calc _ = vA + cB * (-vA / cB) := by simp only [vA, cB]; ring
      _ = 0 := by rw [mul_div_cancel₀ _ hcB]; exact add_neg_cancel vA
  · rw [tPt_toList, ← LeanPcs.Zk.ofFn_getD z hlen]
    refine (headD_prodRound_level0 ε (tPointFn (d := 20) c₁T c₂T (qOf p)) zf _).trans ?_
    rw [heval, heval, cubeEq_linePoint_lane1, cubeEq_linePoint_lane1, cubeEq_linePoint_lane0,
      cubeEq_linePoint_lane0, linePoint_d, linePoint_d, linePoint_hC, linePoint_hC,
      wPos_linePoint, wPos_linePoint, tPointFn_d, tPointFn_hC, eKap_limb, hHA]
    simp only [zero_mul, mul_zero, add_zero, zero_add]
    calc _ = cA * (c / cA) := by simp only [cA, g0]; ring
      _ = c := mul_div_cancel₀ _ hcA

end Facts

end Membership.Zk.T

end
