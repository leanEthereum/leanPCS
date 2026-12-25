-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.MainHeap
import Pi1.Ids.EvalTables

@[expose] public section

/-!
# `mainOfPolys`: the identities as polynomials give round `0`'s state

**`mainOK_of_polys`**: where every identity of `polys D s c1 ch fd c2` is the zero polynomial (so the row counts fit),
the heap read off `C1` holds at `(α, β)` (`T` the committed heap at the points, the tree from `treeP`, the root from
`rootP`, each block's leaves from its `blockP`: `block_holds`; the memory's and the bytecode's fingerprints at `ω_x`,
`memPullP_eval`, `memPushP_eval`, `bcPullP_eval`, `bcPushP_eval`) and the constraint vectors vanish on `V_{r_W}` at
`γ` (`cvec_of_wP`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Stack Pi1.Sound.Code Finset Polynomial
open Lv42.Protocol (Side)

section Leaves

variable (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) (c1 c2 : Stk) (ch : List E)

/-- The heap's challenges `(α, β)`, expanded from `[c, β, γ]`. -/
noncomputable abbrev fpOf (ch : List E) : Vector K 16 → E :=
  Heap.fp (fun i ↦ (expandCh ch).getD i.val 0) ((expandCh ch).getD 4 0)

theorem channelSep_mem : Lv42.Arithmetization.channelSep Lv42.Arithmetization.MemPush.toRaw = g := by
  unfold Lv42.Arithmetization.channelSep
  split_ifs with h1 h2
  · exact absurd h1 (by decide)
  · exact pow_one g
  · exact absurd (Or.inr rfl) h2
  · exact absurd (Or.inr rfl) h2

theorem ofK_sepMemK : ofK sepMemK = sepMem := by
  rw [sepMemK, channelSep_mem]
  rfl

include hs in
/-- **The memory's pull fingerprint at `ω_x`** is the fingerprint of cell `x`'s pulled tuple. -/
theorem memPullP_eval {x : ℕ} (hx : x < 2 ^ D.shape.logMemory) :
    (memPullP D.shape c1 (setupStk D) (weightsOf (ch.getD 0 0)) (ch.getD 1 0)).eval (pointE x) =
      fpOf ch (memTupleK D.shape c1 (c1Val D.shape c1 (.memory 3) D.shape.logMemory x) x) := by
  have hc := (c1Single_of hs).2.2.1
  have hlm : D.shape.logMemory ≤ 32 := by have := (smallShape_of hs).2.1; omega
  have hm : ∀ k < 4, (c1P D.shape c1 (.memory k)).eval (pointE x) = ofK (c1Val D.shape c1 (.memory k) D.shape.logMemory x) :=
    fun k hk ↦ c1P_eval c1 (hc k hk) hlm hx
  unfold fpOf
  rw [fp_expand]
  unfold memPullP
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_listSum, List.map_map,
    suP_address_eval D hs hx, hm 3 (by norm_num)]
  simp [Fin.sum_univ_succ, memTupleK, List.range_succ, hm 0 (by norm_num), hm 1 (by norm_num), hm 2 (by norm_num),
    ofK_sepMemK]
  ring

include hs in
/-- **The memory's push fingerprint at `ω_x`**. -/
theorem memPushP_eval {x : ℕ} (hx : x < 2 ^ D.shape.logMemory) :
    (memPullP D.shape c1 (setupStk D) (weightsOf (ch.getD 0 0)) (ch.getD 1 0) +
        C ((weightsOf (ch.getD 0 0)).getD 2 0) * (1 + c1P D.shape c1 (.memory 3))).eval (pointE x) =
      fpOf ch (memTupleK D.shape c1 1 x) := by
  have hlm : D.shape.logMemory ≤ 32 := by have := (smallShape_of hs).2.1; omega
  rw [Polynomial.eval_add, memPullP_eval D hs c1 ch hx]
  unfold fpOf
  rw [fp_expand, fp_expand]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
    c1P_eval c1 ((c1Single_of hs).2.2.1 3 (by norm_num)) hlm hx]
  simp [Fin.sum_univ_succ, memTupleK]
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  ring_nf
  simp [h2]

theorem fp_bcTupleK (cnt : K) (x : ℕ) :
    fpOf ch (bcTupleK D cnt x) = ch.getD 1 0 + ∑ s : Fin 16, (weightsOf (ch.getD 0 0)).getD s.val 0 *
      ofK (tupleSlot D.program s.val x) + (weightsOf (ch.getD 0 0)).getD 2 0 * ofK cnt := by
  unfold fpOf
  rw [fp_expand]
  unfold bcTupleK
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, ofK_add, mul_add, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 2
  rw [Finset.sum_eq_single ⟨2, by norm_num⟩]
  · simp
  · intro b _ hb
    have : b.val ≠ 2 := fun h ↦ hb (Fin.ext h)
    simp [this]
  · simp

include hs in
/-- **The bytecode's pull fingerprint at `ω_x`**. -/
theorem bcPullP_eval {x : ℕ} (hx : x < 2 ^ D.shape.logBytecode) :
    (bcPullP D.shape c1 (setupStk D) (squaresE (ch.getD 0 0) 4) (weightsOf (ch.getD 0 0)) (ch.getD 1 0)).eval
        (pointE x) = fpOf ch (bcTupleK D (c1Val D.shape c1 .bytecodeFinal D.shape.logBytecode x) x) := by
  have hlb : D.shape.logBytecode ≤ 32 := by have := (smallShape_of hs).2.2.1; omega
  rw [fp_bcTupleK]
  unfold bcPullP
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, suP_tuple_eval D hs _ hx,
    c1P_eval c1 (c1Single_of hs).2.2.2 hlb hx]

include hs in
/-- **The bytecode's push fingerprint at `ω_x`**. -/
theorem bcPushP_eval {x : ℕ} (hx : x < 2 ^ D.shape.logBytecode) :
    (bcPullP D.shape c1 (setupStk D) (squaresE (ch.getD 0 0) 4) (weightsOf (ch.getD 0 0)) (ch.getD 1 0) +
        C ((weightsOf (ch.getD 0 0)).getD 2 0) * (1 + c1P D.shape c1 .bytecodeFinal)).eval (pointE x) =
      fpOf ch (bcTupleK D 1 x) := by
  have hlb : D.shape.logBytecode ≤ 32 := by have := (smallShape_of hs).2.2.1; omega
  rw [Polynomial.eval_add, bcPullP_eval D hs c1 ch hx, fp_bcTupleK, fp_bcTupleK]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
    c1P_eval c1 (c1Single_of hs).2.2.2 hlb hx, ofK_one]
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  ring_nf
  simp [h2]

theorem fpProd_single (a : Vector K 16) : Heap.fpProd (fpOf ch) [a] = fpOf ch a := by
  simp [Heap.fpProd]

/-- **A heap block lies below `2^32`**: it is aligned, its words `position … position + 2^r` are below `2^32`, and it
has at most `32` levels. -/
theorem block_fits {S : Shape} (hS : S ∈ Security.Pi1.shapes) {b : Block} (hb : b ∈ S.heap.blocks) :
    2 ^ b.r ∣ b.position ∧ b.position + 2 ^ b.r ≤ 2 ^ 32 ∧ b.r ≤ 32 := by
  have hg := heapGood_of hS
  obtain ⟨hal, hlo, hhi⟩ := laidFrom_mem _ _ hg.laid b hb
  rw [hg.fills] at hhi
  have hh : 2 ^ (S.heap.h - 1) + 2 ^ (S.heap.h - 1) ≤ 2 ^ 32 := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by have := hg.depth32; omega)
  refine ⟨hal, by omega, ?_⟩
  by_contra hc
  have : 2 ^ 33 ≤ 2 ^ b.r := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **The `t`-th row count, decoded**, of counts that fit: at most `2^{r_t}` and below `2^32`. -/
theorem countsNat_getD_le {S : Shape} (hS : S ∈ Security.Pi1.shapes) (s : St4) (hfit : CountsFit S s.2) {t : ℕ}
    (ht : t < 6) : (countsNat s).getD t 0 ≤ 2 ^ S.heights.getD t 0 ∧ (countsNat s).getD t 0 < 2 ^ 32 := by
  have htl : t < s.2.length := by rw [hfit.1, Pi1.heights_length hS]; exact ht
  obtain ⟨n', hn', hn32, he⟩ := hfit.2 t htl
  have hnn : (countsNat s).getD t 0 = n' := by
    unfold countsNat
    rw [List.getD_eq_getElem _ _ (by simpa using htl), List.getElem_map, ← List.getD_eq_getElem _ 0 htl, he]
    exact toNat_eK n' hn32
  rw [hnn]
  exact ⟨hn', hn32⟩

include hs in
/-- **A heap block's leaves from its identity.** -/
theorem block_holds (s : St4) (hfit : CountsFit D.shape s.2) (b : Block) (hb : b ∈ D.shape.heap.blocks) (i : ℕ)
    (h0 : blockP D.shape c1 c2 (setupStk D) (countBitsE D.shape.heights s.2) (squaresE (ch.getD 0 0) 4)
      (ch.getD 1 0) b i = 0) :
    (blockOfK D (countsNat s) c1 b).Holds (fpOf ch) (heapT D.shape c2) b.position := by
  have hg := heapGood_of hs
  have hsm := smallShape_of hs
  obtain ⟨hal, hfit32, hr32⟩ := block_fits hs hb
  obtain ⟨hkm, hkb, hkt⟩ := block_kind hg hb
  intro k hk0
  have hk : k < 2 ^ b.r := by rw [Heap.LeafBlock.size, size_blockOfK] at hk0; exact hk0
  have hpk : b.position + k < 2 ^ 32 := by omega
  have hR := restriction_eval D.shape c2 b hal hk hpk
  have hw : (digitP b.r).eval (pointE k) = 0 := eval_digitP_pointE_low hr32 hk
  unfold blockP at h0
  have hw8 : (UniStatement.eqKernel (squaresE (ch.getD 0 0) 4)).toList = weightsOf (ch.getD 0 0) := rfl
  rcases hL : b.leaves with _ | _ | t | _
  · -- memory
    have hr := hkm hL
    rw [hL] at h0
    simp only [hw8] at h0
    have hk' : k < 2 ^ D.shape.logMemory := hr ▸ hk
    have := pair_of_leaf _ _ _ _ _ (pointE k) h0 hw
    rw [hR, memPullP_eval D hs c1 ch hk', memPushP_eval D hs c1 ch hk'] at this
    simp only [blockOfK, hL, Heap.LeafBlock.pair, fpProd_single]
    exact this
  · -- bytecode
    have hr := hkb hL
    rw [hL] at h0
    simp only [hw8] at h0
    have hk' : k < 2 ^ D.shape.logBytecode := hr ▸ hk
    have := pair_of_leaf _ _ _ _ _ (pointE k) h0 hw
    rw [hR, bcPullP_eval D hs c1 ch hk', bcPushP_eval D hs c1 ch hk'] at this
    simp only [blockOfK, hL, Heap.LeafBlock.pair, fpProd_single]
    exact this
  · -- a table
    obtain ⟨ht, hr⟩ := hkt t hL
    rw [hL] at h0
    simp only [hw8] at h0
    rw [leaf_form] at h0
    set n := (countsNat s).getD t 0 with hn
    have hS6 : D.shape.heights.length = 6 := Pi1.heights_length hs
    have hnle := (countsNat_getD_le hs s hfit ht).1
    have hrt : D.shape.heights.getD t 0 ≤ 31 := hsm.1 t ht
    have hZ := zActP_eval_eq_zero_iff (D.shape.heights.getD t 0) n k hrt (by omega) (hr ▸ hk)
      ((countBitsE D.shape.heights s.2).getD t [])
      (fun b hb ↦ countBits_getD D.shape hS6 s.2 hfit ht hb (by omega))
    have hcol : ∀ i, (c1P D.shape c1 (.table (tables.getD t default).opcode i)).eval (pointE k) =
        (KeccakVmProofs.Tables.rowE (KeccakVmProofs.Tables.specTable (⟨t, ht⟩ : Fin 6)).width
          (c1Row D.shape c1 t k)).getD i 0 := by
      intro i
      rw [tables_opcodeE t ht, KeccakVmProofs.Tables.getD_rowE]
      split_ifs with hi
      · exact c1P_eval c1 ((c1Single_of hs).1 t ht i hi) (by omega) (hr ▸ hk)
      · rw [c1P_absent D.shape c1 (not_lt.mp hi), Polynomial.eval_zero]
    have hw' : (derivative (digitP b.r)).eval (pointE k) = 1 := by rw [derivative_digitP, Polynomial.eval_one]
    simp only [blockOfK, hL, tableBlockK, ht, ↓reduceDIte]
    have hZr : (zActP ((countBitsE D.shape.heights s.2).getD t []) (D.shape.heights.getD t 0)).eval (pointE k) = 0 ↔
        rowActive n b.r k = true := by rw [hr]; exact hZ
    by_cases ha : rowActive n b.r k = true
    · have hZ0 := hZr.mpr ha
      have hA := active_of_leaf _ _ _ _ (pointE k) h0 hw hw' hZ0
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hZ0, mul_zero, add_zero] at hA
      rw [hR, pullP_eval ⟨t, ht⟩ _ _ _ ch hcol, pushP_eval ⟨t, ht⟩ _ _ _ ch hcol] at hA
      simp only [← hn, ha, ↓reduceIte]
      exact CharTwo.add_eq_zero.mp hA
    · have hZ1 : (zActP ((countBitsE D.shape.heights s.2).getD t []) (D.shape.heights.getD t 0)).eval (pointE k) ≠ 0 :=
        fun h ↦ ha (hZr.mp h)
      have hR1 := padding_of_leaf _ _ _ _ (pointE k) h0 hw hZ1
      rw [hR] at hR1
      simp only [← hn, ha, Bool.false_eq_true, ↓reduceIte, Heap.fpProd, List.map_nil, List.prod_nil, mul_one]
      exact hR1
  · -- unused
    rw [hL] at h0
    simp only at h0
    have he := congrArg (Polynomial.eval (pointE k)) h0
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_zero, hR] at he
    simp only [blockOfK, hL, Heap.LeafBlock.unused, Heap.fpProd, List.map_nil, List.prod_nil, mul_one]
    exact CharTwo.add_eq_zero.mp he

end Leaves

/-- **The identities as polynomials give round `0`'s state**: the heap read off `C1` holds at `(α, β)` and the
constraint vectors vanish on `V_{r_W}` at `γ`. -/
theorem mainOK_of_polys (D : Dep) (hs : D.shape ∈ Security.Pi1.shapes) (s : St4) (c1 : Stk) (ch : List E)
    (fd : Done) (c2 : Stk) (h : ∀ Q ∈ polys D s c1 ch fd c2, Q = 0) :
    (hdOf D s c1).Sat (fun i ↦ (expandCh ch).getD i.val 0) ((expandCh ch).getD 4 0) ∧
      ∀ x < 2 ^ D.shape.constraintVars, powComb (cvecOf D s c1 x) ((expandCh ch).getD 5 0) = 0 := by
  by_cases hfit : CountsFit D.shape s.2
  · have hP : polys D s c1 ch fd c2 = [treeP D.shape c2, rootP D.shape c2 (weightsOf (ch.getD 0 0)) (ch.getD 1 0),
        wP D.shape c1 c2 (publicWords s.1) (ch.getD 2 0) (zb D fd)] ++
        D.shape.heap.blocks.zipIdx.map fun bi ↦
          blockP D.shape c1 c2 (setupStk D) (countBitsE D.shape.heights s.2) (squaresE (ch.getD 0 0) 4)
            (ch.getD 1 0) bi.1 bi.2 := by
      unfold polys; simp only [hfit, ↓reduceIte]
    rw [hP] at h
    have hg := heapGood_of hs
    refine ⟨⟨heapT D.shape c2, ?_, ?_, ?_⟩, ?_⟩
    · exact tree_of_treeP D.shape c2 hg.depth hg.depth32 (h _ (by simp))
    · refine leavesHold_of D (countsNat s) c1 _ _ hg.laid fun b hb ↦ ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      exact block_holds D hs c1 c2 ch s hfit _ hb i (h _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨(D.shape.heap.blocks[i], i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), rfl⟩)))
    · show heapT D.shape c2 1 * fpOf ch initK = fpOf ch (finK D.shape)
      unfold fpOf
      rw [fp_initK, fp_finK]
      exact root_of_rootP D.shape c2 _ _ (h _ (by simp))
    · rw [expandCh_gamma]
      exact cvec_of_wP D hs c1 c2 s (ch.getD 2 0) fd hfit (h _ (by simp))
  · exfalso
    have hP : polys D s c1 ch fd c2 = [1] := by unfold polys; simp only [hfit, ↓reduceIte]
    rw [hP] at h
    exact one_ne_zero (h 1 (List.mem_singleton_self _))

end Pi1.Ids

end

/-- info: 'Pi1.Ids.mainOK_of_polys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.mainOK_of_polys
