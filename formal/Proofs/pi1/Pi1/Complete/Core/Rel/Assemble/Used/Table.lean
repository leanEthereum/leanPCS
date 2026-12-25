-- New here: a table's block relation at `t` (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Used.Part
public import Pi1.Ids.MainLeaf
import Pi1.Complete.Core.Flock.Skip.Lag

/-!
# A table's block at `t`

A table block's relation is `(P w_r + z²) R + w_r z Q = P' w_r + z²`, `z` the verifier's `Z_act(t)` from the count's
bits (**`active_eq_zact`**, `activeOf_at`), `P`, `P'` its part's pull and push (`part_eval`); it is the exact numerator
`(R P + P') Z_pad + (R + 1) Z_act = Q w_r` at `t` times `Z_act(t)`, with `Z_act(t) Z_pad(t) = w_r(t)` (`zact_zpad`,
`leafAlg_table_at`): **`table_rel`**.
-/

@[expose] public section

open Polynomial

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.AtT
  Pi1.Complete.Core.Values Pi1.Complete.Core.HeapProof Pi1.Complete.Core.Quot
open Base.Novel (nov novE)

/-! ## The algebra -/

/-- **A table's leaf identity at `t`** from the numerator's and `Z_act Z_pad = w_r` there. -/
theorem leafAlg_table_at {R P P' Q za zp wr : E} (hN : R * (P * zp + za) + P' * zp + za = Q * wr)
    (hZ : za * zp = wr) : (P * wr + za * za) * R + (wr * za) * Q = P' * wr + za * za := by
  linear_combination za * hN - (R * P + P') * hZ + (wr * za * Q - P' * wr - za * za) * Base.two_eq_zero_E

/-! ## `Z_act` from the count's bits -/

theorem bit_at {rows r b : ℕ} (hrows : rows < 2 ^ 32) (hb : b ≤ r) (hb64 : b < 64) :
    ((List.range (r + 1)).map fun b ↦ eBits (eK rows.toUInt64) b 1)[b]! = if rows.testBit b then 1 else 0 := by
  rw [list_getElem!_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  rw [Pi1.Ids.eBits_one _ hb64, Pi1.Ids.toNat_eK rows hrows]

/-- **The verifier's `Z_act(t)`** from the count's bits is `Z_act`'s value at `t`. -/
theorem active_eq_zact {rows r : ℕ} (hr : r ≤ 31) (hrows : rows ≤ 2 ^ r) (w : List E) (t : E)
    (hw : ∀ b ≤ r, w[b]! = QuotientSecurity.sq^[b] t) :
    activeVanishingFromBitsE w ((List.range (r + 1)).map fun b ↦ eBits (eK rows.toUInt64) b 1) r =
      (vanP (activeFactors rows r)).eval t := by
  have h32 : 2 ^ r ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hr
  have hrows32 : rows < 2 ^ 32 := by omega
  unfold activeVanishingFromBitsE
  rw [Ids.TowerNet.foldl_mul_gen, FlockCore.Skip.list_prod_map_range, vanP_eval_at, bit_at hrows32 le_rfl (by omega), hw r le_rfl]
  by_cases hfull : rows = 2 ^ r
  · subst hfull
    rw [Finset.prod_eq_one (fun b hb ↦ ?_), Nat.testBit_two_pow_self]
    swap
    · have hb' := Finset.mem_range.mp hb
      rw [bit_at hrows32 hb'.le (by omega), Nat.testBit_two_pow_of_ne (by omega)]
      simp
    simp only [activeFactors, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      ofK_pointK (show 0 < 2 ^ 32 by norm_num), Pi1.Ids.pointE_zero, mul_one, add_zero, one_mul]
    linear_combination Base.two_eq_zero_E
  · have hlt : rows < 2 ^ r := lt_of_le_of_ne hrows hfull
    rw [Nat.testBit_eq_false_of_lt hlt]
    simp only [activeFactors, hfull, ↓reduceIte]
    rw [filterMap_pairs _ (rows.testBit ·) (fun b ↦ (b, 2 ^ (r - b) - 2)), List.map_map,
      prod_filterMap_ite, List.map_reverse, List.prod_reverse, FlockCore.Skip.list_prod_map_range]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, one_mul]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hb' := Finset.mem_range.mp hb
    have hpt : 2 ^ (r - b) - 2 < 2 ^ 32 := by
      have : 2 ^ (r - b) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [bit_at hrows32 hb'.le (by omega), hw b hb'.le]
    simp only [Function.comp_apply]
    split_ifs
    · rw [ofK_pointK hpt, cosetOffset]
      linear_combination Base.two_eq_zero_E
    · simp

/-- **The verifier's `Z_act` of table `o`** at `t`. -/
theorem activeOf_at (trace : Trace) (t : E) {o rows : ℕ} (hro : trace.shape.tableRows[o]? = some rows) :
    (activeOf trace t)[o]! = activeVanishingFromBitsE (digitsAt trace.shape t)
      ((List.range (log2Ceil rows + 1)).map fun b ↦ eBits (eK rows.toUInt64) b 1) (log2Ceil rows) := by
  have h : activeOf trace t = trace.shape.tableRows.map fun rows ↦ activeVanishingFromBitsE (digitsAt trace.shape t)
      ((List.range (log2Ceil rows + 1)).map fun b ↦ eBits (eK rows.toUInt64) b 1) (log2Ceil rows) := by
    unfold activeOf countBitsE countsE Shape.heights
    rw [List.zip_map', List.map_map, List.zip_map', List.map_map]
    rfl
  rw [h, list_getElem!_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_map, hro]
  rfl

/-! ## The relation -/

section Rel

variable {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Bytes} {c beta gamma : E}
  {heap : Array E}

/-- The tables' flushes' degrees: `max (1 + Σ pull, Σ push) ≤ 64`. -/
theorem tables_max_degree : ∀ t < nTables,
    max (1 + ((tables.getD t default).flushes.pull.map tupleDegree).sum)
      ((tables.getD t default).flushes.push.map tupleDegree).sum ≤ 64 := by
  decide +kernel

theorem tableLeafCount_lt {o r : ℕ} (ho : o < nTables) :
    tableLeafCount (tables.getD o default) r < 2 ^ (r + 6) := by
  have hm := tables_max_degree o ho
  unfold tableLeafCount Spec.Pi1.degree
  simp only
  set n := 2 ^ r
  have hn : 1 ≤ n := Nat.one_le_two_pow
  have hp : 2 ^ (r + 6) = 64 * n := by rw [pow_add]; ring
  rw [hp]
  have := Nat.mul_le_mul_right (n - 1) hm
  have h64 : 64 * (n - 1) + n ≤ 64 * n + n - 64 := by omega
  omega

/-- **A table leaf's count has at most `r + 6` bits**: fewer than `t`'s digits, and at most `36` at a level `r ≤ 25`. -/
theorem tableLeafCount_log2 (shape : Shape) {o r : ℕ} (ho : o < nTables) (hr : r ≤ shape.constraintVars)
    (h25 : r ≤ 25) :
    Nat.log2 (tableLeafCount (tables.getD o default) r) < digitCount shape ∧
      Nat.log2 (tableLeafCount (tables.getD o default) r) + 1 ≤ 36 := by
  have hd : digitCount shape = max shape.heap.h (shape.constraintVars + 4) + 2 := rfl
  have hlog : Nat.log2 (tableLeafCount (tables.getD o default) r) < r + 6 := by
    by_cases h0 : tableLeafCount (tables.getD o default) r = 0
    · rw [h0, Nat.log2_zero]; omega
    · exact log2_lt_of_lt h0 (tableLeafCount_lt ho)
  omega

/-- **A table block's rows**: the block's level is its table's height `log2Ceil rows`, `rows` its row count, with
`2^(r-1) < rows ≤ 2^r`. -/
theorem table_block_rows (hF : TraceFacts trace program publicInput) {b : Block} {o : ℕ}
    (hbm : b ∈ trace.shape.heap.blocks) (hk : b.leaves = .table o) (U : UsedFacts trace b) :
    ∃ rows, trace.shape.tableRows[o]? = some rows ∧ trace.shape.heights.getD o 0 = log2Ceil rows ∧
      trace.shape.tableRows.getD o 0 = rows ∧ b.r = trace.shape.heights.getD o 0 ∧ rows ≤ 2 ^ b.r ∧
      ∀ t', b.leaves = .table t' →
        2 ^ (b.r - 1) < trace.shape.tableRows.getD t' 0 ∧ trace.shape.tableRows.getD t' 0 ≤ 2 ^ b.r := by
  have hu : b.leaves ≠ .unused := by rw [hk]; simp
  obtain ⟨hr, htl⟩ := HeapProof.used_block hF.valid hbm hu
  have hr' : b.r = trace.shape.heights.getD o 0 := by rw [hr, hk]; rfl
  obtain ⟨rows, hro⟩ : ∃ rows, trace.shape.tableRows[o]? = some rows := by
    rcases hv : trace.shape.tableRows[o]? with _ | rows
    · exfalso
      have : trace.shape.heights.getD o 0 = 0 := by
        unfold Shape.heights; rw [List.getD_eq_getElem?_getD, List.getElem?_map, hv]; rfl
      have := U.hr2; omega
    · exact ⟨rows, rfl⟩
  have hh : trace.shape.heights.getD o 0 = log2Ceil rows := by
    unfold Shape.heights; rw [List.getD_eq_getElem?_getD, List.getElem?_map, hro]; rfl
  have hrw : trace.shape.tableRows.getD o 0 = rows := by rw [List.getD_eq_getElem?_getD, hro]; rfl
  have hrle : rows ≤ 2 ^ b.r := by rw [hr', ← hrw]; exact hF.rows_le o (htl o hk)
  refine ⟨rows, hro, hh, hrw, hr', hrle, fun t' ht' ↦ ?_⟩
  rw [hk] at ht'
  cases ht'
  rw [hrw]
  refine ⟨?_, hrle⟩
  rw [hr', hh]
  exact two_pow_pred_lt (by rw [← hh, ← hr']; have := U.hr2; omega)

/-- **A table block's relation holds.** -/
theorem table_rel (hFA : flushesAgree = true) (hF : TraceFacts trace program publicInput)
    (hH : HeapFacts trace program (eqTableE (busSquares c 4)) beta heap) {b : Block} {i : ℕ}
    (hbi : (b, i) ∈ trace.shape.heap.blocks.zipIdx) {o : ℕ} (hk : b.leaves = .table o) (U : UsedFacts trace b)
    (t : E) :
    RelationHolds (hst trace program (c2At trace program c beta gamma heap))
      (blockRel trace.shape.heap.h (activeOf trace t) (digitsAt trace.shape t)
        (mOf trace program c beta gamma t heap) (b, i)) := by
  have hu : b.leaves ≠ .unused := by rw [hk]; simp
  have hbm : b ∈ trace.shape.heap.blocks := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hbi)
  have ho : o < nTables := (HeapProof.used_block hF.valid hbm hu).2 o hk
  obtain ⟨rows, hro, hh, hrw, hr', hrle, hrows⟩ := table_block_rows hF hbm hk U
  have hhon := leafQuotOf_honest hF.valid hH hbm hu U.hr2 U.hr25 hrows
  have hcnt : (c2Leaf trace program (busSquares c 4) beta heap b).count =
      tableLeafCount (tables.getD o default) b.r := by
    simp only [c2Leaf, hk]; rfl
  have hld : leafData (activeOf trace t) (digitsAt trace.shape t) (mOf trace program c beta gamma t heap) b =
      (((mOf trace program c beta gamma t heap).parts.toArray[o]!).pull * (digitsAt trace.shape t)[b.r]! +
          (activeOf trace t)[o]! * (activeOf trace t)[o]!,
        ((mOf trace program c beta gamma t heap).parts.toArray[o]!).push * (digitsAt trace.shape t)[b.r]! +
          (activeOf trace t)[o]! * (activeOf trace t)[o]!,
        tableLeafCount (tables.getD o default) b.r, (digitsAt trace.shape t)[b.r]! * (activeOf trace t)[o]!) := by
    simp only [leafData, hk]
  obtain ⟨hlog', h36⟩ := tableLeafCount_log2 trace.shape ho
    (by rw [hr']; exact height_le_constraintVars trace.shape o) U.hr25
  refine used_of_alg hH hbi hu U t hhon.2.1 hhon.2.2 (by rw [hld, hcnt]) (by rw [hcnt]; exact hlog')
    (by rw [hcnt]; exact h36) ?_
  rw [hld]
  dsimp only
  -- `Z_act(t)` and the part
  have hz : (activeOf trace t)[o]! = (vanP (activeFactors rows b.r)).eval t := by
    rw [activeOf_at trace t hro, ← hh, ← hr']
    exact active_eq_zact (by have := U.hr25; omega) hrle _ t fun b' hb' ↦ digit_r t (by have := U.hrt; omega)
  obtain ⟨hpl, hps⟩ := part_eval hFA hF (c2At trace program c beta gamma heap) (busSquares c 4)
    (length_busSquares c 4) beta gamma t ho
  have hpl' : ((mOf trace program c beta gamma t heap).parts.toArray[o]!).pull = _ := hpl
  have hps' : ((mOf trace program c beta gamma t heap).parts.toArray[o]!).push = _ := hps
  rw [hpl', hps', hz, digit_r t U.hrt]
  -- the numerator's identity at `t`
  have hex := leafNum_exact hF.valid hH hbm hu U.hr2 U.hr25 hrows
  simp only [leafNumOf, hk, Quot.tableNum] at hex
  have hev := congrArg (Polynomial.eval t) hex
  simp only [Polynomial.eval_add, Polynomial.eval_mul, QuotientSecurity.digitPoly_eval] at hev
  have hZ := zact_zpad (rows := rows) (r := b.r) (by have := U.hr25; omega) t
  have hRb : blockR heap b = blockPoly (trace.shape.heights.getD o 0) heap b.position := by
    unfold blockR blockPoly novE; rw [hr']
  have hQ : leafQ trace program (busSquares c 4) beta heap b =
      nov 0 Spec.Membership.basisSize
        (fun a ↦ (leafQuotOf trace program heap (eqTableE (busSquares c 4)) beta b).novel.getD a 0) := rfl
  rw [hRb, hQ]
  rw [hrw, ← hr'] at hev
  rw [← hr']
  exact leafAlg_table_at hev hZ

end Rel

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.active_eq_zact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.active_eq_zact

/-- info: 'Pi1.Complete.Core.Assemble.table_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.table_rel
