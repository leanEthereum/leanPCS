-- New here: the memory's and the bytecode's block relations at `t` (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.Used.Plain

/-!
# The memory's and the bytecode's blocks

**`memory_rel`**, **`bytecode_rel`**: on the honest stacks, a memory or bytecode block's relation holds at every `t`
(`used_of_alg` with the numerator's identity at `t`, `leafAlg_plain`, and the verifier's pull and push as the
fingerprints of the columns at `t`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial QuotientSecurity

namespace Pi1.Complete.Core.Assemble

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.AtT
  Pi1.Complete.Core.Values Pi1.Complete.Core.HeapProof Pi1.Complete.Core.Quot
open Membership.Completeness.Novel (nov)

section Rels

variable {trace : Trace} {program : Spec.KeccakVm.Program} {publicInput : Bytes} {c beta gamma : E}
  {heap : Array E}

theorem weights_two (c : E) :
    (UniStatement.eqKernel (busSquares c 4)).toList[2]! = (eqTableE (busSquares c 4)).getD 2 0 := by
  rw [uniEqKernel_eq, getElem!_toList]

theorem count_plain {r : ℕ} (h : 2 ≤ r) : Spec.Pi1.degree (2 * (2 ^ r - 1)) (2 ^ r) + 1 = 2 ^ r - 1 := by
  have : 4 ≤ 2 ^ r := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
    simpa using this
  unfold Spec.Pi1.degree
  omega

theorem log2_plain {r n : ℕ} (h : 2 ≤ r) (hn : r ≤ n) : Nat.log2 (2 ^ r - 1) < n := by
  have : 4 ≤ 2 ^ r := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
    simpa using this
  have := log2_lt_of_lt (n := 2 ^ r - 1) (k := r) (by omega) (by omega)
  omega

/-- **A memory block's relation holds.** -/
theorem memory_rel (hR : readsAgree = true) (hF : TraceFacts trace program publicInput)
    (hH : HeapFacts trace program (eqTableE (busSquares c 4)) beta heap) {b : Block} {i : ℕ}
    (hbi : (b, i) ∈ trace.shape.heap.blocks.zipIdx) (hk : b.leaves = .memory) (U : UsedFacts trace b) (t : E) :
    RelationHolds (hst trace program (c2At trace program c beta gamma heap))
      (blockRel trace.shape.heap.h (activeOf trace t) (digitsAt trace.shape t)
        (mOf trace program c beta gamma t heap) (b, i)) := by
  have hu : b.leaves ≠ .unused := by rw [hk]; simp
  have hbm : b ∈ trace.shape.heap.blocks := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hbi)
  obtain ⟨hr, -⟩ := block_r hF.valid hbm hu
  have hr' : b.r = trace.shape.logMemory := by rw [hr, hk]; rfl
  have hrows : ∀ t, b.leaves = .table t →
      2 ^ (b.r - 1) < trace.shape.tableRows.getD t 0 ∧ trace.shape.tableRows.getD t 0 ≤ 2 ^ b.r :=
    fun t ht ↦ by rw [hk] at ht; cases ht
  have hhon := leafQuotOf_honest hF.valid hH hbm hu U.hr2 U.hr25 hrows
  have hcnt : (c2Leaf trace program (busSquares c 4) beta heap b).count = 2 ^ b.r - 1 := by
    simp only [c2Leaf, hk]; rfl
  have hld : leafData (activeOf trace t) (digitsAt trace.shape t) (mOf trace program c beta gamma t heap) b =
      ((mOf trace program c beta gamma t heap).memoryPull, (mOf trace program c beta gamma t heap).memoryPush,
        Spec.Pi1.degree (2 * (2 ^ b.r - 1)) (2 ^ b.r) + 1, (digitsAt trace.shape t)[b.r]!) := by
    simp only [leafData, hk]
  have h36 : Nat.log2 (c2Leaf trace program (busSquares c 4) beta heap b).count + 1 ≤ 36 := by
    rw [hcnt]
    have := log2_plain U.hr2 (le_refl b.r)
    have := U.hr25
    omega
  refine used_of_alg hH hbi hu U t hhon.2.1 hhon.2.2 (by rw [hld, hcnt]; exact count_plain U.hr2)
    (by rw [hcnt]; exact log2_plain U.hr2 U.hrt.le) h36 ?_
  rw [hld]
  dsimp only
  -- the numerator's identity at `t`
  have hex := leafNum_exact hF.valid hH hbm hu U.hr2 U.hr25 hrows
  simp only [leafNumOf, hk, memNum] at hex
  have halg := leafAlg_plain hex t
  rw [memPrintP_eval, memPrintP_eval] at halg
  have hm : ∀ k < 4, (memPoly trace.shape.logMemory ((honestMemory trace).getD k #[])).eval t =
      memoryAt trace.shape (c1Of trace) (digitsAt trace.shape t) k := fun k hk ↦ by
    rw [honestMemory_getD trace hk, memAt_eval hF (c2At trace program c beta gamma heap) t hk]
  rw [hm 0 (by norm_num), hm 1 (by norm_num), hm 2 (by norm_num), hm 3 (by norm_num), Polynomial.eval_one,
    ← address_eval trace program U.hlm t] at halg
  -- the verifier's pull and push
  obtain ⟨hpull, hpush, -, -⟩ := mainRelsE_plain trace.shape (publicWords trace.publicInput) (busSquares c 4)
    (UniStatement.eqKernel (busSquares c 4)).toList beta gamma t (digitsAt trace.shape t)
    (valuesAt trace (c1Of trace) (setupOf trace program) (c2At trace program c beta gamma heap) (busSquares c 4) beta t)
  rw [seven_eq_drop trace program c beta gamma t heap hR] at hpull hpush
  have hpull' : (mOf trace program c beta gamma t heap).memoryPull =
      (seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t).getD 2 0 := hpull
  have hpush' : (mOf trace program c beta gamma t heap).memoryPush =
      (seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t).getD 2 0 +
        (UniStatement.eqKernel (busSquares c 4)).toList[2]! *
          (1 + (seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t).getD 0 0) :=
    hpush
  rw [hpush', hpull', seven_0, seven, sevenOf_getD2, weights_two, digit_r t U.hrt]
  have hRb : blockR heap b = blockPoly trace.shape.logMemory heap b.position := by
    unfold blockR blockPoly heapPoly; rw [hr']
  have hQ : leafQ trace program (busSquares c 4) beta heap b =
      nov 0 Spec.Membership.basisSize
        (fun a ↦ (leafQuotOf trace program heap (eqTableE (busSquares c 4)) beta b).novel.getD a 0) := rfl
  rw [hRb, hQ]
  rw [memoryPrint_one _ _ _ (memoryAt trace.shape (c1Of trace) (digitsAt trace.shape t) 3)] at halg
  linear_combination halg

/-- **A bytecode block's relation holds.** -/
theorem bytecode_rel (hR : readsAgree = true) (hF : TraceFacts trace program publicInput)
    (hH : HeapFacts trace program (eqTableE (busSquares c 4)) beta heap) {b : Block} {i : ℕ}
    (hbi : (b, i) ∈ trace.shape.heap.blocks.zipIdx) (hk : b.leaves = .bytecode) (U : UsedFacts trace b) (t : E) :
    RelationHolds (hst trace program (c2At trace program c beta gamma heap))
      (blockRel trace.shape.heap.h (activeOf trace t) (digitsAt trace.shape t)
        (mOf trace program c beta gamma t heap) (b, i)) := by
  have hu : b.leaves ≠ .unused := by rw [hk]; simp
  have hbm : b ∈ trace.shape.heap.blocks := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hbi)
  obtain ⟨hr, -⟩ := block_r hF.valid hbm hu
  have hr' : b.r = trace.shape.logBytecode := by rw [hr, hk]; rfl
  have hrows : ∀ t, b.leaves = .table t →
      2 ^ (b.r - 1) < trace.shape.tableRows.getD t 0 ∧ trace.shape.tableRows.getD t 0 ≤ 2 ^ b.r :=
    fun t ht ↦ by rw [hk] at ht; cases ht
  have hhon := leafQuotOf_honest hF.valid hH hbm hu U.hr2 U.hr25 hrows
  have hcnt : (c2Leaf trace program (busSquares c 4) beta heap b).count = 2 ^ b.r - 1 := by
    simp only [c2Leaf, hk]; rfl
  have hld : leafData (activeOf trace t) (digitsAt trace.shape t) (mOf trace program c beta gamma t heap) b =
      ((mOf trace program c beta gamma t heap).bytecodePull, (mOf trace program c beta gamma t heap).bytecodePush,
        Spec.Pi1.degree (2 * (2 ^ b.r - 1)) (2 ^ b.r) + 1, (digitsAt trace.shape t)[b.r]!) := by
    simp only [leafData, hk]
  have h36 : Nat.log2 (c2Leaf trace program (busSquares c 4) beta heap b).count + 1 ≤ 36 := by
    rw [hcnt]
    have := log2_plain U.hr2 (le_refl b.r)
    have := U.hr25
    omega
  refine used_of_alg hH hbi hu U t hhon.2.1 hhon.2.2 (by rw [hld, hcnt]; exact count_plain U.hr2)
    (by rw [hcnt]; exact log2_plain U.hr2 U.hrt.le) h36 ?_
  rw [hld]
  dsimp only
  set lb := trace.shape.logBytecode
  set W := eqTableE (busSquares c 4)
  set F := bytecodeFinalAt trace.shape (c1Of trace) (digitsAt trace.shape t)
  set S : ℕ → E := fun s ↦ (memPoly lb ((honestSlots lb program).getD s #[])).eval t
  -- the numerator's identity at `t`
  have hex := leafNum_exact hF.valid hH hbm hu U.hr2 U.hr25 hrows
  simp only [leafNumOf, hk, bcNum] at hex
  have halg := leafAlg_plain hex t
  rw [bcPrintP_eval, bcPrintP_eval] at halg
  have hslot : ∀ two : E[X], ∀ s < 16, (slotPolys lb ((honestSlots lb program).getD · #[]) two s).eval t =
      if s = 2 then two.eval t else S s := fun two s _ ↦ by
    unfold slotPolys; split_ifs <;> rfl
  have hF' : (memPoly lb (novelK lb trace.bytecodeFinal)).eval t = F :=
    (finalAt_eval hF (c2At trace program c beta gamma heap) t U.hlb).symm
  rw [bytecodePrint_congr W beta (hslot _), bytecodePrint_congr W beta (hslot 1), hF', Polynomial.eval_one,
    bcPrint_one W beta F S] at halg
  -- the verifier's pull and push
  obtain ⟨-, -, hpull, hpush⟩ := mainRelsE_plain trace.shape (publicWords trace.publicInput) (busSquares c 4)
    (UniStatement.eqKernel (busSquares c 4)).toList beta gamma t (digitsAt trace.shape t)
    (valuesAt trace (c1Of trace) (setupOf trace program) (c2At trace program c beta gamma heap) (busSquares c 4) beta t)
  rw [seven_eq_drop trace program c beta gamma t heap hR] at hpull hpush
  have hpull' : (mOf trace program c beta gamma t heap).bytecodePull =
      (seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t).getD 4 0 := hpull
  have hpush' : (mOf trace program c beta gamma t heap).bytecodePush =
      (seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t).getD 4 0 +
        (UniStatement.eqKernel (busSquares c 4)).toList[2]! *
          (1 + (seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t).getD 3 0) :=
    hpush
  have hpv : (seven trace program (c2At trace program c beta gamma heap) (busSquares c 4) beta t).getD 4 0 =
      bytecodePrint W beta (fun s ↦ if s = 2 then F else S s) := by
    rw [seven, sevenOf_getD4, bcPull_eq]
    refine bytecodePrint_congr W beta fun s hs ↦ ?_
    split_ifs
    · rfl
    · exact slot_eval trace program U.hlm hs U.hlb t
  rw [hpush', hpull', seven_3, hpv, weights_two, digit_r t U.hrt]
  have hRb : blockR heap b = blockPoly lb heap b.position := by
    unfold blockR blockPoly heapPoly; rw [hr']
  have hQ : leafQ trace program (busSquares c 4) beta heap b =
      nov 0 Spec.Membership.basisSize
        (fun a ↦ (leafQuotOf trace program heap (eqTableE (busSquares c 4)) beta b).novel.getD a 0) := rfl
  rw [hRb, hQ]
  linear_combination halg

end Rels

end Pi1.Complete.Core.Assemble

end

/-- info: 'Pi1.Complete.Core.Assemble.memory_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.memory_rel

/-- info: 'Pi1.Complete.Core.Assemble.bytecode_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Assemble.bytecode_rel
