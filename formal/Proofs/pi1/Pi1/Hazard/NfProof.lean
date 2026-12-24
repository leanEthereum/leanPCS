-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.Nf

/-!
# The verifier's prefix before its merges is its normal form

**`reduceRels_eq_nf`**: at a valid shape, on `E` in every lawful monad, `Pi1.Hazard.reduceRels` is `nfRels`: its reads
and draws, then `outRelsE` (the proof of `Pi1.Complete.Glue.reduceCombined_eq_nf`, stopped before the merges).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Hazard

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Pi1.Flock

variable {m : Type → Type} [Monad m] [LawfulMonad m]

set_option maxHeartbeats 8000000 in
/-- **The prefix before its merges is its normal form** at a valid shape. -/
theorem reduceRels_eq_nf (shape : Shape) (hv : shape.validate = true) (pw : List E) :
    (reduceRels shape pw : ChannelM m (RelsOut E)) = nfRels shape pw := by
  unfold reduceRels nfRels
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, bits_eq, mul_eq, add_eq, one_eq, zero_eq,
    const_eq, mapM_pure_fun, squares_eq, eqKernel_eq, digits_eq, activeVanishingFromBits_eq,
    tablePart_eq _ _ _ (length_weights _), constraintRelation_eq, quotientTerms_eq,
    Pi1.Sound.Code.target_eq, equalRelation_eq, ite_pure, bind_assoc, map_bind, bind_map_left, valuesCount,
    nextScalars_add, nextScalars_seven_bind]
  refine bind_congr fun countBits ↦ bind_congr fun root1 ↦ bind_congr fun ood1 ↦ bind_congr fun bus ↦
    bind_congr fun fl ↦ bind_congr fun root2 ↦ bind_congr fun ood2 ↦ bind_congr fun pointDraw ↦ ?_
  rw [foldlM_reads_var _ tableReadsE (mainTableStepE shape.heights (UniStatement.eqKernel (squaresE bus[0]! 4)).toList
    bus[1]! (digitsE pointDraw[0]! (max shape.heap.h (shape.constraintVars + 4) + 2))) (fun s table ↦ by
      simp [mainTableStepE, map_eq_bind_pure_comp])]
  simp only [bind_map_left]
  refine nextScalars_bind_congr _ fun tv htv ↦ ?_
  refine bind_congr fun memoryFinalCount ↦ bind_congr fun address ↦ bind_congr fun memoryPull ↦
    bind_congr fun bytecodeFinalCount ↦ bind_congr fun bytecodePull ↦ bind_congr fun heapValue ↦
    bind_congr fun constraintValue ↦ ?_
  rw [foldlM_congr_pure _ (heapBlockStepE shape.heap.h
    (((countBits).zip shape.heights).map fun a ↦
      activeVanishingFromBitsE (digitsE pointDraw[0]! (max shape.heap.h (shape.constraintVars + 4) + 2)) a.1 a.2)
    (digitsE pointDraw[0]! (max shape.heap.h (shape.constraintVars + 4) + 2))
    ⟨(foldReads (mainTableStepE shape.heights (UniStatement.eqKernel (squaresE bus[0]! 4)).toList bus[1]!
        (digitsE pointDraw[0]! (max shape.heap.h (shape.constraintVars + 4) + 2))) tableReadsE KeccakVm.tables
        (#[], #[]) tv).1.toList, #[], memoryPull,
      memoryPull + (UniStatement.eqKernel (squaresE bus[0]! 4)).toList[2]! * (1 + memoryFinalCount), bytecodePull,
      bytecodePull + (UniStatement.eqKernel (squaresE bus[0]! 4)).toList[2]! * (1 + bytecodeFinalCount), 0, 0⟩)
    (fun acc bi ↦ ?_)]
  swap
  · obtain ⟨rels, lcs⟩ := acc
    obtain ⟨block, index⟩ := bi
    unfold heapBlockStepE
    rcases hb : block.leaves with _ | _ | t | _ <;> simp [hb]
  simp only [pure_bind]
  refine bind_congr fun late ↦ ?_
  have hfr : ∀ (st : Array (TablePart E) × Array (Relation E)) (step : Array (TablePart E) × Array (Relation E) →
      KeccakVm.Table → List E → Array (TablePart E) × Array (Relation E)),
      foldReads step tableReadsE KeccakVm.tables st (tv ++ [memoryFinalCount, address, memoryPull, bytecodeFinalCount,
        bytecodePull, heapValue, constraintValue]) = foldReads step tableReadsE KeccakVm.tables st tv :=
    fun st step ↦ foldReads_append _ _ _ _ _ _ htv
  have hd7 : (tv ++ [memoryFinalCount, address, memoryPull, bytecodeFinalCount, bytecodePull, heapValue,
      constraintValue]).drop (KeccakVm.tables.map tableReadsE).sum = [memoryFinalCount, address, memoryPull,
      bytecodeFinalCount, bytecodePull, heapValue, constraintValue] := List.drop_left' htv
  simp only [outRelsE, mainRelsE, heapRelationsE, hfr, hd7, List.getD_cons_succ, List.getD_cons_zero]
  simp only [heapBlockStepE_fields]

end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.reduceRels_eq_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.reduceRels_eq_nf
