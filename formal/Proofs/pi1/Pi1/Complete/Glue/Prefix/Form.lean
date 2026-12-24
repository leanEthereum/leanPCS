-- New here: the verifier's prefix (`reduceCombined`) as its reads and draws, then a pure function of them.
module

public import Pi1.Complete.Glue.Prefix.Steps
public import Pi1.Complete.NaturalC

/-!
# The verifier's prefix, normalised

`Spec.Pi1.Prover.reduceCombined` (`reduce` before its batch) reads the stream in a fixed order and computes everything
else from what it read and drew. **`reduceCombined_eq_nf`**: at a valid shape it is `nfProg`: the six row counts
(each with its range checks and bits, as `reduce` reads them), `C1`'s root and out-of-domain answer, the bus's wide
draw, Flock (`verifyWalked`, kept whole), `C2`'s root and out-of-domain answer, the point draw, the values at `t`
(`valuesCount` of them), the late draw, then **`outE`**: the soundness side's pure relations at `t` (`mainRelsE`,
`heapRelationsE`), Flock's ring-switch relation, the combination by `ρ`, the layouts, the ring map and `λ`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Flock

/-- **The prefix's output** from what it read and drew (`finalE`'s part before the batch). -/
def outE (shape : Shape) (pw : List E) (countBits : List (List E)) (root1 : E × E) (ood1 : E) (bus : List E)
    (fl : List E × List E) (root2 : E × E) (ood2 : E) (pointDraw vals late : List E) : CombinedOut E :=
  let heights := shape.heights
  let (c, beta, gamma) := (bus[0]!, bus[1]!, bus[2]!)
  let alphas := squaresE c 4
  let weights := (UniStatement.eqKernel alphas).toList
  let t := pointDraw[0]!
  let w := digitsE t (max shape.heap.h (shape.constraintVars + 4) + 2)
  let active := (countBits.zip heights).map fun (bs, r) ↦ activeVanishingFromBitsE w bs r
  let m := mainRelsE shape pw alphas weights beta gamma t w vals
  let (relations, leafChunks) := heapRelationsE shape active weights beta w m m.relations
  let ringMap := pointDraw.drop 1 ++ [late[2]!, late[3]!]
  let relations := relations.push ⟨[⟨.qflock, fl.1, ringTwist, 1⟩], targetE fl.2 ringMap⟩
  ⟨(root1, root2), (ood1, ood2), relations.size,
    commitments.filterMap fun c ↦ (combineE relations.toList c late[0]!).map (c, ·),
    stackLayouts shape (c2Columns shape.heap.h (chunks (constraintCount shape)) leafChunks.toList), ringMap, late[1]!⟩

section Prog

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **The prefix as its reads and draws**, then `outE`. -/
def nfProg (shape : Shape) (pw : List E) : ChannelM m (CombinedOut E) := do
  let countBits ← shape.heights.mapM fun r ↦ do
    let count ← Channel.nextInteger (S := E) (M := ChannelM m) 4
    Channel.requireZero (S := E) (M := ChannelM m) (eBits count (r + 1) 32)
    Channel.requireZero (S := E) (M := ChannelM m) (eBits count r 1 * eBits count 0 r)
    pure ((List.range (r + 1)).map fun b ↦ eBits count b 1)
  let root1 ← Channel.nextRoot (S := E) (M := ChannelM m)
  let ood1 ← Channel.nextScalar (S := E) (M := ChannelM m)
  let bus ← Channel.sampleWide (S := E) (M := ChannelM m) 4
  let fl ← (verifyWalked (keccakR1csLogSize + shape.heights.getD opSha3 0) skip bus[3]! : ChannelM m _)
  let root2 ← Channel.nextRoot (S := E) (M := ChannelM m)
  let ood2 ← Channel.nextScalar (S := E) (M := ChannelM m)
  let pointDraw ← Channel.sampleWide (S := E) (M := ChannelM m) 5
  let vals ← nextScalars (S := E) (M := ChannelM m) valuesCount
  let late ← Channel.sampleWide (S := E) (M := ChannelM m) 4
  pure (outE shape pw countBits root1 ood1 bus fl root2 ood2 pointDraw vals late)

set_option maxHeartbeats 8000000 in
/-- **The prefix is its normal form** at a valid shape. -/
theorem reduceCombined_eq_nf (shape : Shape) (hv : shape.validate = true) (pw : List E) :
    (reduceCombined shape pw : ChannelM m (CombinedOut E)) = nfProg shape pw := by
  unfold reduceCombined nfProg
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, bits_eq, mul_eq, add_eq, one_eq, zero_eq,
    const_eq, mapM_pure_fun, squares_eq, eqKernel_eq, digits_eq, activeVanishingFromBits_eq,
    tablePart_eq _ _ _ (length_weights _), constraintRelation_eq, quotientTerms_eq, combine_eq,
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
  simp only [pure_bind, filterMapM_pure]
  refine bind_congr fun late ↦ ?_
  have hfr : ∀ (st : Array (TablePart E) × Array (Relation E)) (step : Array (TablePart E) × Array (Relation E) →
      KeccakVm.Table → List E → Array (TablePart E) × Array (Relation E)),
      foldReads step tableReadsE KeccakVm.tables st (tv ++ [memoryFinalCount, address, memoryPull, bytecodeFinalCount,
        bytecodePull, heapValue, constraintValue]) = foldReads step tableReadsE KeccakVm.tables st tv :=
    fun st step ↦ foldReads_append _ _ _ _ _ _ htv
  have hd7 : (tv ++ [memoryFinalCount, address, memoryPull, bytecodeFinalCount, bytecodePull, heapValue,
      constraintValue]).drop (KeccakVm.tables.map tableReadsE).sum = [memoryFinalCount, address, memoryPull,
      bytecodeFinalCount, bytecodePull, heapValue, constraintValue] := List.drop_left' htv
  simp only [outE, mainRelsE, heapRelationsE, hfr, hd7, List.getD_cons_succ, List.getD_cons_zero]
  simp only [heapBlockStepE_fields]

end Prog

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.reduceCombined_eq_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.reduceCombined_eq_nf
