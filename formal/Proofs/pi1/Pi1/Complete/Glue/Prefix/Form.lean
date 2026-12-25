-- New here: the verifier's prefix (`reduceRels`, `reduceCombined`) as its reads and draws, then a pure function of them.
module

public import Pi1.Complete.Glue.Prefix.Steps
public import Pi1.Complete.NaturalC
public import Pi1.Hazard.Split

/-!
# The verifier's prefix, normalised

`Pi1.Hazard.reduceRels` (`reduce` before its merges) reads the stream in a fixed order and computes everything else
from what it read and drew. **`Pi1.Hazard.reduceRels_eq_nf`**: at a valid shape it is `nfRels`, `prefixReads` (the six
row counts, each with its range checks and bits, as `reduce` reads them; `C1`'s root and out-of-domain answer; the
bus's wide draw; Flock, `verifyWalked`, kept whole; `C2`'s root and out-of-domain answer; the point draw; the values at
`t`, `valuesCount` of them; the late draw), then **`outRelsE`**: the soundness side's pure relations at `t`
(`mainRelsE`, `heapRelationsE`), Flock's ring-switch relation, the layouts, the ring map, `ρ`, `λ`, `t` and Flock's
point.

**`reduceCombined_eq_nf`**: `Spec.Pi1.Prover.reduceCombined` (`reduce` before its batch) is `reduceRels` then the merges
(`Pi1.Hazard.reduceCombined_eq_rels`), so at a valid shape it is `nfProg`: `prefixReads`, then **`outE`**,
`outRelsE`'s output with the combination by `ρ`.
-/

@[expose] public section

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Flock

namespace Pi1.Complete.Glue

section Prog

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **The prefix's reads and draws**, in `reduce`'s order: the six row counts (each with its range checks and bits),
`C1`'s root and out-of-domain answer, the bus's wide draw, Flock (`verifyWalked`), `C2`'s root and out-of-domain
answer, the point draw, the values at `t`, the late draw; then `out` of them. -/
def prefixReads {α : Type} (shape : Shape) (out : List (List E) → E × E → E → List E → List E × List E → E × E → E →
    List E → List E → List E → α) : ChannelM m α := do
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
  pure (out countBits root1 ood1 bus fl root2 ood2 pointDraw vals late)

end Prog

end Pi1.Complete.Glue

namespace Pi1.Hazard

/-- **The prefix's output** from what it read and drew. -/
def outRelsE (shape : Shape) (pw : List E) (countBits : List (List E)) (root1 : E × E) (ood1 : E) (bus : List E)
    (fl : List E × List E) (root2 : E × E) (ood2 : E) (pointDraw vals late : List E) : RelsOut E :=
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
  ⟨(root1, root2), (ood1, ood2), relations,
    stackLayouts shape (c2Columns shape.heap.h (chunks (constraintCount shape)) leafChunks.toList), ringMap,
    late[0]!, late[1]!, t, fl.1⟩

section Prog

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **The prefix as its reads and draws**, then `outRelsE`. -/
def nfRels (shape : Shape) (pw : List E) : ChannelM m (RelsOut E) :=
  Pi1.Complete.Glue.prefixReads shape (outRelsE shape pw)

/-- **The prefix before its merges is its normal form** at a valid shape. -/
theorem reduceRels_eq_nf (shape : Shape) (hv : shape.validate = true) (pw : List E) :
    (reduceRels shape pw : ChannelM m (RelsOut E)) = nfRels shape pw := by
  unfold reduceRels nfRels Pi1.Complete.Glue.prefixReads
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, bits_eq, mul_eq, add_eq, one_eq, zero_eq,
    const_eq, mapM_pure_fun, squares_eq, eqKernel_eq, digits_eq, activeVanishingFromBits_eq,
    tablePart_eq _ _ _ (length_weights _), constraintRelation_eq, quotientTerms_eq,
    Pi1.Sound.Code.target_eq, equalRelation_eq, ite_pure, bind_assoc, bind_map_left, valuesCount,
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
  obtain ⟨hfr, hd7⟩ := tableReads_seven htv memoryFinalCount address memoryPull bytecodeFinalCount bytecodePull
    heapValue constraintValue
  simp only [outRelsE, mainRelsE, heapRelationsE, hfr, hd7, List.getD_cons_succ, List.getD_cons_zero]
  simp only [heapBlockStepE_fields]

end Prog

end Pi1.Hazard

namespace Pi1.Complete.Glue

/-- **The prefix's output with its merges** (`finalE`'s part before the batch): `outRelsE`'s, its relations combined
by `ρ` into one claim a commitment. -/
def outE (shape : Shape) (pw : List E) (countBits : List (List E)) (root1 : E × E) (ood1 : E) (bus : List E)
    (fl : List E × List E) (root2 : E × E) (ood2 : E) (pointDraw vals late : List E) : CombinedOut E :=
  let out := Pi1.Hazard.outRelsE shape pw countBits root1 ood1 bus fl root2 ood2 pointDraw vals late
  ⟨out.roots, out.oods, out.relations.size,
    commitments.filterMap fun c ↦ (combineE out.relations.toList c out.rho).map (c, ·), out.layouts, out.ringMap,
    out.lambda⟩

section Prog

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **The prefix as its reads and draws**, then `outE`. -/
def nfProg (shape : Shape) (pw : List E) : ChannelM m (CombinedOut E) := prefixReads shape (outE shape pw)

/-- **The prefix is its normal form** at a valid shape: `reduceRels`'s, then the merges, pure on `E`. -/
theorem reduceCombined_eq_nf (shape : Shape) (hv : shape.validate = true) (pw : List E) :
    (reduceCombined shape pw : ChannelM m (CombinedOut E)) = nfProg shape pw := by
  rw [Pi1.Hazard.reduceCombined_eq_rels, Pi1.Hazard.reduceRels_eq_nf shape hv]
  unfold Pi1.Hazard.nfRels nfProg prefixReads Pi1.Hazard.combineAll
  simp only [bind_assoc, pure_bind, combine_eq, filterMapM_pure]
  rfl

end Prog

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Hazard.reduceRels_eq_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.reduceRels_eq_nf

/-- info: 'Pi1.Complete.Glue.reduceCombined_eq_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.reduceCombined_eq_nf
