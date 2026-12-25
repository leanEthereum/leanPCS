-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Spec.Pi1.Verifier
public import Spec.Pi1.Prover.Claims

/-!
# The verifier, split before its merges

`Spec.Pi1.reduce` compares two scalars only in `combine` (`samePoint`), at its end. **`reduceRels`** is `reduce`'s code
before its `combine`, line for line (the same channel operations in the same order), and returns what the rest reads,
and `t` and Flock's point; **`tailOf`** is the rest: one combined claim a commitment, then the batch.
**`reduce_eq_rels`**: in every lawful monad and for every scalar, `reduce` is `reduceRels` followed by `tailOf`;
**`reduceCombined_eq_rels`**: `Spec.Pi1.Prover.reduceCombined` is `reduceRels` followed by the merges.
-/

@[expose] public section

namespace Pi1.Hazard

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics Spec.KeccakVm

/-- **What `reduce` has before its merges**: the roots and out-of-domain answers, every relation, the stacks' layouts,
the ring switch's map, `ρ`, the batch's `λ`, the point `t` and Flock's point. -/
structure RelsOut (S : Type) where
  roots : (S × S) × (S × S)
  oods : S × S
  relations : Array (Relation S)
  layouts : List (Commitment × StackLayout)
  ringMap : List S
  rho : S
  lambda : S
  t : S
  flockPoint : List S
  deriving Inhabited

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

open Channel

/-- **`reduce` before its merges**: `Spec.Pi1.reduce`'s code up to its last relation (Flock's ring switch). -/
def reduceRels (shape : Shape) (publicWords : List S) : M (RelsOut S) := do
  if !shape.validate then Channel.reject (S := S) (M := M) (α := Unit) Error.invalidShape
  let heights := shape.heights
  let heap := shape.heap
  let rW := shape.constraintVars
  let h := heap.h
  let countBits ← heights.mapM fun r ↦ do
    let count ← nextInteger 4
    requireZero (← bits count (r + 1) 32)
    requireZero (← mul (← bits count r 1) (← bits count 0 r))
    (List.range (r + 1)).mapM fun b ↦ bits count b 1
  let root1 ← nextRoot
  let ood1 ← nextScalar
  let bus ← sampleWide 4
  let (c, beta, gamma, eqFirst) := (bus[0]!, bus[1]!, bus[2]!, bus[3]!)
  let alphas ← squares c 4
  let weights := (← eqKernel alphas).toList
  let (flockPoint, flockSlices) ← verifyWalked (keccakR1csLogSize + heights.getD opSha3 0) skip eqFirst
  let root2 ← nextRoot
  let ood2 ← nextScalar
  let pointDraw ← sampleWide 5
  let t := pointDraw[0]!
  let w ← digits t (max h (rW + 4) + 2)
  let active ← (countBits.zip heights).mapM fun (bs, r) ↦ activeVanishingFromBits w bs r
  let (parts, relations) ← tables.foldlM (fun (parts, relations) table ↦ do
    let (part, rels) ← tablePart table (heights.getD table.opcode 0) weights beta w
    pure (parts.push part, relations ++ rels.toArray)) ((#[] : Array (TablePart S)), (#[] : Array (Relation S)))
  let o ← one
  let lm := shape.logMemory
  let memoryFinalCount ← nextScalar
  let address ← nextScalar
  let memoryPull ← nextScalar
  let relations := relations.push (← equalRelation (.memory 3) (w.take lm) memoryFinalCount)
  let relations := relations.push (← equalRelation .address (w.take lm) address)
  let memoryTerms := (List.range 3).map fun k ↦ term (.memory k) (w.take lm) weights[3 + k]!
  let memoryValue ← add (← add (← add (← add memoryPull beta) (← mul weights[0]! (← const sepMem)))
    (← mul weights[1]! address)) (← mul weights[2]! memoryFinalCount)
  let relations := relations.push ⟨memoryTerms, memoryValue⟩
  let memoryPush ← add memoryPull (← mul weights[2]! (← add o memoryFinalCount))
  let lb := shape.logBytecode
  let bytecodeFinalCount ← nextScalar
  let bytecodePull ← nextScalar
  let relations := relations.push (← equalRelation .bytecodeFinal (w.take lb) bytecodeFinalCount)
  let tupleValue ← add (← add bytecodePull beta) (← mul weights[2]! bytecodeFinalCount)
  let relations := relations.push (← equalRelation .bytecodeTuple (alphas ++ w.take lb) tupleValue)
  let bytecodePush ← add bytecodePull (← mul weights[2]! (← add o bytecodeFinalCount))
  let heapValue ← nextScalar
  let constraintValue ← nextScalar
  let relations := relations.push
    (← constraintRelation shape parts.toList publicWords gamma t w constraintValue)
  let constraintChunks := chunks (constraintCount shape)
  let atT := w.take h
  let relations := relations.push (← equalRelation .heap atT heapValue)
  let atS := (w.drop 1).take h
  let atNext := atT.set 0 (← add atT[0]! o)
  let treeTerms := [term .heap atS w[1]!, term .heap atNext (← mul w[1]! heapValue),
    term (.treeQuotient 0) atT w[h]!, term (.treeQuotient 1) [] (← mul w[h]! w[h]!)]
  let relations := relations.push ⟨treeTerms, ← zero⟩
  let atOne ← (List.range h).mapM fun l ↦ if l = 0 then pure o else zero
  let sepS ← const sepState
  let init ← add (← add (← add beta (← mul weights[0]! sepS)) weights[1]!) weights[2]!
  let last ← const (gpow (2 ^ lb - 1))
  let sepS' ← const sepState
  let fin ← add (← add (← add beta (← mul weights[0]! sepS')) (← mul weights[1]! last)) weights[2]!
  let relations := relations.push ⟨[term .heap atOne init], fin⟩
  let (relations, leafChunks) ← heap.blocks.zipIdx.foldlM (fun (relations, leafChunks) (block, index) ↦ do
    let mixed ← (List.range h).mapM fun l ↦ do
      let constant ← const (pointE (block.position >>> l))
      if l < block.r then add w[l]! constant else pure constant
    let n := 2 ^ block.r
    let wr := w[block.r]!
    match block.leaves with
    | .unused => pure (relations.push ⟨[term .heap mixed o], o⟩, leafChunks)
    | leaves =>
      let (pull, push, count, scale) ← match leaves with
        | .memory => pure (memoryPull, memoryPush, degree (2 * (n - 1)) n + 1, wr)
        | .bytecode => pure (bytecodePull, bytecodePush, degree (2 * (n - 1)) n + 1, wr)
        | .table tIdx => do
          let part := parts[tIdx]!
          let z := active[tIdx]!
          let sq ← mul z z
          let pull ← add (← mul part.pull wr) sq
          let push ← add (← mul part.push wr) sq
          let table := tables.getD tIdx default
          pure (pull, push, tableLeafCount table block.r, ← mul wr z)
        | .unused => pure (o, o, 0, o)
      let sizes := chunks count
      let quotient ← quotientTerms (fun chunk ↦ .leafQuotient index chunk) sizes w scale
      pure (relations.push ⟨term .heap mixed pull :: quotient, push⟩, leafChunks.push (index, sizes)))
    (relations, (#[] : Array (Nat × List Nat)))
  let relations := relations.push ⟨← quotientTerms .constraintQuotient constraintChunks w o, constraintValue⟩
  let late ← sampleWide 4
  let (rho, lambda) := (late[0]!, late[1]!)
  let ringMap := pointDraw.drop 1 ++ [late[2]!, late[3]!]
  let target ← Tower.target flockSlices ringMap
  let relations := relations.push ⟨[⟨.qflock, flockPoint, ringTwist, ← one⟩], target⟩
  let layouts := stackLayouts shape (c2Columns h constraintChunks leafChunks.toList)
  pure ⟨(root1, root2), (ood1, ood2), relations, layouts, ringMap, rho, lambda, t, flockPoint⟩

/-- **The merges**: one combined claim a commitment that has relations (`reduce`'s `combined`). -/
def combineAll (relations : List (Relation S)) (rho : S) : M (List (Commitment × Combined S)) :=
  commitments.filterMapM fun commitment ↦ do
    pure ((← combine relations commitment rho).map (commitment, ·))

/-- **What `reduce` does after `reduceRels`**: the merges, the batch, the reduction's result. -/
def tailOf (out : RelsOut S) : M (Reduced S) := do
  let combined ← combineAll out.relations.toList out.rho
  let openings ← batch combined out.layouts out.ringMap out.lambda
  pure ⟨out.roots, out.oods, openings, out.relations.size, out.layouts.map fun (c, l) ↦ (c, l.vars)⟩

variable [LawfulMonad M]

/-- **`reduce` is `reduceRels`, then `tailOf`.** -/
theorem reduce_eq_rels (shape : Shape) (publicWords : List S) :
    (reduce shape publicWords : M (Reduced S)) = (reduceRels shape publicWords : M (RelsOut S)) >>= tailOf := by
  unfold reduce reduceRels tailOf combineAll
  cases hv : shape.validate <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] <;> rfl

/-- **`reduceCombined` is `reduceRels`, then the merges.** -/
theorem reduceCombined_eq_rels (shape : Shape) (publicWords : List S) :
    (Prover.reduceCombined shape publicWords : M (Prover.CombinedOut S)) =
      (reduceRels shape publicWords : M (RelsOut S)) >>= fun out ↦ (do
        let combined ← combineAll out.relations.toList out.rho
        pure ⟨out.roots, out.oods, out.relations.size, combined, out.layouts, out.ringMap, out.lambda⟩) := by
  unfold Prover.reduceCombined reduceRels combineAll
  cases hv : shape.validate <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] <;> rfl

end Generic

end Pi1.Hazard

end

/-- info: 'Pi1.Hazard.reduce_eq_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.reduce_eq_rels

/-- info: 'Pi1.Hazard.reduceCombined_eq_rels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Hazard.reduceCombined_eq_rels
