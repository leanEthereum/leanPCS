module

public import Spec.Pi1.Verifier

/-!
# π1-rec4's prover: the verifier up to its combined claims

`crates/leanvm/univariate/src/verifier.rs`'s `reduce_combined`: the verifier up to the batching sumcheck, every
relation and `ρ`'s combination of each commitment's into one weighted claim. It reads nothing after the late draw, so
the prover runs it on its stream so far to learn the claims (`prover/prove.rs` step 8).

`reduceCombined` is `Spec.Pi1.reduce`'s code before its `batch`, line for line, the same channel operations in the same
order, and returns what `reduce` reads after: `reduce` is `reduceCombined` followed by `batch`
(`Spec.Pi1.reduce`'s last two lines). The ring switch's term stays one term (`ringTwist`): the prover's weight
evaluates it by one `GF(2)`-linear map (`Weight.lean`) where the Rust expands it into 64 twisted terms
(`expand_ring`), the same weight.
-/

@[expose] public section

namespace Spec.Pi1.Prover

open Spec.Field Spec.Keccak Spec.LeanIsa Spec.KeccakVm

/-- **What `reduce_combined` leaves** (`Combined` in `verifier.rs`): the roots and out-of-domain answers, the number of
relations, one combined claim a commitment, the stacks' layouts, the ring switch's map and the batch's `λ`. -/
structure CombinedOut (S : Type) where
  roots : (S × S) × (S × S)
  oods : S × S
  relations : Nat
  combined : List (Commitment × Combined S)
  layouts : List (Commitment × StackLayout)
  ringMap : List S
  lambda : S
  deriving Inhabited

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

open Channel

/-- **`reduce_combined`** at π1-rec4: `Spec.Pi1.reduce` up to its `batch`. -/
def reduceCombined (shape : Shape) (publicWords : List S) : M (CombinedOut S) := do
  if !shape.validate then Channel.reject (S := S) (M := M) (α := Unit) Error.invalidShape
  let heights := shape.heights
  let heap := shape.heap
  let rW := shape.constraintVars
  let h := heap.h
  -- 0. The row counts: six 32-bit integers, each at most its height's `2^r`.
  let countBits ← heights.mapM fun r ↦ do
    let count ← nextInteger 4
    requireZero (← bits count (r + 1) 32)
    requireZero (← mul (← bits count r 1) (← bits count 0 r))
    (List.range (r + 1)).mapM fun b ↦ bits count b 1
  -- 1. `C1`'s commitment, then one wide draw: `α`'s `c`, `β`, `γ`, Flock's first eq coordinate.
  let root1 ← nextRoot
  let ood1 ← nextScalar
  let bus ← sampleWide 4
  let (c, beta, gamma, eqFirst) := (bus[0]!, bus[1]!, bus[2]!, bus[3]!)
  let alphas ← squares c 4
  let weights := (← eqKernel alphas).toList
  -- 2. Flock on the Keccak-f block, its ring switch drawn later.
  let (flockPoint, flockSlices) ← verifyWalked (keccakR1csLogSize + heights.getD opSha3 0) skip eqFirst
  -- 3. `C2`'s commitment, then one wide draw: `t`, the map's `f_0 … f_3`.
  let root2 ← nextRoot
  let ood2 ← nextScalar
  let pointDraw ← sampleWide 5
  let t := pointDraw[0]!
  let w ← digits t (max h (rW + 4) + 2)
  let active ← (countBits.zip heights).mapM fun (bs, r) ↦ activeVanishingFromBits w bs r
  -- 4. The values at `t`, with the relations they take part in.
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
  -- 5. The constraint quotient's identity.
  let relations := relations.push
    (← constraintRelation shape parts.toList publicWords gamma t w constraintValue)
  let constraintChunks := chunks (constraintCount shape)
  -- 6. `C2`: the heap's tree, root and leaves, and the constraint quotient.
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
  -- 8. One wide draw after the values at `t`: `ρ`, the batch's `λ`, the map's `f_4`, `f_5`; the ring switch's
  -- target at the whole map.
  let late ← sampleWide 4
  let (rho, lambda) := (late[0]!, late[1]!)
  let ringMap := pointDraw.drop 1 ++ [late[2]!, late[3]!]
  let target ← Tower.target flockSlices ringMap
  -- 7. Flock's claim on `q_flock`: the ring switch's weight, one term.
  let relations := relations.push ⟨[⟨.qflock, flockPoint, ringTwist, ← one⟩], target⟩
  -- 8. One claim a commitment, then the batch.
  let combined ← commitments.filterMapM fun commitment ↦ do
    pure ((← combine relations.toList commitment rho).map (commitment, ·))
  let layouts := stackLayouts shape (c2Columns h constraintChunks leafChunks.toList)
  pure ⟨(root1, root2), (ood1, ood2), relations.size, combined, layouts, ringMap, lambda⟩

end Generic

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The combined claims on the stream so far** (`prove.rs` step 8), over `π`: `reduceCombined` on `E` from the seed,
every byte of the stream read; `none` if it rejects (the values it requires zero are not checked here, as the Rust's
prover only reports them). -/
def combinedOn (shape : Shape) (seed publicInput stream : Bytes) : m (Option (CombinedOut E)) := do
  let run : ChannelM m (CombinedOut E) := do
    let out ← reduceCombined shape (publicWords publicInput)
    if (← get).cursor ≠ (← get).stream.size then throw Error.streamNotConsumed
    pure out
  let (result, _) ← (run.run π).run.run (KeccakChannel.start seed stream)
  pure (match result with
    | .ok out => some out
    | .error _ => none)

end With

end Spec.Pi1.Prover

end
