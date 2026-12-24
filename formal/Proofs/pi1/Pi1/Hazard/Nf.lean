-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Hazard.Split
public import Pi1.Complete.Glue.Prefix.Form

/-!
# The verifier's prefix before its merges, normalised

`Pi1.Hazard.reduceRels` (`reduce` before its merges) reads the stream in a fixed order and computes everything else from
what it read and drew. **`nfRels`**: the six row counts (each with its range checks and bits), `C1`'s root and
out-of-domain answer, the bus's wide draw, Flock (`verifyWalked`, kept whole), `C2`'s root and out-of-domain answer, the
point draw, the values at `t` (`valuesCount` of them), the late draw, then **`outRelsE`**: the soundness side's pure
relations at `t` (`mainRelsE`, `heapRelationsE`), Flock's ring-switch relation, the layouts, the ring map, `ρ`, `λ`,
`t` and Flock's point (as `Pi1.Complete.Glue.outE`, before `combineE`).
-/

@[expose] public section

namespace Pi1.Hazard

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Pi1.Flock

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
def nfRels (shape : Shape) (pw : List E) : ChannelM m (RelsOut E) := do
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
  pure (outRelsE shape pw countBits root1 ood1 bus fl root2 ood2 pointDraw vals late)

end Prog

end Pi1.Hazard

end
