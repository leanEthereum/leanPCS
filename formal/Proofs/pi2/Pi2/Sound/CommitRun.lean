module

public import Pi2.Sound.NeedsSetup

/-!
# An honest commitment, read off the hash answers

leanPCS's honest commitment (`LeanPcs.Prover.commit`) hashes its leaves (the level-`0` word's rows, SHAKE256-320),
the tree's nodes (`80` bytes, SHAKE256-320) and its out-of-domain point's coordinates (`54` bytes, Keccak-256).
**`honestCommitOf A`** recomputes the commitment from hash answers `A` (a transcript's, `PcsUse.answersOf`): the
leaves' and nodes' answers up to the root, then the point's coordinates. **`leafHeads`**: the leaves' first `32`
bytes, fixed by the words.
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Word)

/-- The tree's height and level-`0` word of the honest commitment of `words` (`LeanPcs.Prover.commit`); none if the
shape has no levels. -/
def treeOf (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) : Option (Nat × Word) :=
  match LeanPcs.ladder shape.n shape.logInvRate with
  | some (first :: _) =>
    some (LeanVM.Protocol.Verifier.levelHeight shape.n first.whir,
      LeanVM.Prover.stackWordFast shape.n shape.logInvRate words.toArray)
  | _ => none

/-- A leaf's bytes: its words, little-endian (`hashLeafWith`). -/
def leafBytes (word : Word) (x : Nat) : Bytes := (word x).flatMap K.toBytes

/-- **The leaves' first `32` bytes** of the honest commitment of `words`. -/
def leafHeads (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) : List Bytes :=
  match treeOf shape words with
  | some (h, word) => (List.range (2 ^ h)).map fun x ↦ (leafBytes word x).take 32
  | none => []

variable (A : Bytes → Option LeanPcs.Digest320)

/-- The levels of a tree from a level of `2^k` nodes, each parent the answer at its children's bytes
(`LeanPcs.Prover.levelsM`). -/
def levelsOf : Nat → Array LeanPcs.Digest320 → Option (List (Array LeanPcs.Digest320))
  | 0, level => some [level]
  | k + 1, level => do
    let parents ← (Array.range (2 ^ k)).mapM fun j ↦
      A (LeanPcs.digestBytes (level.getD (2 * j) default) ++ LeanPcs.digestBytes (level.getD (2 * j + 1) default) ++
        [LeanPcs.shakeTag])
    let rest ← levelsOf k parents
    pure (level :: rest)

/-- The root of the tree of a word's `2^height` leaves (`LeanPcs.Prover.buildTreeM`). -/
def rootOf (height : Nat) (word : Word) : Option LeanPcs.Digest320 := do
  let leaves ← (Array.range (2 ^ height)).mapM fun x ↦ A (leafBytes word x ++ [LeanPcs.shakeTag])
  let levels ← levelsOf A height leaves
  pure ((levels.toArray.getD height #[]).getD 0 default)

/-- The out-of-domain point of a root (`LeanPcs.oodPointWith`): coordinate `b` the element of the last `24` bytes of
the Keccak-256 answer at `LeanPcs.oodInput n root b`. -/
def oodPointOf (shape : LeanPcs.Shape) (root : LeanPcs.Digest320) : Option (List E) :=
  (List.range shape.n).mapM fun b ↦
    (fun d ↦ LeanPcs.elementOfBytes ((KeccakHash.digestBytes (LeanPcs.truncate256 d)).drop (32 - 24))) <$>
      A (LeanPcs.oodInput shape.n root b ++ [LeanPcs.keccakTag])

/-- **The honest commitment of `words`, recomputed from the answers `A`.** -/
def honestCommitOf (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) : Option LeanPcs.Commitment := do
  let (h, word) ← treeOf shape words
  let root ← rootOf A h word
  let point ← oodPointOf A shape root
  pure ⟨root, multilinearEval (words.toList.map ofK) point⟩

end Pi2.Sound

end
