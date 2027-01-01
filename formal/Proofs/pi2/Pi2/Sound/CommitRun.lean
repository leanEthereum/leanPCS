module

public import Pi2.Sound.NeedsSetup

/-!
# An honest commitment, read off the hash answers

leanPCS's honest commitment (`Spec.LeanPcs.Prover.commit`) hashes its leaves (the level-`0` word's rows, SHAKE256-320)
and the tree's nodes (`80` bytes, SHAKE256-320); the commitment is the root. **`honestCommitOf A`** recomputes the
commitment from hash answers `A` (a transcript's, `PcsUse.answersOf`): the leaves' and nodes' answers up to the root.
**`leafHeads`**: the leaves' first `40` bytes (a chain state's length, `Spec.Pi1.stateBytes`), fixed by the words.
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Protocol.Verifier LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol
open LeanVM.Protocol.Compile (Word)
open PcsUse (leafBytes)

/-- The tree's height and level-`0` word of the honest commitment of `words` (`Spec.LeanPcs.Prover.commit`); none if the
shape has no levels. -/
def treeOf (shape : Spec.LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) : Option (Nat × Word) :=
  match Spec.LeanPcs.ladder shape.n shape.logInvRate with
  | some (first :: _) =>
    some (LeanVM.Protocol.Verifier.levelHeight shape.n first.whir,
      LeanVM.Prover.stackWordFast shape.n shape.logInvRate shape.lanes words.toArray)
  | _ => none

/-- **The leaves' first `40` bytes** of the honest commitment of `words`. -/
def leafHeads (shape : Spec.LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) : List Bytes :=
  match treeOf shape words with
  | some (h, word) => (List.range (2 ^ h)).map fun x ↦ (leafBytes word x).take Spec.Pi1.stateBytes
  | none => []

variable (A : Bytes → Option Spec.LeanPcs.Digest320)

/-- The levels of a tree from a level of `2^k` nodes, each parent the answer at its children's bytes
(`Spec.LeanPcs.Prover.levelsM`). -/
def levelsOf : Nat → Array Spec.LeanPcs.Digest320 → Option (List (Array Spec.LeanPcs.Digest320))
  | 0, level => some [level]
  | k + 1, level => do
    let parents ← (List.range (2 ^ k)).mapM fun j ↦
      A (Spec.LeanPcs.digestBytes (level.getD (2 * j) default) ++ Spec.LeanPcs.digestBytes (level.getD (2 * j + 1)
        default) ++
        [LeanPcs.shakeTag])
    let rest ← levelsOf k parents.toArray
    pure (level :: rest)

/-- The root of the tree of a word's `2^height` leaves (`Spec.LeanPcs.Prover.buildTreeM`). -/
def rootOf (height : Nat) (word : Word) : Option Spec.LeanPcs.Digest320 := do
  let leaves ← (List.range (2 ^ height)).mapM fun x ↦ A (leafBytes word x ++ [LeanPcs.shakeTag])
  let levels ← levelsOf A height leaves.toArray
  pure ((levels.toArray.getD height #[]).getD 0 default)

/-- **The honest commitment of `words`, recomputed from the answers `A`.** -/
def honestCommitOf (shape : Spec.LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) : Option Spec.LeanPcs.Commitment := do
  let (h, word) ← treeOf shape words
  let root ← rootOf A h word
  pure ⟨root⟩

end Pi2.Sound

end
