-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Code.Prog
public import Pi1.Sound.Chain.Defs
public import Pi1.Sound.Rate.Count
public import Pi1.Rounds.RecStatement

/-!
# The chain specification of a chain program's layout

A chain program laid out in the stream (`Code.Layout`) reads, in round `j`, a **chunk** of bytes: its 4-byte
integers, its scalars before its root, the root (40 bytes) if it has one, its other scalars; then it draws. The chain
specification (`specOf`) reads a chunk the way the channel does (`Spec.Pi1.KeccakChannel`: `readInteger`, `read`,
`readRoot`):

* `parseRound L j s b`: the round's message (`Pi1.Rounds.UMsg`: the root's two scalars, then every value in read
  order) of the chunk `b`;
* `chunkCommitment L j b`: the commitment the chunk names, its root's 40 bytes and the scalar after them (the
  out-of-domain answer, the first value after the root);
* `drawChals d a`: the challenges a draw `d` reads off its rate answer `a` (a plain draw: `chalsOf 1`; a wide one
  of `n`: `chalsOf n`; a narrow one: the plain challenge, narrowed).
-/

@[expose] public section

namespace Pi1.Sound.Link

open Spec Spec.Pi1 LeanVM.Parameters Pi1.Rounds Pi1.Sound.Code Pi1.Sound.Rate Pi1.Sound.Chain

/-- The scalars `n` 24-byte groups of `b` are, in order. -/
def scalarsAt (b : Bytes) (n : Nat) : List E :=
  (List.range n).map fun i ↦ scalarOfBytes ((b.drop (24 * i)).take 24)

/-- The integers `n` 4-byte groups of `b` are, big-endian, in limb `0` (`readInteger 4`). -/
def intsAt (b : Bytes) (n : Nat) : List E :=
  (List.range n).map fun i ↦ eK (beWord ((b.drop (4 * i)).take 4))

/-- Where a round's root starts in its chunk: after its integers and its scalars before the root. -/
def rootStart (L : Layout) (j : Nat) : Nat := 4 * L.ints j + 24 * L.pre j

/-- **A round's values read off its chunk**: its integers, its scalars before the root, its scalars after the root. -/
def chunkValues (L : Layout) (j : Nat) (s : Pi1.Rounds.RoundSpec) (b : Bytes) : List E :=
  intsAt b (L.ints j) ++ scalarsAt (b.drop (4 * L.ints j)) (L.pre j) ++
    scalarsAt (b.drop (rootStart L j + if s.root then 40 else 0)) (s.nv - L.ints j - L.pre j)

/-- **A round's message read off its chunk** (`readRound`): the root's two scalars (`readRoot`: its bytes `0 … 16`,
then a scalar), if the round has a root, and its values. -/
def parseRound (L : Layout) (j : Nat) (s : Pi1.Rounds.RoundSpec) (b : Bytes) : UMsg :=
  (if s.root then
      some (rootHeadOfBytes ((b.drop (rootStart L j)).take 16), scalarOfBytes ((b.drop (rootStart L j + 16)).take 24))
    else none,
    chunkValues L j s b)

/-- **The commitment a round's chunk names**: its root's 40 bytes and the scalar after them. -/
def chunkCommitment (L : Layout) (j : Nat) (b : Bytes) : LeanPcs.Commitment :=
  ⟨LeanPcs.digestOfBytes ((b.drop (rootStart L j)).take 40), scalarOfBytes ((b.drop (rootStart L j + 40)).take 24)⟩

/-- **The challenges a draw reads off its rate answer.** -/
def drawChals : Draw → RateAns → List E
  | .plain, a => chalsOf 1 a
  | .wide n, a => chalsOf n a
  | .narrow, a => [Pi1.Rounds.narrowE ((chalsOf 1 a).headD 0)]

/-- **The chain specification of a laid-out chain program**: its rounds; round `k`'s commitment the one its chunk
names, at the shape `shapes k` (none where the round commits nothing); its values and challenges read as the channel
reads them; the statement a label names. -/
def specOf {St : Type} (rounds : List Pi1.Rounds.RoundSpec) (L : Layout) (shapes : Nat → Option LeanPcs.Shape)
    (label : Bytes → Option St) : ChainSpec St where
  rounds := rounds
  commit k b := (shapes k).map fun sh ↦ (sh, chunkCommitment L k b)
  values k b := chunkValues L k (rounds.getD k ⟨false, 0, 0⟩) b
  chals k a := drawChals (L.draw k) a
  label := label

/-- **The opened transcript of a run**: each round's message with its root halves replaced by the words chosen for
it, and its challenges. -/
def openedOf (ws : List (Option Words)) (done : Done) : Op Words :=
  done.zipIdx.map fun ((m, c), k) ↦ ((ws.getD k none, m.2), c)

end Pi1.Sound.Link

end
