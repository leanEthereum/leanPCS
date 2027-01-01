-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import KeccakVmProofs.UniStatement.Basic
public import Pi2.Rounds
public import LeanVM.Protocol.FieldOracle

@[expose] public section

/-!
# Round-by-round soundness on a list of rounds

The rounds, the uniform draws and the round-by-round knowledge soundness on them are `Pi2.Rounds`'s, exported here
(`RoundSpec`, `draws`, `Opened`, `Op`, `RbrPiop`).

The transcript as the verifier's code reads it (`Pi1.Rounds.Done`): each completed round's message (`UMsg`, the root's
two halves and the scalars) and its challenges; `DoneFits rounds done` says the messages fit the rounds.
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace Pi1.Rounds

export Pi2.Rounds (RoundSpec draws Opened Op RbrPiop)

open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-! ## The transcript as the verifier's code reads it -/

/-- **A round's message as the channel reads it**: the root's two halves if the round has one,
then its scalars. -/
abbrev UMsg := Option (E × E) × List E

/-- **The transcript so far**: each completed round's message and its challenges. -/
abbrev Done := List (UMsg × List E)

/-- A message fits its round: a root exactly when the round has one, and `nv` scalars. -/
def UMsg.Fits (s : RoundSpec) (m : UMsg) : Prop := m.1.isSome = s.root ∧ m.2.length = s.nv

/-- **The rounds are completed** by `done`: one message fitting each round, `ns + 1` challenges
each. -/
def DoneFits : List RoundSpec → Done → Prop
  | [], [] => True
  | s :: rs, (m, c) :: d => m.Fits s ∧ c.length = s.ns + 1 ∧ DoneFits rs d
  | _, _ => False

end Pi1.Rounds

end
