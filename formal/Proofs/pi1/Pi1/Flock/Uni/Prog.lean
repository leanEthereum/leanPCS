-- Ported from `b928045d:formal/legacy/UniSound/UniSound/Prog.lean`: its data (`ChainProg`, `ZerosVanish`), leanVM module
-- style. Its channel program (`requireZeros`, `runRounds`, `run`, over the legacy channel) is not ported: π1's
-- verifier is `Spec.Pi1`'s, and its code-level link is `Pi1.Sound.Code`'s. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Rounds.Rbr

@[expose] public section

/-!
# Chain programs: a verifier phase as rounds of reads, checks and challenges

Every phase of the univariate verifier reads the stream and draws challenges in an order that the shape fixes, not
the values. Such a phase is a **chain program** (`ChainProg`): a list of rounds (`Compose.RoundSpec`: a root if
`root`, `nv` scalars, then `ns + 1` challenges), the values it requires to be zero in each round (pushed after the
round's message, before its challenges: `zeros`), a tail of scalars read after the last challenge (and its zeros),
and its result, each a **pure function of the transcript so far** (the messages and challenges of the rounds before,
`Done`). The protocol's states and errors are stated on `Done`.
-/

namespace UniSound

open LeanVM.Parameters

/-- **A chain program**: its rounds, the values each round requires zero (after its message,
before its challenges), the tail of scalars read after the last challenge and the values it
requires zero, and the result; each a function of the transcript so far. -/
structure ChainProg (α : Type) where
  rounds : List Compose.RoundSpec
  zeros : Done → UMsg → List E
  tail : ℕ
  tailZeros : Done → List E → List E
  out : Done → List E → α

namespace ChainProg

variable {α : Type} (P : ChainProg α)

/-- **Every value the program requires zero is zero**, on a completed transcript and its tail:
each round's, given the rounds before it, and the tail's. -/
def ZerosVanish (done : Done) (tl : List E) : Prop :=
  (∀ j (h : j < done.length), ∀ z ∈ P.zeros (done.take j) (done[j]'h).1, z = 0) ∧
    ∀ z ∈ P.tailZeros done tl, z = 0

end ChainProg

end UniSound

end
