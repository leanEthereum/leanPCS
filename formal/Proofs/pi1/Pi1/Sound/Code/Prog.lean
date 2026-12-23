module

public import Pi1.Sound.Code.Base

/-!
# Wide chain programs

π1-rec4's verifier reads the stream and draws its challenges in an order the shape fixes, not the values. Such a
verifier is a **chain program** (`Prog`): a list of rounds (`Round`: 4-byte integers, scalars, a root, scalars, then
one draw), the values each round requires zero (a function of the rounds before and of the round's message, required
after the message and before the draw), a tail of scalars read after the last draw with the values it requires zero,
and the result, each a **function of the transcript so far** (`Done`: each round's message and challenges).

`Prog.run P` is its canonical channel program: round by round the integers, the scalars before the root, the root,
the scalars after, the zeros, the draw (`Draw.run`: `sample`, `sampleNarrow` or `sampleWide n`); then the tail, its
zeros, the result. That a verifier is a chain program is an observational equality of channel programs
(`Code.ObsEq`), for every lawful monad and permutation: the code-level link between the verifier and the
round-by-round argument, whose states are stated on `Done`.

A round's bytes (`Round.bytes`): `4` an integer, `24` a scalar, `40` a root (`next_root`: 16 bytes, then a scalar).
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

/-- **How a round draws its challenges**: one challenge (`sample`), one narrow (`sampleNarrow`), or `n` from one
hash's rate (`sampleWide n`). -/
inductive Draw where
  | plain
  | narrow
  | wide (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The number of challenges a draw gives. -/
def Draw.count : Draw → Nat
  | .plain => 1
  | .narrow => 1
  | .wide n => n

/-- **A round**: `ints` 4-byte integers, `pre` scalars, the root if `root`, `post` scalars, then its draw. -/
structure Round where
  ints : Nat
  pre : Nat
  root : Bool
  post : Nat
  draw : Draw
  deriving DecidableEq, Repr, Inhabited

/-- A round's bytes in the stream. -/
def Round.bytes (r : Round) : Nat := 4 * r.ints + 24 * (r.pre + r.post) + if r.root then 40 else 0

/-- **A round's message** as the channel reads it: its integers, its root's two scalars, its scalars (those before
the root, then those after). -/
structure Msg where
  ints : List E
  root : Option (E × E)
  vals : List E
  deriving Inhabited

/-- **The transcript so far**: each completed round's message and its challenges. -/
abbrev Done := List (Msg × List E)

/-- A message fits its round. -/
def Msg.Fits (r : Round) (msg : Msg) : Prop :=
  msg.ints.length = r.ints ∧ msg.root.isSome = r.root ∧ msg.vals.length = r.pre + r.post

/-- **A chain program**: its rounds, the values each round requires zero (after its message, before its draw), the
tail of scalars read after the last draw and the values it requires zero, and the result; each a function of the
transcript so far. -/
structure Prog (α : Type) where
  rounds : List Round
  zeros : Done → Msg → List E
  tail : Nat
  tailZeros : Done → List E → List E
  out : Done → List E → α

section With

variable {m : Type → Type} [Monad m]

/-- Require every value of a list zero, in order. -/
def requireZeros : List E → ChannelM m Unit
  | [] => pure ()
  | z :: zs => do Channel.requireZero (S := E) (M := ChannelM m) z; requireZeros zs

/-- A draw's challenges. -/
def Draw.run : Draw → ChannelM m (List E)
  | .plain => (fun x ↦ [x]) <$> Channel.sample (S := E) (M := ChannelM m)
  | .narrow => (fun x ↦ [x]) <$> Channel.sampleNarrow (S := E) (M := ChannelM m)
  | .wide n => Channel.sampleWide (S := E) (M := ChannelM m) n

/-- A round's message: its integers, the scalars before the root, the root, the scalars after. -/
def Round.read (r : Round) : ChannelM m Msg := do
  let ints ← (List.range r.ints).mapM fun _ ↦ Channel.nextInteger (S := E) (M := ChannelM m) 4
  let pre ← nextScalars (S := E) (M := ChannelM m) r.pre
  let root ← if r.root then some <$> Channel.nextRoot (S := E) (M := ChannelM m) else pure none
  let post ← nextScalars (S := E) (M := ChannelM m) r.post
  pure ⟨ints, root, pre ++ post⟩

namespace Prog

variable {α : Type} (P : Prog α)

/-- The rounds from `rs` on, after the transcript `done`. -/
def runRounds : List Round → Done → ChannelM m Done
  | [], done => pure done
  | r :: rs, done => do
    let msg ← r.read
    requireZeros (P.zeros done msg)
    let chs ← r.draw.run
    runRounds rs (done ++ [(msg, chs)])

/-- **The canonical channel program** of `P`: its rounds, its tail, its result. -/
def run : ChannelM m α := do
  let done ← P.runRounds P.rounds []
  let tl ← nextScalars (S := E) (M := ChannelM m) P.tail
  requireZeros (P.tailZeros done tl)
  pure (P.out done tl)

/-- **Every value the program requires zero is zero**, on a transcript and its tail. -/
def ZerosVanish (done : Done) (tl : List E) : Prop :=
  (∀ j (h : j < done.length), ∀ z ∈ P.zeros (done.take j) (done[j]'h).1, z = 0) ∧ ∀ z ∈ P.tailZeros done tl, z = 0

end Prog

end With

/-- **The rounds' fit**: one message fitting each round, as many challenges as its draw gives. -/
def DoneFits : List Round → Done → Prop
  | [], [] => True
  | r :: rs, (msg, c) :: d => msg.Fits r ∧ c.length = r.draw.count ∧ DoneFits rs d
  | _, _ => False

end Pi1.Sound.Code

end
