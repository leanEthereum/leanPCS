-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Proof.FiatShamir.Channel
public import Pi2.Rounds

/-!
# Chain programs on the channel

A verifier phase reads the stream and draws challenges in an order that the shape fixes, not the values. Such a phase
is a **chain program** (`ChainProg`): a list of rounds (`RoundSpec`: a root if `root`, `nv` scalars, then `ns + 1`
challenges), the values it requires to be zero in each round (pushed after the round's message, before its
challenges: `zeros`), a tail of scalars read after the last challenge (and its zeros), and its result, each a **pure
function of the transcript so far** (the messages and challenges of the rounds before, `Done`).

The chain program runs on `Spec.Transcript.ChannelM m` (any monad `m`, any permutation). The stream may say more than
the rounds do: a round may start with 4-byte integers and read scalars before its root, and a round draws its challenges
one way (`sample`, or one `sampleWide`). That is the **layout** (`ChainLayout`, by the round's index). A round's message
(`UMsg`) is its root's two scalars and all its values in the order read (the integers, as `eK` scalars, then the
scalars).

`runRoundsW P L`, `runW P L`: round by round the integers, the scalars before the root, the root, the other scalars,
the round's zeros, the draw; then the tail, its zeros, the result. That a verifier is a chain program is an
observational equality (`ObsEq`) of the verifier with `runW`: the code-level link.

A round's bytes (`ChainLayout.roundBytes`): `4` an integer, `24` a scalar, `40` a root (`next_root`: 16 bytes, then a
scalar).
-/

@[expose] public section

namespace Pi1.Proof.FiatShamir

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Pi2.Rounds (RoundSpec)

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

/-- **A chain program**: its rounds, the values each round requires zero (after its message,
before its challenges), the tail of scalars read after the last challenge and the values it
requires zero, and the result; each a function of the transcript so far. -/
structure ChainProg (α : Type) where
  rounds : List RoundSpec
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

/-- **How a round draws its challenges**: one (`sample`), or `n` from one hash's rate (`sampleWide n`). -/
inductive Draw where
  | plain
  | wide (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The challenges a draw gives. -/
def Draw.count : Draw → Nat
  | .plain => 1
  | .wide n => n

/-- **A chain program's layout in the stream**, by round index: its 4-byte integers (read first), its scalars read
before its root, its draw. -/
structure ChainLayout where
  ints : Nat → Nat
  pre : Nat → Nat
  draw : Nat → Draw

/-- A round's bytes in the stream. -/
def ChainLayout.roundBytes (L : ChainLayout) (j : Nat) (s : RoundSpec) : Nat :=
  4 * L.ints j + 24 * (s.nv - L.ints j) + if s.root then 40 else 0

/-- **A layout fits rounds**: each round's integers and scalars before its root are among its values, and its draw
gives its `ns + 1` challenges. -/
def ChainLayout.Fits (L : ChainLayout) (rounds : List RoundSpec) : Prop :=
  ∀ j (h : j < rounds.length), L.ints j + L.pre j ≤ rounds[j].nv ∧ (L.draw j).count = rounds[j].ns + 1

section With

variable {m : Type → Type} [Monad m]

/-- Require every value of a list zero, in order. -/
def requireZeros : List E → ChannelM m Unit
  | [] => pure ()
  | z :: zs => do Channel.requireZero (S := E) (M := ChannelM m) z; requireZeros zs

/-- A draw's challenges. -/
def Draw.run : Draw → ChannelM m (List E)
  | .plain => (fun x ↦ [x]) <$> Channel.sample (S := E) (M := ChannelM m)
  | .wide n => Channel.sampleWide (S := E) (M := ChannelM m) n

/-- **Round `j`'s message**: its integers, its scalars before its root, the root, its other scalars. -/
def readRound (L : ChainLayout) (j : Nat) (s : RoundSpec) : ChannelM m UMsg := do
  let ints ← (List.range (L.ints j)).mapM fun _ ↦ Channel.nextInteger (S := E) (M := ChannelM m) 4
  let pre ← nextScalars (S := E) (M := ChannelM m) (L.pre j)
  let root ← if s.root then some <$> Channel.nextRoot (S := E) (M := ChannelM m) else pure none
  let post ← nextScalars (S := E) (M := ChannelM m) (s.nv - L.ints j - L.pre j)
  pure (root, ints ++ pre ++ post)

variable {α : Type} (P : ChainProg α) (L : ChainLayout)

/-- The rounds from `rs` on, after the transcript `done`: each round's message, its zeros, its draw. -/
def runRoundsW : List RoundSpec → Done → ChannelM m Done
  | [], done => pure done
  | s :: rs, done => do
    let msg ← readRound L done.length s
    requireZeros (P.zeros done msg)
    let chs ← (L.draw done.length).run
    runRoundsW rs (done ++ [(msg, chs)])

/-- **The canonical channel program** of `P` laid out by `L`: its rounds, its tail, its result. -/
def runW : ChannelM m α := do
  let done ← runRoundsW P L P.rounds []
  let tl ← nextScalars (S := E) (M := ChannelM m) P.tail
  requireZeros (P.tailZeros done tl)
  pure (P.out done tl)

end With

/-! ## Running the pieces -/

section Lemmas

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- `requireZeros zs` pushes all of `zs` on the channel's zeros. -/
theorem runC_requireZeros (zs : List E) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (requireZeros (m := m) zs) π c = pure (.ok (), zs.foldl pushZero c) := by
  induction zs generalizing c with
  | nil => rfl
  | cons z zs ih =>
    simp only [requireZeros, runC_bind, runC_requireZero, pure_bind, ih]
    rfl

/-- A plain draw returns one challenge from the hash of the absorbed bytes. -/
theorem runC_drawPlain (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (Draw.plain.run (m := m)) π c =
      (fun s ↦ (.ok [challengeOf s], afterDraw c s)) <$> chainStateWith π c.absorbing := by
  rw [Draw.run, runC_map, runC_sample, Functor.map_map]
  rfl

/-- A wide draw returns `n` challenges read off the hash's rate. -/
theorem runC_drawWide (n : Nat) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC ((Draw.wide n).run (m := m)) π c =
      (fun out ↦ (.ok ((List.range n).map (challengeAt out)), afterDraw c (out.take stateBytes))) <$>
        chainRateWith π c.absorbing :=
  runC_sampleWide n π c

end Lemmas

/-! ## Tools on chain programs

Ported from `Pi1/Sound/Code/Chain.lean` at `9c933c59a`. A program of reads, draws and pure steps is blind to the values
required zero (`zeroBlind_pure`, `zeroBlind_bind`, `zeroBlind_mapM`), so those values move past it, observationally
(`obsEq_requireZeros_read`). `runRoundsW` runs a concatenation of rounds one part after the other (`runRoundsW_append`).
-/

section Tools

variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem zeroBlind_pure {α : Type} (a : α) : ZeroBlind (pure a : ChannelM m α) := fun _ _ _ ↦ by
  simp [runC_pure]

theorem zeroBlind_bind {α β : Type} {p : ChannelM m α} {f : α → ChannelM m β} (hp : ZeroBlind p)
    (hf : ∀ a, ZeroBlind (f a)) : ZeroBlind (p >>= f) := by
  intro π c x
  rw [runC_bind, runC_bind, hp π c x, map_eq_bind_pure_comp, bind_assoc, map_bind]
  refine bind_congr fun q ↦ ?_
  obtain ⟨_ | a, c'⟩ := q
  · simp
  · simp only [Function.comp_apply, pure_bind]
    exact hf a π c' x

/-- `mapM` of blind programs is blind to the values required zero. -/
theorem zeroBlind_mapM {α β : Type} (f : α → ChannelM m β) (hf : ∀ a, ZeroBlind (f a)) :
    ∀ l : List α, ZeroBlind (l.mapM f)
  | [] => zeroBlind_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact zeroBlind_bind (hf a) fun _ ↦ zeroBlind_bind (zeroBlind_mapM f hf l) fun _ ↦ zeroBlind_pure _

omit [LawfulMonad m] in
/-- Requiring no zeros does nothing. -/
theorem requireZeros_nil : (requireZeros [] : ChannelM m Unit) = pure () := rfl

omit [LawfulMonad m] in
theorem requireZeros_cons (z : E) (zs : List E) :
    (requireZeros (z :: zs) : ChannelM m Unit) =
      Channel.requireZero (S := E) (M := ChannelM m) z >>= fun _ ↦ requireZeros zs := rfl

/-- **Values required zero move past a program blind to them**, observationally. -/
theorem obsEq_requireZeros_read {α β : Type} (zs : List E) (p : ChannelM m α) (hp : ZeroBlind p)
    (k : α → ChannelM m β) :
    ObsEq (requireZeros zs >>= fun _ ↦ p >>= k) (p >>= fun a ↦ requireZeros zs >>= fun _ ↦ k a) := by
  induction zs with
  | nil => simp only [requireZeros_nil, pure_bind]; exact ObsEq.refl _
  | cons z zs ih =>
    simp only [requireZeros_cons, bind_assoc]
    exact (ObsEq.bind_right _ fun _ ↦ ih).trans (obsEq_requireZero_read z p hp _)

variable {α : Type} (P : ChainProg α) (L : ChainLayout)

omit [LawfulMonad m] in
theorem runRoundsW_nil (done : Done) : (runRoundsW (m := m) P L [] done) = pure done := rfl

omit [LawfulMonad m] in
/-- Running `s :: rs` reads `s`'s message, checks its zeros, draws, then runs `rs`. -/
theorem runRoundsW_cons (s : RoundSpec) (rs : List RoundSpec) (done : Done) :
    (runRoundsW (m := m) P L (s :: rs) done) = (do
      let msg ← readRound L done.length s
      requireZeros (P.zeros done msg)
      let chs ← (L.draw done.length).run
      runRoundsW P L rs (done ++ [(msg, chs)])) := rfl

/-- Running `rs₁ ++ rs₂` runs `rs₁`, then `rs₂` from its transcript. -/
theorem runRoundsW_append (rs₁ rs₂ : List RoundSpec) (done : Done) :
    (runRoundsW (m := m) P L (rs₁ ++ rs₂) done) = runRoundsW P L rs₁ done >>= runRoundsW P L rs₂ := by
  induction rs₁ generalizing done with
  | nil => simp [runRoundsW_nil]
  | cons s rs ih => simp only [List.cons_append, runRoundsW_cons, ih, bind_assoc]

end Tools

end Pi1.Proof.FiatShamir

end
