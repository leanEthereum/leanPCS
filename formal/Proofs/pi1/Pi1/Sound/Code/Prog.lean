module

public import Pi1.Sound.Code.Base
public import Pi1.Flock.Uni.Prog

/-!
# Chain programs on `Spec.Pi1`'s channel

A chain program (`UniSound.ChainProg`, `Pi1/Flock/Uni/Prog.lean`: rounds of `Compose.RoundSpec`, each round's zeros,
a tail and its zeros, the result, each a function of the transcript so far, `UniSound.Done`) is run here on
`Spec.Pi1.ChannelM m` (any monad `m`, any permutation). π1-rec4's stream says more than the rounds do: a round may
start with 4-byte integers (the row counts) and read scalars before its root (`C2`'s slices), and a round draws its
challenges one way (`sample`, `sampleNarrow`, or one `sampleWide`). That is the **layout** (`Layout`, by the round's
index); a round's message (`UniSound.UMsg`) is its root's two scalars and all its values in the order read (the
integers, as `eK` scalars, then the scalars).

`runRoundsW P L`, `runW P L`: round by round the integers, the scalars before the root, the root, the other scalars,
the round's zeros, the draw; then the tail, its zeros, the result. That a phase of the verifier is a chain program is
an observational equality (`Code.ObsEq`) of the phase with `runW`: the code-level link.

A round's bytes (`Layout.roundBytes`): `4` an integer, `24` a scalar, `40` a root (`next_root`: 16 bytes, then a
scalar).
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics UniSound

/-- **How a round draws its challenges**: one (`sample`), one narrow (`sampleNarrow`), or `n` from one hash's rate
(`sampleWide n`). -/
inductive Draw where
  | plain
  | narrow
  | wide (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The challenges a draw gives. -/
def Draw.count : Draw → Nat
  | .plain => 1
  | .narrow => 1
  | .wide n => n

/-- **A chain program's layout in the stream**, by round index: its 4-byte integers (read first), its scalars read
before its root, its draw. -/
structure Layout where
  ints : Nat → Nat
  pre : Nat → Nat
  draw : Nat → Draw

/-- A round's bytes in the stream. -/
def Layout.roundBytes (L : Layout) (j : Nat) (s : Compose.RoundSpec) : Nat :=
  4 * L.ints j + 24 * (s.nv - L.ints j) + if s.root then 40 else 0

/-- **A layout fits rounds**: each round's integers and scalars before its root are among its values, and its draw
gives its `ns + 1` challenges. -/
def Layout.Fits (L : Layout) (rounds : List Compose.RoundSpec) : Prop :=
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
  | .narrow => (fun x ↦ [x]) <$> Channel.sampleNarrow (S := E) (M := ChannelM m)
  | .wide n => Channel.sampleWide (S := E) (M := ChannelM m) n

/-- **Round `j`'s message**: its integers, its scalars before its root, the root, its other scalars. -/
def readRound (L : Layout) (j : Nat) (s : Compose.RoundSpec) : ChannelM m UMsg := do
  let ints ← (List.range (L.ints j)).mapM fun _ ↦ Channel.nextInteger (S := E) (M := ChannelM m) 4
  let pre ← nextScalars (S := E) (M := ChannelM m) (L.pre j)
  let root ← if s.root then some <$> Channel.nextRoot (S := E) (M := ChannelM m) else pure none
  let post ← nextScalars (S := E) (M := ChannelM m) (s.nv - L.ints j - L.pre j)
  pure (root, ints ++ pre ++ post)

variable {α : Type} (P : ChainProg α) (L : Layout)

/-- The rounds from `rs` on, after the transcript `done`: each round's message, its zeros, its draw. -/
def runRoundsW : List Compose.RoundSpec → Done → ChannelM m Done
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

theorem runC_requireZeros (zs : List E) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (requireZeros (m := m) zs) π c = pure (.ok (), zs.foldl pushZero c) := by
  induction zs generalizing c with
  | nil => rfl
  | cons z zs ih =>
    simp only [requireZeros, runC_bind, runC_requireZero, pure_bind, ih]
    rfl

theorem runC_drawPlain (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (Draw.plain.run (m := m)) π c =
      (fun s ↦ (.ok [challengeOf s], afterDraw c s)) <$> keccak256With π c.absorbing := by
  rw [Draw.run, runC_map, runC_sample, Functor.map_map]
  rfl

theorem runC_drawNarrow (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC (Draw.narrow.run (m := m)) π c =
      (fun s ↦ (.ok [narrow (challengeOf s)], afterDraw c s)) <$> keccak256With π c.absorbing := by
  rw [Draw.run, runC_map, runC_sampleNarrow, Functor.map_map]
  rfl

theorem runC_drawWide (n : Nat) (π : KeccakState → m KeccakState) (c : KeccakChannel) :
    runC ((Draw.wide n).run (m := m)) π c =
      (fun out ↦ (.ok ((List.range n).map (challengeAt out)), afterDraw c (out.take 32))) <$>
        keccak256RateWith π c.absorbing :=
  runC_sampleWide n π c

/-- **A draw is blind to the values required zero**, and never rejects. -/
theorem zeroBlind_draw (d : Draw) : ZeroBlind (d.run (m := m)) := by
  intro π c x
  cases d with
  | plain =>
    rw [runC_drawPlain, runC_drawPlain, Functor.map_map]
    rfl
  | narrow =>
    rw [runC_drawNarrow, runC_drawNarrow, Functor.map_map]
    rfl
  | wide n =>
    rw [runC_drawWide, runC_drawWide, Functor.map_map]
    rfl

end Lemmas

end Pi1.Sound.Code

end

/-- info: 'Pi1.Sound.Code.zeroBlind_draw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Code.zeroBlind_draw
