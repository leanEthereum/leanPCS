module

public import Pi1.Sound.Code.Prog

/-!
# The verifier's pure parts on `E`

On `E` every scalar operation of the channel (`const`, `add`, `mul`, `bits`, `ringWeight`) is `pure`. A part of the
verifier that reads nothing and draws nothing is the **same function run in `Except Error`** (`PureM`, whose channel
instance computes the scalars as `ChannelM`'s does and rejects every read and draw), lifted (`liftE`): `pure` of its
value or the error. `liftE` is a monad morphism (`liftE_bind`, `liftE_foldlM`, `liftE_mapM`), and each scalar
operation lifts to `ChannelM`'s (`liftE_add`, …), so a pure part's equation is an unfolding (`zero_eq`, `one_eq`,
`pow_eq`, `sumList_eq`, `powers_eq`, `squares_eq`, `eqKernel_eq`, `eqEval_eq`, `dot_eq`, `polyEval_eq`, `digits_eq`,
`activeVanishingFromBits_eq`, `vanishingRatio_eq`, `coordinatesAt_eq`). The parts' values are then explicit
functions (`f (M := PureM) args`) of their arguments, which the chain program's zeros and result are made of.
-/

@[expose] public section

namespace Pi1.Sound.Code

open Spec Spec.Pi1 LeanVM.Parameters LeanVM.Semantics

/-- **The pure monad**: the verifier's errors. -/
abbrev PureM := Except Error

/-- **`E` with no stream**: the scalars as on `ChannelM`, every read and draw rejected, no value collected. -/
instance pureChannel : Channel E PureM where
  const x := pure x
  add a b := pure (a + b)
  mul a b := pure (a * b)
  bits x shift width := pure (eBits x shift width)
  ringWeight point onePlusR map := pure (Tower.ringWeightE point onePlusR map)
  same a b := a == b
  nextScalar := throw .streamExhausted
  nextRoot := throw .streamExhausted
  nextInteger _ := throw .streamExhausted
  sample := throw .streamExhausted
  sampleNarrow := throw .streamExhausted
  sampleWide _ := throw .streamExhausted
  requireZero _ := pure ()
  reject e := throw e

section Lift

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **A pure computation in the channel**: its value, or its error. -/
def liftE {α : Type} : PureM α → ChannelM m α
  | .ok a => pure a
  | .error e => throw e

omit [LawfulMonad m] in
@[simp] theorem liftE_pure {α : Type} (a : α) : liftE (m := m) (pure a : PureM α) = pure a := rfl

omit [LawfulMonad m] in
@[simp] theorem liftE_ok {α : Type} (a : α) : liftE (m := m) (Except.ok a : PureM α) = pure a := rfl

@[simp] theorem liftE_bind {α β : Type} (x : PureM α) (f : α → PureM β) :
    liftE (m := m) (x >>= f) = liftE x >>= fun a ↦ liftE (f a) := by
  cases x with
  | error e =>
    show liftE (.error e) = (throw e : ChannelM m α) >>= _
    rw [throw_bind]
    rfl
  | ok a => show liftE (f a) = pure a >>= _; rw [pure_bind]

@[simp] theorem liftE_map {α β : Type} (f : α → β) (x : PureM α) :
    liftE (m := m) (f <$> x) = f <$> liftE x := by
  rw [map_eq_bind_pure_comp, liftE_bind, map_eq_bind_pure_comp]
  rfl

theorem liftE_foldlM {α β : Type} (f : β → α → PureM β) :
    ∀ (l : List α) (init : β),
      liftE (m := m) (l.foldlM f init) = l.foldlM (fun b a ↦ liftE (f b a)) init
  | [], _ => rfl
  | a :: l, init => by
    simp only [List.foldlM_cons, liftE_bind]
    exact bind_congr fun b ↦ liftE_foldlM f l b

theorem liftE_mapM {α β : Type} (f : α → PureM β) :
    ∀ l : List α, liftE (m := m) (l.mapM f) = l.mapM fun a ↦ liftE (f a)
  | [] => rfl
  | a :: l => by
    simp only [List.mapM_cons, liftE_bind, liftE_pure]
    exact bind_congr fun b ↦ by rw [liftE_mapM f l]

omit [LawfulMonad m] in
@[simp] theorem liftE_const (x : E) :
    liftE (m := m) (Channel.const (S := E) (M := PureM) x) = Channel.const (S := E) (M := ChannelM m) x := rfl

omit [LawfulMonad m] in
@[simp] theorem liftE_add (a b : E) :
    liftE (m := m) (Channel.add (S := E) (M := PureM) a b) = Channel.add (S := E) (M := ChannelM m) a b := rfl

omit [LawfulMonad m] in
@[simp] theorem liftE_mul (a b : E) :
    liftE (m := m) (Channel.mul (S := E) (M := PureM) a b) = Channel.mul (S := E) (M := ChannelM m) a b := rfl

omit [LawfulMonad m] in
@[simp] theorem liftE_bits (x : E) (shift width : Nat) :
    liftE (m := m) (Channel.bits (S := E) (M := PureM) x shift width) =
      Channel.bits (S := E) (M := ChannelM m) x shift width := rfl

omit [LawfulMonad m] in
@[simp] theorem liftE_ringWeight (point onePlusR map : List E) :
    liftE (m := m) (Channel.ringWeight (S := E) (M := PureM) point onePlusR map) =
      Channel.ringWeight (S := E) (M := ChannelM m) point onePlusR map := rfl

omit [LawfulMonad m] in
@[simp] theorem liftE_reject {α : Type} (e : Error) :
    liftE (m := m) (Channel.reject (S := E) (M := PureM) (α := α) e) =
      Channel.reject (S := E) (M := ChannelM m) (α := α) e := rfl

end Lift

end Pi1.Sound.Code

end
