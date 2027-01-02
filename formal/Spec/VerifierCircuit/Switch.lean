module

public import Spec.VerifierCircuit.Class

/-! # Switched steps of the walk

A switched step records its cells and calls on both branches. Its reads take proof bytes only where the hint of its
selector is one. Its output and the whole sponge are `mux sel new old`.
-/

@[expose] public section

namespace Spec.VerifierCircuit

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- A value that a switched step returns, and its selection `sel ? on : keep`. -/
class Mux (α : Type) where
  mux : α → Val → α → Build α

instance : Mux Unit where
  mux _ _ _ := pure ()

instance : Mux Val where
  mux on sel keep := mux sel on keep

instance {α : Type} [Mux α] : Mux (List α) where
  mux on sel keep := do
    guard (on.length = keep.length)
    (on.zip keep).mapM fun (a, b) => Mux.mux a sel b

/-- Three words of `K` share one selection in `E`. -/
instance {n : Nat} : Mux (Vector Word n) where
  mux on sel keep := do
    let pad ← Word.constant 0
    let limbs := fun (ws : List Word) => Val.fromLimbs #v[ws.getD 0 pad, ws.getD 1 pad, ws.getD 2 pad]
    let groups ← ((groupsOfThree on.toList).zip (groupsOfThree keep.toList)).mapM fun (a, b) => do
      return (← (← mux sel (limbs a) (limbs b)).limbs).toList.take a.length
    let words := groups.flatten
    if h : words.length = n then return ⟨words.toArray, by simp [h]⟩ else failure

instance {α β : Type} [Mux α] [Mux β] : Mux (α × β) where
  mux on sel keep := do return (← Mux.mux on.1 sel keep.1, ← Mux.mux on.2 sel keep.2)

/-- The sponge of a switched step selects each lane, each pending value and the retained challenge. Both branches must
leave the pending tags and the retained grind the same. -/
instance : Mux Sponge where
  mux on sel keep := do
    guard (on.pending.map Prod.snd = keep.pending.map Prod.snd)
    guard (on.ground.isSome = keep.ground.isSome)
    let pending ← (on.pending.zip keep.pending).mapM fun ((a, tag), (b, _)) => do return (← mux sel a b, tag)
    let state ← Mux.mux on.state sel keep.state
    let ground ← match on.ground, keep.ground with
      | some a, some b => some <$> mux sel a b
      | _, _ => pure none
    return { state, pending, ground }

namespace Transcript

/-- Runs `step` with reads that take bytes only where the hint of `sel` is one. Elsewhere `step` reads an empty proof,
so each read gives zeros, and the cursor is the one before `step`. The front words of `step` are a unit with the
selector `sel`. -/
def readIf {α : Type} (sel : Val) (step : Walk α) : Walk α := do
  let t ← get
  let output ← if (← sel.value) = 1 then step else do
    set { t with cursor := { proof := [] }, reads := false }
    let output ← step
    modify fun u => { u with cursor := t.cursor, reads := t.reads }
    pure output
  modify fun u => { u with units := u.units.push (t.front.size, u.front.size, sel) }
  return output

/-- Runs `step` where `sel` is one and keeps `keep` and the sponge where it is zero: the step records its cells and
calls on both branches, its reads take bytes only where the hint of `sel` is one, and its output and the whole sponge
are `mux sel new old`. A constant selector records the step alone or nothing. -/
def switched {α : Type} [Mux α] (sel : Val) (keep : α) (step : Walk α) : Walk α := do
  if sel = .constant 1 then return ← step
  if sel = .constant 0 then return keep
  let sponge := (← get).sponge
  let output ← readIf sel step
  let t ← get
  set { t with sponge := ← Mux.mux t.sponge sel sponge }
  Mux.mux output sel keep

/-- `grindCheck` where `sel` is one. Where it is zero the nonce is free, since no nonce can be shown to exist for a
sponge of an inactive step. -/
def grindCheckIf (sel : Val) (n : Nat) : Walk Unit := do
  if sel = .constant 1 ∨ n = 0 then return ← grindCheck n
  guard (n ≤ 64)
  let nonce ← next
  let s ← get
  let (w, sponge) ← s.sponge.absorbNonce nonce
  set { s with sponge }
  for bit in (← bits w 0).take n do assertEqIf sel bit (.constant 0)

end Transcript

end Spec.VerifierCircuit
