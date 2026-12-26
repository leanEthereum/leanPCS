module

public import Spec.Membership.Layout

/-!
# Membership: the transcript

`crates/membership/quotient/src/transcript.rs` (`root_halves`, `halves_root`, `chain_hash`, `Chain`): a SHAKE256-320
chain. The state is 40 bytes, first the chaining function `chainHashWith` (SHAKE256-320, leanPCS's hash) of the label.
A challenge is the chaining function of the state and of every scalar sent since the last challenge, each a 32-byte
big-endian word (eight zero bytes, then its 24 bytes); the digest is the new state, and its last 24 bytes (its low 192
bits) the challenge. A 40-byte root rides the stream as two scalars (`rootHalves`). Over a permutation `π`
(`…With`).
-/

@[expose] public section

namespace Spec.Membership

open Spec.Field Spec.Keccak

/-- **`root_halves`**: a 40-byte root as two scalars, its first 16 bytes as a big-endian number (`c₁` its first 8
bytes, `c₀` the next 8, `c₂ = 0`), then its last 24 as an element. -/
def rootHalves (root : Bytes) : E × E :=
  (E.ofLimbs (K.ofBits (beNat ((root.drop 8).take 8))) (K.ofBits (beNat (root.take 8))) 0,
    elementOfBytes ((root.drop 16).take 24))

/-- **`halves_root`**: the root two scalars stand for, if the first has no third limb. -/
def halvesRoot (scalars : E × E) : Option Bytes :=
  if scalars.1.c2 = 0 then
    some (beBytes 8 scalars.1.c1.lane.toNat ++ beBytes 8 scalars.1.c0.lane.toNat ++ elementBytes scalars.2)
  else none

/-- **The chain** (`Chain`): its 40-byte state and the scalars sent since the last challenge. -/
structure Chain where
  state : Bytes
  pending : List E
  deriving Inhabited

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The chaining function** (`chain_hash`): SHAKE256-320 of `data` (`Spec.LeanPcs.shake256_320With`), its 40
bytes. The chain's one hash: every state is its digest. -/
def chainHashWith (data : Bytes) : m Bytes := LeanPcs.digestBytes <$> LeanPcs.shake256_320With π data

/-- The chain on a label (`Chain::new`): the state `chainHash(label)`. -/
def Chain.initWith (label : Bytes) : m Chain := do
  return ⟨← chainHashWith π label, []⟩

/-- **A challenge** (`Chain::sample`): the state `chainHash(state ‖ (0^8 ‖ x)…)` of the pending scalars `x`, and
its last 24 bytes as an element. -/
def Chain.sampleWith (chain : Chain) : m (E × Chain) := do
  let input := chain.state ++ chain.pending.flatMap fun x ↦ List.replicate 8 0 ++ elementBytes x
  let state ← chainHashWith π input
  return (elementOfBytes (state.drop 16), ⟨state, []⟩)

end With

/-- A scalar sent (`ProverChain::send`, `VerifierChain::next`): absorbed at the next challenge. -/
def Chain.absorb (chain : Chain) (x : E) : Chain := { chain with pending := chain.pending ++ [x] }

/-- The scalars sent, in order. -/
def Chain.absorbAll (chain : Chain) (xs : List E) : Chain := xs.foldl Chain.absorb chain

end Spec.Membership

end
