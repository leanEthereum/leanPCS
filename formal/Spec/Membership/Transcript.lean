module

public import Spec.Membership.Layout
public import Spec.Chain

/-!
# Membership: the transcript

`crates/membership/quotient/src/transcript.rs` (`root_halves`, `halves_root`, `Chain`): the PIOPs' one chain
(`Spec.Chain`: the sponge with the domain byte `0x02`). The state is 40 bytes, first the chain's state of the label
(`Chain.initWith`). A challenge is a step on the state and the stream's bytes sent since the last challenge, exactly as
the frame's transcript holds them (a root's 40 bytes, a scalar's 24, `elementBytes`): the new state is the hash's first
40 bytes and the challenge its last 24 (`Chain.sampleWith`); a step of two challenges (`Chain.sampleTwoWith`) reads
the second from the rate's bytes `40 .. 64`. A 40-byte root rides the stream as two scalars (`rootHalves`). Over a
permutation `π` (`…With`).
-/

@[expose] public section

namespace Spec.Membership

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)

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

/-- **The chain** (`Chain`): its 40-byte state and the stream's bytes sent since the last challenge. -/
structure Chain where
  state : Bytes
  pending : Bytes
  deriving Inhabited

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The chain on a label (`ProverChain::new` of `chain_seed(label)`): the chain's state of the label. -/
def Chain.initWith (label : Bytes) : m Chain := do
  return ⟨← Spec.Chain.chainStateWith π label, []⟩

/-- **A challenge** (`Chain::sample_wide(1)`): the state the chain's state of `state ‖ pending`, and its last 24
bytes as an element. -/
def Chain.sampleWith (chain : Chain) : m (E × Chain) := do
  let state ← Spec.Chain.chainStateWith π (chain.state ++ chain.pending)
  return (elementOfBytes (state.drop 16), ⟨state, []⟩)

/-- **Two challenges of one step** (`Chain::sample_wide(2)`): the chain's hash of `state ‖ pending`, the new state its
first 40 bytes; the first challenge the state's last 24 bytes, the second the rate's bytes `40 .. 64`. -/
def Chain.sampleTwoWith (chain : Chain) : m ((E × E) × Chain) := do
  let out ← Spec.Chain.chainRateWith π (chain.state ++ chain.pending)
  let state := out.take Spec.Chain.stateBytes
  return ((elementOfBytes (state.drop 16), elementOfBytes ((out.drop 40).take 24)), ⟨state, []⟩)

end With

/-- Bytes sent (`ProverChain::send`, `send_root`; `VerifierChain::next`, `next_root`): absorbed at the next
challenge. -/
def Chain.absorb (chain : Chain) (bytes : Bytes) : Chain := { chain with pending := chain.pending ++ bytes }

end Spec.Membership

end
