module

public import Spec.Pi2.Cantor

/-!
# π2: the transcript's chain, over a permutation

`crates/leanvm/statement/src/transcript.rs`'s `ChainChannel`, the reads π2's verifier makes (`next_scalar`,
`next_root`, `next_integer`, `sample`, `sample_wide(2)`, `require_nonzero`, `finish`), with every hash of the chain
made of the permutation `π` (`Spec.Chain.chainStateWith π`, `Spec.Chain`); the deployed chain is `π = keccakPerm`.

The channel holds the stream, the bytes read (`cursor`), those absorbed and the state: a challenge is the state's last
24 bytes after `state ← chain(state ‖ stream[absorbed .. cursor])` (its first 40 bytes); a wide draw of two (`α, γ`)
reads the second from the same hash's rate (`Spec.Chain.challengeAt`, its bytes `40 .. 64`). Scalars, roots and
challenges are decoded as the recorded verifier's channel decodes them (`Spec.Chain.scalarOfBytes`,
`Spec.Transcript.rootHeadOfBytes`, `Spec.Chain.challengeOf`); the channel is π2's own (the recording channel is generic
over the scalar and collects its zero checks; π2's rejects at once).
-/

@[expose] public section

namespace Spec.Pi2

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)


/-- **The channel**'s state (`ChainChannel`): the stream, the bytes read and absorbed, the 40-byte state. -/
structure Chan where
  data : Bytes
  cursor : Nat
  absorbed : Nat
  state : Bytes
  deriving Inhabited

/-- The channel's monad: its state, and rejection (`none`). -/
abbrev ChanM (m : Type → Type) := StateT Chan (OptionT m)

/-- A channel at the seed (`ChainChannel::new`). -/
def Chan.init (seed stream : Bytes) : Chan := ⟨stream, 0, 0, seed⟩

/-- Eight bytes (or fewer) as a `K` word, big-endian. -/
def beK (bytes : Bytes) : K := K.ofBits (beNat bytes)

/-- Bytes `a .. b` of a byte string. -/
def slice (bytes : Bytes) (a b : Nat) : Bytes := (bytes.drop a).take (b - a)


section Ops

variable {m : Type → Type} [Monad m]

/-- The next `n` bytes of the stream (`take`; `StreamExhausted` past its end). -/
def take (n : Nat) : ChanM m Bytes := do
  let c ← get
  if c.cursor + n ≤ c.data.length then
    set { c with cursor := c.cursor + n }
    return slice c.data c.cursor (c.cursor + n)
  else failure

/-- The next scalar, 24 bytes (`next_scalar`). -/
def nextScalar : ChanM m E := do return Spec.Chain.scalarOfBytes (← take 24)

/-- The next `count` scalars (`next_scalars`). -/
def nextScalars (count : Nat) : ChanM m (List E) := (List.range count).mapM fun _ ↦ nextScalar

/-- The next root, 40 bytes (`next_root`): its bytes `0 .. 16` as `c1, c0` of the first scalar, its bytes `16 .. 40`
as the second; and the 40 bytes. -/
def nextRoot : ChanM m ((E × E) × Bytes) := do
  let head ← take 16
  let tail ← take 24
  return ((Transcript.rootHeadOfBytes head, Spec.Chain.scalarOfBytes tail), head ++ tail)

/-- The next integer of `n` bytes, big-endian (`next_integer`). -/
def nextInteger (n : Nat) : ChanM m E := do return ofK (beK (← take n))

/-- Reject unless `x ≠ 0` (`require_nonzero`, enforced). -/
def requireNonzero (x : E) : ChanM m Unit := if x = 0 then failure else pure ()

/-- Reject unless the stream is read whole (`finish`). -/
def finish : ChanM m Unit := do
  let c ← get
  if c.cursor = c.data.length then pure () else failure

/-- A challenge over `π` (`sample`): the state hashed with the bytes read since the last challenge. -/
def sampleWith (π : KeccakState → m KeccakState) : ChanM m E := do
  let c ← get
  let state ← (Spec.Chain.chainStateWith π (c.state ++ slice c.data c.absorbed c.cursor) : m Bytes)
  set { c with absorbed := c.cursor, state }
  return Spec.Chain.challengeOf state

/-- Two challenges from one hash over `π` (`sample_wide(2)`): the state's (`sampleWith`'s), then the rate's next 24
bytes. -/
def samplePairWith (π : KeccakState → m KeccakState) : ChanM m (E × E) := do
  let c ← get
  let out ← (Spec.Chain.chainRateWith π (c.state ++ slice c.data c.absorbed c.cursor) : m Bytes)
  let state := out.take Spec.Chain.stateBytes
  set { c with absorbed := c.cursor, state }
  return (Spec.Chain.challengeOf state, Spec.Chain.challengeAt out 1)

end Ops

end Spec.Pi2

end
