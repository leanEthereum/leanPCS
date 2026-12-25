module

public import Spec.Pi2.Cantor

/-!
# π2: the transcript's Keccak-256 chain, over a permutation

`crates/leanvm/statement/src/transcript.rs`'s `KeccakChannel`, the reads π2's verifier makes (`next_scalar`,
`next_root`, `next_integer`, `next_narrow`, `sample`, `require_nonzero`, `finish`), with every Keccak-256 call made of
the permutation `π` (`Spec.keccak256With π`, as leanPCS's `Spec`); the deployed chain is `π = keccakPerm`.

The channel holds the stream, the bytes read (`cursor`), those absorbed and the state: a challenge is the state's low
192 bits after `state ← keccak256(state ‖ stream[absorbed .. cursor])`. Scalars, roots and challenges are decoded as
π1's channel decodes them (`Pi1.scalarOfBytes`, `Pi1.rootHeadOfBytes`, `Pi1.challengeOf`); the channel is π2's own
(π1's `KeccakChannel` is generic over the scalar for the recorder and collects its zero checks; π2's rejects at once).
-/

@[expose] public section

namespace Spec.Pi2

open Spec.Field Spec.Keccak Spec.LeanIsa


/-- **The channel**'s state (`KeccakChannel`): the stream, the bytes read and absorbed, the Keccak state. -/
structure Chan where
  data : Bytes
  cursor : Nat
  absorbed : Nat
  state : Bytes
  deriving Inhabited

/-- The channel's monad: its state, and rejection (`none`). -/
abbrev ChanM (m : Type → Type) := StateT Chan (OptionT m)

/-- A channel at the seed (`KeccakChannel::new`). -/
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
def nextScalar : ChanM m E := do return Pi1.scalarOfBytes (← take 24)

/-- The next `count` scalars (`next_scalars`). -/
def nextScalars (count : Nat) : ChanM m (List E) := (List.range count).mapM fun _ ↦ nextScalar

/-- The next root, 40 bytes (`next_root`): its bytes `0 .. 16` as `c1, c0` of the first scalar, its bytes `16 .. 40`
as the second; and the 40 bytes. -/
def nextRoot : ChanM m ((E × E) × Bytes) := do
  let head ← take 16
  let tail ← take 24
  return ((Pi1.rootHeadOfBytes head, Pi1.scalarOfBytes tail), head ++ tail)

/-- The next integer of `n` bytes, big-endian (`next_integer`). -/
def nextInteger (n : Nat) : ChanM m E := do return ofK (beK (← take n))

/-- The next narrow element, 20 bytes: `c2` of 4 bytes, `c1`, `c0` (`next_narrow`). -/
def nextNarrow : ChanM m E := do
  let b ← take 20
  return ⟨beK (slice b 12 20), beK (slice b 4 12), beK (slice b 0 4)⟩

/-- Reject unless `x ≠ 0` (`require_nonzero`, enforced). -/
def requireNonzero (x : E) : ChanM m Unit := if x = 0 then failure else pure ()

/-- Reject unless the stream is read whole (`finish`). -/
def finish : ChanM m Unit := do
  let c ← get
  if c.cursor = c.data.length then pure () else failure

/-- A challenge over `π` (`sample`): the state hashed with the bytes read since the last challenge. -/
def sampleWith (π : KeccakState → m KeccakState) : ChanM m E := do
  let c ← get
  let state ← (keccak256With π (c.state ++ slice c.data c.absorbed c.cursor) : m Bytes)
  set { c with absorbed := c.cursor, state }
  return Pi1.challengeOf state

end Ops

end Spec.Pi2

end
