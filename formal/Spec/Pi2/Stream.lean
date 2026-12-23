module

public import Spec.Pi2.Cantor

/-!
# π2: the transcript's Keccak-256 chain, over a permutation

`crates/leanvm/statement/src/transcript.rs`'s `KeccakChannel`, the reads π2's verifier makes (`next_scalar`,
`next_root`, `next_integer`, `next_narrow`, `sample`, `require_nonzero`, `finish`), with every Keccak-256 call made of
the permutation `π` (`Spec.keccak256With π`, as leanPCS's `Spec`); the deployed chain is `π = keccakPerm`.

The channel holds the stream, the bytes read (`cursor`), those absorbed and the state: a challenge is the state's low
192 bits after `state ← keccak256(state ‖ stream[absorbed .. cursor])`.
-/

@[expose] public section

namespace Spec.Pi2

open LeanVM.Parameters LeanVM.Semantics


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

/-- The challenge a state gives: its low 192 bits, limb 0 lowest (`challenge_of`). -/
def challengeOf (state : Bytes) : E := ⟨beK (slice state 24 32), beK (slice state 16 24), beK (slice state 8 16)⟩

/-- A 24-byte scalar as the stream carries it: `c2, c1, c0`, big-endian. -/
def scalarOf (bytes : Bytes) : E := ⟨beK (slice bytes 16 24), beK (slice bytes 8 16), beK (slice bytes 0 8)⟩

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
def nextScalar : ChanM m E := do return scalarOf (← take 24)

/-- The next `count` scalars (`next_scalars`). -/
def nextScalars (count : Nat) : ChanM m (List E) := (List.range count).mapM fun _ ↦ nextScalar

/-- The next root, 40 bytes (`next_root`): its bytes `0 .. 16` as `c1, c0` of the first scalar, its bytes `16 .. 40`
as the second; and the 40 bytes. -/
def nextRoot : ChanM m ((E × E) × Bytes) := do
  let head ← take 16
  let tail ← take 24
  return ((⟨beK (slice head 8 16), beK (slice head 0 8), 0⟩, scalarOf tail), head ++ tail)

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
  return challengeOf state

end Ops

end Spec.Pi2

end
