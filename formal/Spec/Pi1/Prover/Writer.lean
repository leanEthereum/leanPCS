module

public import Spec.Pi1.Transcript

/-!
# π1: the prover's side of the channel

`crates/leanvm/statement/src/transcript.rs`'s `KeccakWriter`: the prover writes the stream and draws the challenges
the verifier draws. Its state is the verifier's `KeccakChannel` with every byte written so far read
(`cursor = stream.size`): a challenge is `KeccakChannel.sampleWith`'s, so the verifier reading the written stream
draws the same challenges by the same function.
-/

@[expose] public section

namespace Spec.Pi1

open Spec.Field Spec.Keccak Spec.LeanIsa

/-- The channel after writing `bytes`: appended to the stream, and read. -/
def KeccakChannel.write (c : KeccakChannel) (bytes : Bytes) : KeccakChannel :=
  { c with stream := c.stream ++ bytes.toArray, cursor := c.cursor + bytes.length }

/-- **The prover's monad**: the channel as state, over `m`. -/
abbrev WriterM (m : Type → Type) := StateT KeccakChannel m

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `KeccakWriter::new(seed)`: nothing written. -/
def KeccakChannel.writer (seed : Bytes) : KeccakChannel := KeccakChannel.start seed []

/-- Write bytes. -/
def writeBytes (bytes : Bytes) : WriterM m Unit := modify (·.write bytes)

/-- `send(x)`: a scalar's 24 bytes. -/
def send (x : E) : WriterM m Unit := writeBytes (scalarBytes x)

/-- `send` of each scalar. -/
def sendAll (xs : List E) : WriterM m Unit := xs.forM send

/-- `send_root(root)`: a commitment's 40-byte root, as it is. -/
def sendRoot (root : Bytes) : WriterM m Unit := writeBytes root

/-- `send_integer(value, bytes)`: big-endian, `bytes` bytes. -/
def sendInteger (value bytes : Nat) : WriterM m Unit :=
  writeBytes ((List.range bytes).reverse.map fun k ↦ (value >>> (8 * k)).toUInt8)

/-- `sample()`, over `π`. -/
def sampleW : WriterM m E := do
  let (x, c) ← StateT.lift ((← get).sampleWith π)
  set c
  pure x

/-- `sample_narrow()`, over `π`. -/
def sampleNarrowW : WriterM m E := narrow <$> sampleW π

/-- `sample_wide(count)`, over `π`. -/
def sampleWideW (count : Nat) : WriterM m (List E) := do
  let (xs, c) ← StateT.lift ((← get).sampleWideWith π count)
  set c
  pure xs

end With

end Spec.Pi1

end
