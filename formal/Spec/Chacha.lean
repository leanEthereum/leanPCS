module

public import Spec.Bytes

/-!
# ChaCha12 and its Keccak-256 KDF

The membership prover's coins (`crates/membership/quotient/src/v5z/{prover,layout}.rs`: `Randomness::derive`,
`random_fill`): a key `keccak256(KDF_KEY ‖ seed ‖ label ‖ cells' digest)`, then ChaCha12 (`rand_chacha`'s
`ChaCha12Rng`) on numbered streams.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Chacha

open LeanVM.Parameters

/-- ChaCha's rounds here. -/
def rounds : Nat := 12

/-- The KDF's key (`KDF_KEY`). -/
def kdfKey : Bytes := ascii "membership-v5z-kdf-key"

/-- The stream of the padding rows (`STREAM_PADDING`). -/
def streamPadding : UInt64 := (3 : UInt64) <<< 56

/-- The ChaCha12 key of a run: `keccak256(KDF_KEY ‖ seed ‖ label ‖ cells' digest)` (`Randomness::derive`). -/
def kdf (seed label cellsDigest : Bytes) : Bytes := keccak256 (kdfKey ++ seed ++ label ++ cellsDigest)

/-- One ChaCha12 block, 64 bytes, of a 32-byte key, a stream and a block counter. STUB(WP-S1) -/
opaque block (key : Bytes) (stream counter : UInt64) : Bytes

/-- The first `len` bytes of stream `stream` of `key` (`ChaCha12Rng::set_stream`, `fill_bytes`). STUB(WP-S1) -/
opaque keystream (key : Bytes) (stream : UInt64) (len : Nat) : Bytes

/-- `count` uniform `K`-words from stream `stream` of `key`, eight little-endian bytes each (`random_fill`).
STUB(WP-S1) -/
opaque words (key : Bytes) (stream : UInt64) (count : Nat) : List K

end Spec.Chacha

end
