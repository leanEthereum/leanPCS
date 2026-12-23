module

public import Spec.Pi1.Tables

/-!
# π1: the transcript

`crates/leanvm/statement/src/transcript.rs`: the Keccak-256 channel (`KeccakChannel`), its wide draws, 40-byte roots.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters

/-- **The channel**: its state and the stream's bytes left. STUB(WP-S3) -/
structure KeccakChannel where
  state : Bytes
  rest : Bytes
  deriving Inhabited

/-- The channel's start on the name, the contract's IV and the public input. STUB(WP-S3) -/
opaque KeccakChannel.init (name iv publicInput stream : Bytes) : KeccakChannel

/-- Read a scalar. STUB(WP-S3) -/
opaque KeccakChannel.read (channel : KeccakChannel) : Option (E × KeccakChannel)

/-- Read a 40-byte root. STUB(WP-S3) -/
opaque KeccakChannel.readRoot (channel : KeccakChannel) : Option (LeanPcs.Digest320 × KeccakChannel)

/-- A wide draw of `count` challenges (`sample_wide`). STUB(WP-S3) -/
opaque KeccakChannel.sampleWide (channel : KeccakChannel) (count : Nat) : List E × KeccakChannel

end Spec.Pi1

end
