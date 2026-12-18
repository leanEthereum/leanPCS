-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Transcribed from `crates/membership/quotient/src/v5z/layout.rs` (`random_fill`, `STREAM_W`, `STREAM_T`,
-- `STREAM_PADDING`, `masked_witness`, `kernel_masks`, `MASK_GROUPS`, `mask_run`),
-- `crates/membership/quotient/src/v5z/prover.rs` (`Randomness::derive`, `KDF_KEY`),
-- `crates/membership/quotient/src/protocol.rs` (`cells_digest`, `KDF_CELLS`) and `rand_chacha` 0.9's
-- `ChaCha12Rng` (`from_seed`, `set_stream`, `fill_bytes`; its `guts.rs`). Keccak-256 is leanerVM's
-- (`Statement/Keccak.lean`, branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0).
import PcsQuotient5.Coins

/-!
# v5z's randomness, as the Rust prover draws it

A proof's randomness comes from a 32-byte **key**, `Keccak-256(membership-v5z-kdf-key ‖ seed ‖ label ‖ cells'
digest)` (`Randomness::derive`), from which **ChaCha12** draws every word: the padding rows (stream
`STREAM_PADDING`), `W`'s masks (stream `STREAM_W + lane`) and `T`'s (stream `STREAM_T + (lane << 24) + chunk`).

**ChaCha12** as `rand_chacha` 0.9's `ChaCha12Rng`: the state is the constants `"expand 32-byte k"`, the key's eight
little-endian words, the 64-bit block counter (words `12, 13`, low word first; `from_seed` sets it to `0`) and the
64-bit stream (words `14, 15`, low first; `set_stream`, on a fresh generator, sets them and nothing else); a block
is six double rounds (a column round then a diagonal round) and the input added word by word. `fill_bytes` writes
the blocks' words little-endian, from counter `0`; `random_fill` reads those bytes as little-endian 64-bit words,
so word `i` of a stream is keystream words `2i` (low) and `2i + 1` (high).

`RunCoins.ofKey` draws the four fields of `RunCoins` (`Coins.lean`) as the prover's layouts read them. The
keystreams are computed once per lane or task, lazily (`Thunk`), and kept as byte arrays: a field reads a word of
them.
-/

namespace PcsQuotient5

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-! ### ChaCha12 -/

/-- The ChaCha state: sixteen 32-bit words. -/
structure ChaState where
  (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt32)

/-- Rotate left by `n` (`0 < n < 32`). -/
@[inline] def rotl32 (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- The quarter round on `(a, b, c, d)`. -/
@[inline] def quarter (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b
  let d := rotl32 (d ^^^ a) 16
  let c := c + d
  let b := rotl32 (b ^^^ c) 12
  let a := a + b
  let d := rotl32 (d ^^^ a) 8
  let c := c + d
  let b := rotl32 (b ^^^ c) 7
  (a, b, c, d)

/-- A double round: the column round (quarter rounds on `0 4 8 12`, `1 5 9 13`, `2 6 10 14`, `3 7 11 15`), then
the diagonal round (`0 5 10 15`, `1 6 11 12`, `2 7 8 13`, `3 4 9 14`). -/
@[inline] def doubleRound (s : ChaState) : ChaState :=
  let (a0, a4, a8, a12) := quarter s.x0 s.x4 s.x8 s.x12
  let (a1, a5, a9, a13) := quarter s.x1 s.x5 s.x9 s.x13
  let (a2, a6, a10, a14) := quarter s.x2 s.x6 s.x10 s.x14
  let (a3, a7, a11, a15) := quarter s.x3 s.x7 s.x11 s.x15
  let (b0, b5, b10, b15) := quarter a0 a5 a10 a15
  let (b1, b6, b11, b12) := quarter a1 a6 a11 a12
  let (b2, b7, b8, b13) := quarter a2 a7 a8 a13
  let (b3, b4, b9, b14) := quarter a3 a4 a9 a14
  ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩

/-- Word-by-word sum of two states. -/
@[inline] def ChaState.add (s t : ChaState) : ChaState :=
  ⟨s.x0 + t.x0, s.x1 + t.x1, s.x2 + t.x2, s.x3 + t.x3, s.x4 + t.x4, s.x5 + t.x5, s.x6 + t.x6, s.x7 + t.x7,
    s.x8 + t.x8, s.x9 + t.x9, s.x10 + t.x10, s.x11 + t.x11, s.x12 + t.x12, s.x13 + t.x13, s.x14 + t.x14,
    s.x15 + t.x15⟩

/-- The state's sixteen words in order. -/
def ChaState.words (s : ChaState) : Array UInt32 :=
  #[s.x0, s.x1, s.x2, s.x3, s.x4, s.x5, s.x6, s.x7, s.x8, s.x9, s.x10, s.x11, s.x12, s.x13, s.x14, s.x15]

/-- The key's eight little-endian 32-bit words (bytes past the list's end read `0`). -/
def keyWords (key : List UInt8) : Array UInt32 :=
  let a := key.toArray
  (Array.range 8).map fun i ↦
    (a.getD (4 * i) 0).toUInt32 ||| ((a.getD (4 * i + 1) 0).toUInt32 <<< 8) |||
      ((a.getD (4 * i + 2) 0).toUInt32 <<< 16) ||| ((a.getD (4 * i + 3) 0).toUInt32 <<< 24)

/-- The input state of block `counter` of stream `stream` (`init_chacha`, `set_nonce`): constants
`"expand 32-byte k"`, the key's words, the counter (words `12, 13`), the stream (words `14, 15`). -/
def chachaInit (kw : Array UInt32) (counter stream : UInt64) : ChaState :=
  ⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
    kw.getD 0 0, kw.getD 1 0, kw.getD 2 0, kw.getD 3 0, kw.getD 4 0, kw.getD 5 0, kw.getD 6 0, kw.getD 7 0,
    counter.toUInt32, (counter >>> 32).toUInt32, stream.toUInt32, (stream >>> 32).toUInt32⟩

/-- ChaCha12's block of the key words `kw`: six double rounds, plus the input. -/
@[inline] def chachaBlockState (kw : Array UInt32) (counter stream : UInt64) : ChaState :=
  let s := chachaInit kw counter stream
  let r := doubleRound (doubleRound (doubleRound (doubleRound (doubleRound (doubleRound s)))))
  r.add s

/-- **ChaCha12's block** `counter` of stream `stream` under `key` (32 bytes): its sixteen output words. -/
def chachaBlock (key : List UInt8) (counter stream : UInt64) : Array UInt32 :=
  (chachaBlockState (keyWords key) counter stream).words

/-- Append a word's four little-endian bytes. -/
@[inline] def pushWord32 (out : ByteArray) (w : UInt32) : ByteArray :=
  (((out.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

/-- Append a block's 64 bytes. -/
def pushBlock (out : ByteArray) (s : ChaState) : ByteArray :=
  let o := pushWord32 (pushWord32 (pushWord32 (pushWord32 out s.x0) s.x1) s.x2) s.x3
  let o := pushWord32 (pushWord32 (pushWord32 (pushWord32 o s.x4) s.x5) s.x6) s.x7
  let o := pushWord32 (pushWord32 (pushWord32 (pushWord32 o s.x8) s.x9) s.x10) s.x11
  pushWord32 (pushWord32 (pushWord32 (pushWord32 o s.x12) s.x13) s.x14) s.x15

/-- **The keystream bytes** of stream `stream` from counter `0`, enough for `count` 64-bit words: `⌈count / 8⌉`
blocks (`fill_bytes` on a fresh generator; `random_fill` reads only the first `8 count` bytes). -/
def keystreamWords (kw : Array UInt32) (stream : UInt64) (count : ℕ) : ByteArray := Id.run do
  let blocks := (count + 7) / 8
  let mut out := ByteArray.emptyWithCapacity (64 * blocks)
  for b in [0:blocks] do
    out := pushBlock out (chachaBlockState kw b.toUInt64 stream)
  return out

/-- The little-endian 64-bit word `i` of a byte array (bytes `8i … 8i + 7`; missing bytes read `0`). -/
@[inline] def wordLE (bytes : ByteArray) (i : ℕ) : UInt64 :=
  let j := 8 * i
  (bytes.get! j).toUInt64 ||| ((bytes.get! (j + 1)).toUInt64 <<< 8) ||| ((bytes.get! (j + 2)).toUInt64 <<< 16) |||
    ((bytes.get! (j + 3)).toUInt64 <<< 24) ||| ((bytes.get! (j + 4)).toUInt64 <<< 32) |||
    ((bytes.get! (j + 5)).toUInt64 <<< 40) ||| ((bytes.get! (j + 6)).toUInt64 <<< 48) |||
    ((bytes.get! (j + 7)).toUInt64 <<< 56)

/-- **`random_fill`** (`layout.rs`): `count` words of stream `stream` of `key`, word `i` the little-endian pair of
keystream words `2i`, `2i + 1`. -/
def randomFill (key : List UInt8) (stream : UInt64) (count : ℕ) : Array K :=
  let bytes := keystreamWords (keyWords key) stream count
  Array.ofFn (n := count) fun i ↦ K.ofLane (wordLE bytes i.val)

/-! ### The streams and the mask shapes (`layout.rs`) -/

/-- `STREAM_W`: `W`'s masks, stream `STREAM_W + lane`. -/
def streamW : UInt64 := (1 : UInt64) <<< 56
/-- `STREAM_T`: `T`'s masks, stream `STREAM_T + (lane << 24) + chunk`. -/
def streamT : UInt64 := (2 : UInt64) <<< 56
/-- `STREAM_PADDING`: the padding rows. -/
def streamPadding : UInt64 := (3 : UInt64) <<< 56

/-- `MASK_GROUPS`: `T`'s groups whose masks are dense. -/
def maskGroups : ℕ := 4
/-- `MASK_RUN` (`mask_run` at the deployed size): the in-lane positions of `T`'s sparse masks. -/
def maskRun : ℕ := 2 ^ 11
/-- `CHUNK` (`kernel_masks`): a task's positions, at most. -/
def chunkMax : ℕ := 2 ^ 14
/-- `LANE_FOLD` (`pcs_claim`): `64 = 2^6` lanes. -/
def laneFold : ℕ := 6

/-! ### The key (`Randomness::derive`, `cells_digest`) -/

/-- `KDF_CELLS` (`protocol.rs`). -/
def kdfCellsTag : List UInt8 := "pcs-quotient-kdf-v3-cells".toUTF8.toList
/-- `KDF_KEY` (`v5z/prover.rs`). -/
def kdfKeyTag : List UInt8 := "membership-v5z-kdf-key".toUTF8.toList
/-- `RUN` (`cells_digest`): the words hashed together. -/
def cellsRun : ℕ := 2 ^ 12

/-- **`cells_digest`** (`protocol.rs`): Keccak-256 of `KDF_CELLS`, the cells' count as eight little-endian bytes, and
the digests of the runs of `2^12` cells (the last run partial), each the Keccak-256 of its words' little-endian
bytes. 32 bytes. -/
def cellsDigest (cells : Array K) : List UInt8 :=
  let runs := (cells.size + cellsRun - 1) / cellsRun
  let digests := (List.range runs).flatMap fun r ↦
    digestBytes (keccak256 ((cells.extract (r * cellsRun) ((r + 1) * cellsRun)).toList.flatMap
      fun w ↦ wordBytes w.lane))
  digestBytes (keccak256 (kdfCellsTag ++ wordBytes cells.size.toUInt64 ++ digests))

/-- **The proof's key** (`Randomness::derive`): Keccak-256(`membership-v5z-kdf-key` ‖ seed ‖ label ‖ the cells'
digest), 32 bytes. `label` is the transcript's (`verifier.rs`'s `label`). -/
def kdfKey (seed : List UInt8) (label : List UInt8) (cells : Array K) : List UInt8 :=
  digestBytes (keccak256 (kdfKeyTag ++ seed ++ label ++ cellsDigest cells))

/-! ### The coins (`RunCoins`) -/

/-- **The padding rows' words** (`Randomness::derive`): `3 rows` words of stream `STREAM_PADDING`, in chunks
`[x, y, c]`. -/
def padWords (key : List UInt8) (rows : ℕ) : Array (K × K × K) :=
  let w := randomFill key streamPadding (3 * rows)
  Array.ofFn (n := rows) fun k ↦ (w[3 * k.val]!, w[3 * k.val + 1]!, w[3 * k.val + 2]!)

/-- `W`'s lane keystreams (`masked_witness`): lane `l` (of 64) has `2^d` words of stream `STREAM_W + l` if odd,
`2^(d-1)` if even (its other half is data). -/
def wLaneStreams (kw : Array UInt32) (d : ℕ) : Array (Thunk ByteArray) :=
  (Array.range 64).map fun l ↦
    Thunk.mk fun _ ↦ keystreamWords kw (streamW + l.toUInt64) (if l % 2 = 1 then 2 ^ d else 2 ^ (d - 1))

/-- `T`'s masked positions in task `(g, c)` (`kernel_masks`'s `masked`): the whole chunk in the dense groups, the
positions below `MASK_RUN` elsewhere. -/
def tMasked (g c chunk run : ℕ) : ℕ :=
  if g < maskGroups then chunk else min ((min maskRun run) - c * chunk) chunk

/-- `T`'s task keystreams (`kernel_masks`): task `lane · perLane + c` draws, from stream
`STREAM_T + (lane << 24) + c`, `masked` words at `a = 0` (the `μ`s) and `4 masked` at `a = 1` (slot `f`'s at
`f masked + i`). -/
def tTaskStreams (kw : Array UInt32) (chunk run perLane : ℕ) : Array (Thunk ByteArray) :=
  (Array.range (64 * perLane)).map fun task ↦
    let lane := task / perLane
    let c := task % perLane
    let masked := tMasked (lane / 2) c chunk run
    Thunk.mk fun _ ↦
      keystreamWords kw (streamT + (lane.toUInt64 <<< 24) + c.toUInt64)
        (if lane % 2 = 1 then 4 * masked else masked)

/-- The coins read from the precomputed streams (`ofKey`): `d` `W`'s in-lane bits; `run`, `chunk`, `perLane`
`T`'s in-lane positions, a task's, a lane's tasks. Not inlined, so that the streams are built once, before the
closures that read them. -/
@[noinline] def coinsOfStreams (pads : Array (K × K × K)) (wl : Array (Thunk ByteArray)) (d : ℕ)
    (tt : Array (Thunk ByteArray)) (run chunk perLane : ℕ) : RunCoins where
  pad k := pads.getD k (0, 0, 0)
  maskW i :=
    let lane := i >>> d
    let w := i % 2 ^ d
    if lane < 64 ∧ (lane % 2 = 1 ∨ w < 2 ^ (d - 1)) then K.ofLane (wordLE (wl[lane]!).get w) else 0
  muT g x :=
    if g < 32 ∧ x < run then
      let c := x / chunk
      let i := x % chunk
      if i < tMasked g c chunk run then K.ofLane (wordLE (tt[(2 * g) * perLane + c]!).get i) else 0
    else 0
  freeT g f x :=
    if g < 32 ∧ f < 4 ∧ x < run then
      let c := x / chunk
      let i := x % chunk
      let masked := tMasked g c chunk run
      if i < masked then K.ofLane (wordLE (tt[(2 * g + 1) * perLane + c]!).get (f * masked + i)) else 0
    else 0

/-- **A proof's coins from its key**, for a circuit of `2^m` cells (`m = logRows + 2`) with `rows` padding rows:
`pad k` the padding row `k`'s `[x, y, c]`; `maskW i` the word `masked_witness` puts at `W`'s position `i` off the
data positions (`W` has `m + 2` variables, `d = m + 2 − 6` in-lane bits: lane `i >> d`, word `i mod 2^d`; `0` at
data positions); `muT g x` the `μ` `kernel_masks` adds at lane `2g` (`a = 0`), position `x`; `freeT g f x` the word
at lane `2g + 1` (`a = 1`), slot `f`, position `x` (`T` has `m − 4` coefficient bits a slot; `0` where unmasked).
The keystreams are computed once each, when first read. -/
def RunCoins.ofKey (key : List UInt8) (m rows : ℕ) : RunCoins :=
  let kw := keyWords key
  let d := m + 2 - laneFold
  let run := 2 ^ (m - 4)
  let chunk := min chunkMax run
  let perLane := run / chunk
  coinsOfStreams (padWords key rows) (wLaneStreams kw d) d (tTaskStreams kw chunk run perLane) run chunk perLane

end PcsQuotient5
