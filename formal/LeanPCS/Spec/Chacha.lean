module

public import LeanPCS.Spec.Bytes

/-!
# ChaCha12 and its Keccak-256 KDF

The membership prover's coins (`crates/membership/quotient/src/v5z/prover.rs`, `Randomness::derive`;
`crates/membership/quotient/src/v5z/layout.rs`, `random_fill`): a key `keccak256(KDF_KEY ‖ seed ‖ label ‖ cells'
digest)`, then `rand_chacha`'s `ChaCha12Rng` (0.9) seeded with the key, `set_stream(stream)`, `fill_bytes`, its bytes
read as little-endian 64-bit words.

`ChaCha12Rng` is Bernstein's ChaCha with 12 rounds, a 64-bit block counter and a 64-bit stream: the state is the
four constants `"expand 32-byte k"`, the key as eight little-endian words, the counter (low word first) and the
stream (low word first); a block is the state after six double rounds plus the state, sixteen little-endian words.
A fresh generator's `fill_bytes` gives blocks `0, 1, 2, …` in order.
-/

@[expose] public section

namespace LeanPCS.Spec.Chacha

open Spec.Field

/-- ChaCha's rounds here. -/
def rounds : Nat := 12

/-- The KDF's key (`KDF_KEY`). -/
def kdfKey : Bytes := ascii "membership-v5z-kdf-key"

/-- The stream of `W`'s masks, `+ lane` (`+ 64 + lane` for its `h = 1` masks) (`layout::STREAM_W`). -/
def streamW : UInt64 := (1 : UInt64) <<< 56

/-- The stream of `T`'s masks, `+ 2^24 lane + chunk` (`layout::STREAM_T`). -/
def streamT : UInt64 := (2 : UInt64) <<< 56

/-- The stream of the padding rows (`layout::STREAM_PADDING`). -/
def streamPadding : UInt64 := (3 : UInt64) <<< 56

/-- The ChaCha12 key of a run: `keccak256(KDF_KEY ‖ seed ‖ label ‖ cells' digest)` (`Randomness::derive`). -/
def kdf (seed label cellsDigest : Bytes) : Bytes := keccak256 (kdfKey ++ seed ++ label ++ cellsDigest)

/-- A 32-bit word rotated left by `n` bits, `0 < n < 32`. -/
def rotl (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- The quarter round on words `a, b, c, d` of the state. -/
def quarterRound (x : Vector UInt32 16) (a b c d : Fin 16) : Vector UInt32 16 :=
  let x := x.set a (x[a] + x[b])
  let x := x.set d (rotl (x[d] ^^^ x[a]) 16)
  let x := x.set c (x[c] + x[d])
  let x := x.set b (rotl (x[b] ^^^ x[c]) 12)
  let x := x.set a (x[a] + x[b])
  let x := x.set d (rotl (x[d] ^^^ x[a]) 8)
  let x := x.set c (x[c] + x[d])
  x.set b (rotl (x[b] ^^^ x[c]) 7)

/-- A double round: the four columns, then the four diagonals. -/
def doubleRound (x : Vector UInt32 16) : Vector UInt32 16 :=
  let x := quarterRound x 0 4 8 12
  let x := quarterRound x 1 5 9 13
  let x := quarterRound x 2 6 10 14
  let x := quarterRound x 3 7 11 15
  let x := quarterRound x 0 5 10 15
  let x := quarterRound x 1 6 11 12
  let x := quarterRound x 2 7 8 13
  quarterRound x 3 4 9 14

/-- Word `i` of `bytes`, little-endian (zeros past its end). -/
def le32 (bytes : Bytes) (i : Nat) : UInt32 :=
  (List.range 4).foldl (fun acc k ↦ acc ||| ((bytes.getD (4 * i + k) 0).toUInt32 <<< (8 * k).toUInt32)) 0

/-- A word's four bytes, little-endian. -/
def le32Bytes (w : UInt32) : Bytes := (List.range 4).map fun k ↦ (w >>> (8 * k).toUInt32).toUInt8

/-- The initial state of block `counter` of stream `stream` of a 32-byte key. -/
def initialState (key : Bytes) (stream counter : UInt64) : Vector UInt32 16 :=
  #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
    le32 key 0, le32 key 1, le32 key 2, le32 key 3, le32 key 4, le32 key 5, le32 key 6, le32 key 7,
    counter.toUInt32, (counter >>> 32).toUInt32, stream.toUInt32, (stream >>> 32).toUInt32]

/-- **One ChaCha12 block**, 64 bytes, of a 32-byte key, a stream and a block counter. -/
def block (key : Bytes) (stream counter : UInt64) : Bytes :=
  let start := initialState key stream counter
  let mixed := (List.range (rounds / 2)).foldl (fun x _ ↦ doubleRound x) start
  (List.finRange 16).flatMap fun i ↦ le32Bytes (mixed[i] + start[i])

/-- **The first `len` bytes of stream `stream` of `key`**: blocks `0, 1, …` (`ChaCha12Rng::from_seed`,
`set_stream`, `fill_bytes`). -/
def keystream (key : Bytes) (stream : UInt64) (len : Nat) : Bytes :=
  ((List.range ((len + 63) / 64)).flatMap fun c ↦ block key stream c.toUInt64).take len

/-- **`count` uniform `K`-words from stream `stream` of `key`**, eight little-endian bytes each (`random_fill`). -/
def words (key : Bytes) (stream : UInt64) (count : Nat) : List K :=
  let bytes := keystream key stream (8 * count)
  (List.range count).map fun i ↦ K.ofLane (Spec.Keccak.littleEndianLane bytes i)

end LeanPCS.Spec.Chacha

end
