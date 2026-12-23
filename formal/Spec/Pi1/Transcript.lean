module

public import Spec.Pi1.Tower

/-!
# π1: the transcript

`crates/leanvm/statement/src/transcript.rs`: the Keccak-256 chain over the stream (`KeccakChannel`), and the
sumchecks every reader of a channel runs (`sumcheck`, `sumcheck_pairs_drawn`).

* The stream is calldata bytes. A **scalar** is 24 bytes, big-endian (`c2`, `c1`, `c0`); a **root** is leanPCS's
  40-byte digest, read as two scalars: its bytes `0..16` (`c1`, `c0`), then its bytes `16..40` as a scalar
  (`root_halves`); a **packed integer** is big-endian.
* A **challenge** is one Keccak-256 of the state and of the stream's bytes since the last challenge, as they are:
  the digest is the new state, its low 192 bits the challenge (`challenge_of`). A **narrow** one cuts limb `2` to
  32 bits. A **wide draw** of `count ≤ 5` takes challenge `k` from the sponge's rate after the hash's last
  permutation, bytes `8 + 24k .. 32 + 24k` (`keccak256_rate`, `challenge_at`); challenge `0` is the digest's.
* The **seed** is the Keccak-256 of the 16-byte name, the contract's IV and the public input (`keccak_seed`).

Every hash goes through the permutation `π` (`…With π`, in any monad): Keccak-f[1600] deployed, the random
permutation in the model. The identities the verifier requires are collected (`Checks::Collect`).
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-! ## Bytes -/

/-- A big-endian 64-bit word of at most 8 bytes. -/
def beWord (bytes : Bytes) : UInt64 := bytes.foldl (fun acc b ↦ (acc <<< 8) ||| b.toUInt64) 0

/-- The 8 big-endian bytes of a word. -/
def wordBe (w : UInt64) : Bytes := (List.range 8).reverse.map fun k ↦ (w >>> (8 * k).toUInt64).toUInt8

/-- `scalar_bytes(x)`: 24 bytes, big-endian, `c2` first. -/
def scalarBytes (x : E) : Bytes := wordBe x.c2.lane ++ wordBe x.c1.lane ++ wordBe x.c0.lane

/-- A scalar from its 24 bytes (`next_scalar`). -/
def scalarOfBytes (b : Bytes) : E :=
  eNew (beWord ((b.drop 16).take 8)) (beWord ((b.drop 8).take 8)) (beWord (b.take 8))

/-- A root's first scalar from its bytes `0..16` (`next_root`): `c1` then `c0`, big-endian. -/
def rootHeadOfBytes (b : Bytes) : E := eNew (beWord ((b.drop 8).take 8)) (beWord (b.take 8)) 0

/-- A root's 40 bytes from the two scalars it is read as (the inverse of `root_halves`). -/
def rootBytes (head tail : E) : Bytes := wordBe head.c1.lane ++ wordBe head.c0.lane ++ scalarBytes tail

/-- `challenge_of(state)`: the state's last 24 bytes, limb `0` the last 8, big-endian. -/
def challengeOf (state : Bytes) : E := scalarOfBytes ((state.drop 8).take 24)

/-- `RATE_BYTES`. -/
def rateBytes : Nat := 136

/-- `WIDE_MAX`: the most challenges one wide draw gives. -/
def wideMax : Nat := 5

/-- `challenge_at(out, k)`: the rate's bytes `8 + 24k .. 32 + 24k`, read as `challenge_of` reads a state. -/
def challengeAt (out : Bytes) (k : Nat) : E := scalarOfBytes ((out.drop (8 + 24 * k)).take 24)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `keccak256(data)`'s 32 bytes, over `π`. -/
def keccak256BytesWith (data : Bytes) : m Bytes := do pure (digestBytes (← keccak256With π data))

/-- `keccak256_rate(data)`, over `π`: Keccak-256's sponge on `data`, its whole rate after the last permutation
(lanes `0 … 16`, little-endian), whose first 32 bytes are `keccak256(data)`. -/
def keccak256RateWith (data : Bytes) : m Bytes := do
  let state ← absorbWith π (data.length / rate) (Vector.replicate 25 0) data
  pure ((List.range 17).flatMap fun l ↦ wordBytes (Keccak.lane state l))

/-- `keccak_seed(name, iv, public_input)`, over `π`. -/
def seedWith (name iv publicInput : Bytes) : m Bytes := keccak256BytesWith π (name ++ iv ++ publicInput)

end With


/-! ## Sumchecks (`transcript.rs`) -/

/-- `cantor_beta1()`: `β_1` of the Cantor basis, the element of order 3 or it plus one, whichever has its low bit
clear: `x^((2^64 − 1)/3)` or it plus one. -/
def cantorBeta1 : E :=
  let g := gen ^ ((2 ^ 64 - 1) / 3)
  if g.c0.lane &&& 1 = 0 then g else g + 1

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

open Channel

/-- `sumcheck_round_poly(count, claim, eq_factor)`: the round polynomial's coefficients, one fixed by the claim.
Without an eq factor the stream holds `c0, c2, c3, …` and `c1 = claim + Σ c_(≥2)`; with `r` it holds `c1, c2, …` and
`c0 = claim + r Σ c_(≥1)`. -/
def sumcheckRoundPoly (count : Nat) (claim : S) (eqFactor : Option S) : M (List S) := do
  match eqFactor with
  | none =>
    let constant ← nextScalar
    let tail ← nextScalars (count - 2)
    pure ([constant, ← add claim (← sumList tail)] ++ tail)
  | some r =>
    let tail ← nextScalars (count - 1)
    pure ([← add claim (← mul r (← sumList tail))] ++ tail)

/-- `sumcheck_drawn(claim, count, equalities, narrow)`: one round an entry of `equalities`, its challenge narrow
when `narrowed`; the point and the last claim. -/
def sumcheckDrawn (claim : S) (count : Nat) (equalities : List (Option S)) (narrowed : Bool) : M (List S × S) := do
  let (point, claim) ← equalities.foldlM (fun (point, claim) equality ↦ do
    let message ← sumcheckRoundPoly count claim equality
    let challenge ← if narrowed then sampleNarrow else sample
    pure (point.push challenge, ← polyEval message challenge)) ((#[] : Array S), claim)
  pure (point.toList, claim)

/-- `sumcheck(claim, count, equalities)`. -/
def sumcheck (claim : S) (count : Nat) (equalities : List (Option S)) : M (List S × S) :=
  sumcheckDrawn claim count equalities false

/-- `pair_point(z) = (z + β_1 y_1, y_1)`, `y_1 = z² + z`: a pair's coordinates at its challenge. -/
def pairPoint (z : S) : M (S × S) := do
  let y1 ← add (← square z) z
  pure (← add z (← mul (← const cantorBeta1) y1), y1)

/-- `pair_round_poly(degree, claim)`: the stream holds the coefficients of a pair's round polynomial of degree
`4 degree` but `c_3`, which the claim gives: `c_3 = claim + Σ_(e > 3, 3 | e) c_e`. -/
def pairRoundPoly (degree : Nat) (claim : S) : M (List S) := do
  let top := 4 * degree
  let low ← nextScalars 3
  let high ← nextScalars (top - 3)
  let c3 ← (high.zip (List.range high.length)).foldlM (fun c3 (c, k) ↦
    if (k + 4) % 3 = 0 then add c3 c else pure c3) claim
  pure (low ++ [c3] ++ high)

/-- `sumcheck_pairs_drawn(claim, degree, vars, narrow)`: `vars` variables two a round, one challenge a pair, its
two coordinates `pair_point`; an odd last variable an ordinary round. The point, the challenges, the last claim. -/
def sumcheckPairsDrawn (claim : S) (degree vars : Nat) (narrowed : Bool) : M (List S × List S × S) := do
  let (point, challenges, claim) ← (List.range (vars / 2)).foldlM (fun (point, challenges, claim) _ ↦ do
    let message ← pairRoundPoly degree claim
    let z ← if narrowed then sampleNarrow else sample
    let (y0, y1) ← pairPoint z
    pure ((point.push y0).push y1, challenges.push z, ← polyEval message z)) ((#[] : Array S), (#[] : Array S), claim)
  if vars % 2 = 1 then
    let (last, claim) ← sumcheckDrawn claim (degree + 1) [none] narrowed
    pure ((point ++ last.toArray).toList, (challenges ++ last.toArray).toList, claim)
  else
    pure (point.toList, challenges.toList, claim)

end Generic

/-! ## The channel -/

/-- **The channel** (`KeccakChannel`): the stream, the bytes read, the bytes the state has absorbed, the state, and
the values the verifier requires zero (`Checks::Collect`). -/
structure KeccakChannel where
  stream : Array UInt8
  cursor : Nat
  absorbed : Nat
  state : Bytes
  zeros : Array E
  deriving Inhabited

/-- The channel at the seed, nothing read. -/
def KeccakChannel.start (seed : Bytes) (stream : Bytes) : KeccakChannel := ⟨stream.toArray, 0, 0, seed, #[]⟩

/-- The channel's start on the name, the contract's IV and the public input, over `π`. -/
def KeccakChannel.initWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (name iv publicInput stream : Bytes) : m KeccakChannel := do
  pure (KeccakChannel.start (← seedWith π name iv publicInput) stream)

/-- The channel's start over Keccak-f[1600]. -/
def KeccakChannel.init (name iv publicInput stream : Bytes) : KeccakChannel :=
  Id.run (KeccakChannel.initWith (fun s ↦ pure (keccakF1600 s)) name iv publicInput stream)

/-- The next `n` bytes, if there are `n`. -/
def KeccakChannel.take (c : KeccakChannel) (n : Nat) : Option (Bytes × KeccakChannel) :=
  if c.cursor + n ≤ c.stream.size then
    some ((c.stream.extract c.cursor (c.cursor + n)).toList, { c with cursor := c.cursor + n })
  else none

/-- `next_scalar`. -/
def KeccakChannel.read (c : KeccakChannel) : Option (E × KeccakChannel) :=
  (c.take 24).map fun (b, c) ↦ (scalarOfBytes b, c)

/-- `next_root`: the root's two scalars. -/
def KeccakChannel.readRoot (c : KeccakChannel) : Option ((E × E) × KeccakChannel) := do
  let (head, c) ← c.take 16
  let (tail, c) ← c.read
  pure ((rootHeadOfBytes head, tail), c)

/-- `next_integer(bytes)`: big-endian, in limb `0`. -/
def KeccakChannel.readInteger (c : KeccakChannel) (bytes : Nat) : Option (E × KeccakChannel) :=
  (c.take bytes).map fun (b, c) ↦ (eK (beWord b), c)

/-- What a challenge hashes: the state, then the stream's bytes since the last challenge. -/
def KeccakChannel.absorbing (c : KeccakChannel) : Bytes :=
  c.state ++ (c.stream.extract c.absorbed c.cursor).toList

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `sample`, over `π`. -/
def KeccakChannel.sampleWith (c : KeccakChannel) : m (E × KeccakChannel) := do
  let state ← keccak256BytesWith π c.absorbing
  pure (challengeOf state, { c with absorbed := c.cursor, state })

/-- `sample_wide(count)`, over `π` (`wide_draw`). -/
def KeccakChannel.sampleWideWith (c : KeccakChannel) (count : Nat) : m (List E × KeccakChannel) := do
  let out ← keccak256RateWith π c.absorbing
  pure ((List.range count).map (challengeAt out), { c with absorbed := c.cursor, state := out.take 32 })

end With

/-- `sample_wide(count)` over Keccak-f[1600]. -/
def KeccakChannel.sampleWide (c : KeccakChannel) (count : Nat) : List E × KeccakChannel :=
  Id.run (c.sampleWideWith (fun s ↦ pure (keccakF1600 s)) count)

/-- **The verifier's monad on `E`**: the permutation, the errors before the checks, the channel (kept on an
error). -/
abbrev ChannelM (m : Type → Type) := ReaderT (KeccakState → m KeccakState) (ExceptT Error (StateT KeccakChannel m))

/-- A read of the channel, `StreamExhausted` past its end. -/
def ChannelM.read {m : Type → Type} [Monad m] {α : Type} (f : KeccakChannel → Option (α × KeccakChannel)) :
    ChannelM m α := do
  match f (← get) with
  | some (x, c) => set c; pure x
  | none => throw .streamExhausted

/-- **`E` with the Keccak-256 chain** (`impl Scalar for E`, `impl Channel<E> for KeccakChannel`). -/
instance {m : Type → Type} [Monad m] : Channel E (ChannelM m) where
  const x := pure x
  add a b := pure (a + b)
  mul a b := pure (a * b)
  bits x shift width := pure (eBits x shift width)
  ringWeight point onePlusR map := pure (Tower.ringWeightE point onePlusR map)
  same a b := a == b
  nextScalar := ChannelM.read KeccakChannel.read
  nextRoot := ChannelM.read KeccakChannel.readRoot
  nextInteger bytes := ChannelM.read (·.readInteger bytes)
  sample := do
    let c ← get
    let (x, c) ← (c.sampleWith (← read) : m _)
    set c
    pure x
  sampleNarrow := do
    let c ← get
    let (x, c) ← (c.sampleWith (← read) : m _)
    set c
    pure (narrow x)
  sampleWide count := do
    let c ← get
    let (xs, c) ← (c.sampleWideWith (← read) count : m _)
    set c
    pure xs
  requireZero x := modify fun c ↦ { c with zeros := c.zeros.push x }
  reject e := throw e

end Spec.Pi1

end
