module

public import Spec.Bytes

/-!
# The Fiat–Shamir chain

`crates/evm_link/src/chain.rs`: the one chain every PIOP of this repository runs (π1's, π2's, membership's).

* **The chain's hash** (`chainRateWith`, `chain_rate`) is SHAKE256's sponge (Keccak-f[1600], rate 136, capacity 512)
  with its own domain byte `chainDomain = 0x02` in place of SHAKE's `0x1F`: the byte XORed right after the message,
  `0x80` in the block's last byte (one byte `0x82` when the message ends one byte short of a block), read as its whole
  rate after the last permutation (`spongeStateWith`, the sponge with any domain byte). A message padded with one
  domain byte is never a message padded with another, so a chain hash and a SHAKE256 hash (leanPCS's trees, claim
  seeds, `h40`) are never the same sponge input.
* The **state** is the rate's first `stateBytes = 40` bytes (`chainStateWith`).
* A **draw** hashes the state and the bytes sent since the last draw: the new state is the rate's first 40 bytes, and
  challenge `k` (`k < count ≤ wideMax = 5`) its bytes `16 + 24k .. 40 + 24k` (`challengeAt`), read big-endian, limb
  `0` the last 8 bytes (`scalarOfBytes`): a plain draw's is the new state's last 24 bytes (`challengeOf`).
* A **seed** or an IV is the state of the hash of its parts concatenated (`chain_seed`).

Every hash goes through the permutation `π` (`…With π`, in any monad): Keccak-f[1600] deployed, the random
permutation in the model.
-/

@[expose] public section

namespace Spec.Chain

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)

/-! ## Scalars as bytes -/

/-- A big-endian 64-bit word of at most 8 bytes. -/
def beWord (bytes : Bytes) : UInt64 := bytes.foldl (fun acc b ↦ (acc <<< 8) ||| b.toUInt64) 0

/-- The 8 big-endian bytes of a word. -/
def wordBe (w : UInt64) : Bytes := (List.range 8).reverse.map fun k ↦ (w >>> (8 * k).toUInt64).toUInt8

/-- `scalar_bytes(x)`: 24 bytes, big-endian, `c2` first. -/
def scalarBytes (x : E) : Bytes := wordBe x.c2.lane ++ wordBe x.c1.lane ++ wordBe x.c0.lane

/-- `E::new(c0, c1, c2)`. -/
def eNew (c0 c1 c2 : UInt64) : E := ⟨K.ofLane c0, K.ofLane c1, K.ofLane c2⟩

/-- A scalar from its 24 bytes (`next_scalar`): limb `0` the last 8, big-endian. -/
def scalarOfBytes (b : Bytes) : E :=
  eNew (beWord ((b.drop 16).take 8)) (beWord ((b.drop 8).take 8)) (beWord (b.take 8))

/-! ## The chain's hash -/

/-- `CHAIN_DOMAIN`: the chain's domain byte, in place of SHAKE256's `0x1F`. -/
def chainDomain : UInt8 := 0x02

/-- `STATE_BYTES`: the chain's state, the rate's first 40 bytes. -/
abbrev stateBytes : Nat := 40

/-- `WIDE_MAX`: the most challenges one draw gives. -/
def wideMax : Nat := 5

/-- `challenge_of(state)`: the state's last 24 bytes, limb `0` the last 8, big-endian. -/
def challengeOf (state : Bytes) : E := scalarOfBytes ((state.drop (stateBytes - 24)).take 24)

/-- `challenge_bytes(out, k)`, read as a scalar: the rate's bytes `16 + 24k .. 40 + 24k`. -/
def challengeAt (out : Bytes) (k : Nat) : E := scalarOfBytes ((out.drop (stateBytes - 24 + 24 * k)).take 24)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The last block of the sponge with the domain byte `domain`: the remaining `0` to `135` bytes, `domain` after them,
zeros, and `padLast` XORed into the block's last byte. -/
def spongePadBlock (domain : UInt8) (remainingBytes : Bytes) : Bytes :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ domain)).modify (rate - 1) (· ^^^ padLast)

/-- Absorb `data` into `state` with `π`: `wholeBlockCount` whole blocks of `136` bytes, then the padded last block
(`spongePadBlock domain`), which holds the remaining `0` to `135` bytes. -/
def spongeAbsorbWith (domain : UInt8) : (wholeBlockCount : Nat) → KeccakState → Bytes → m KeccakState
  | 0, state, data => absorbBlockWith π state (spongePadBlock domain data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    spongeAbsorbWith domain wholeBlockCount state (data.drop rate)

/-- **The sponge with the domain byte `domain`**, over `π`: its state after the last block of `data`. At `0x1F` it is
SHAKE256's (`Spec.LeanPcs.shakeAbsorbWith`), at `chainDomain` the chain's. -/
def spongeStateWith (domain : UInt8) (data : Bytes) : m KeccakState :=
  spongeAbsorbWith π domain (data.length / rate) (Vector.replicate 25 0) data

/-- **The chain's hash** (`chain_rate(data)`), over `π`: the sponge with `chainDomain` on `data`, its whole rate after
the last permutation. -/
def chainRateWith (data : Bytes) : m Bytes := rateBytes <$> spongeStateWith π chainDomain data

/-- **The chain's state of a message** (`chain_seed`), over `π`: the hash's first `stateBytes` bytes. -/
def chainStateWith (data : Bytes) : m Bytes := (·.take stateBytes) <$> chainRateWith π data

end With

end Spec.Chain

end
