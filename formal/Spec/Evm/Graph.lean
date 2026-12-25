module

public import Spec.Frame.Frame

/-!
# Recorded verifier graphs

The language the PIOP contracts are compiled from, and the language of π1's recorded verifier, which π2's circuit
compiles: a straight-line graph of operations on 256-bit EVM words, transcript steps (membership's SHAKE256-320,
leanVM's Keccak-256) and calldata reads, with the values it requires zero and nonzero, and the PCS claims whose
`pcs_statement` the contract returns.

The nodes are the union of the two recorders' (`crates/membership/evm/src/record.rs`'s `Node`, for membership;
`crates/leanvm/statement/src/evm/record.rs`'s `Node`, for π1 and π2), each as the code the generator gives it
(`crates/membership/evm/src/codegen.rs`, `crates/leanvm/statement/src/evm/codegen.rs`, their `Dag::code`), with
calldata offsets made absolute:

* `Const` (both): `const`;
* `Statement(k)` (both), 8 bytes at `msg + 8 k`: `calldata (msg + 8 k) 8`;
* membership's `Root(2 j)`, `Root(2 j + 1)` (root `j`'s first 16 bytes, its last 24) and `Input(i)` (24 bytes at
  `SCALARS + 24 i`), leanVM's `Input { offset, len }` (`len` bytes at the stream's `offset`): `calldata offset len`;
* `Add`, `Mul` (both), membership's `Frobenius`: `add`, `mul`, `frob`;
* `Seed` (both, SHAKE256-320 of the name, then the circuit's commitment or the IV, then the bytes before the stream):
  `shakeSeed` (`Graph.seedPrefix`, `Graph.seedLen`);
* membership's `Hash(state, scalars, n)` (SHAKE256-320 of the state's 40 bytes and `n` scalars' words):
  `shakeAbsorb`; leanVM's `Hash(state, from, to)` (SHAKE256-320 of the state's 40 bytes and a run of the stream):
  `hash`;
* `Low` (both), leanVM's `Wide`, `Bits`, `RingWeight`: `low`, `wide`, `bits`, `ringWeight`.

The outputs are `codegen::Word`s (membership's `Calldata` and `Index`, leanVM's `Stream` and `Const`), and the claims
`evm_link::LeanClaim`s of them (`crates/evm_link/src/lib.rs`). `Spec.Evm.run` gives a graph its meaning.
-/

@[expose] public section

namespace Spec.Evm

open Spec.Field

/-- **A node** of a recorded graph; operands are indices of earlier nodes. Its value is a 256-bit EVM word (an
element `c0 + c1 y + c2 y²` of `E` is the word `c0 + 2^64 c1 + 2^128 c2`, `ofE`), or for a hash the Keccak state
whose digest gives the word: Keccak-256's first 32 bytes, SHAKE256-320's bytes `8 .. 40`. -/
inductive Node where
  /-- A constant of `E` (`PUSH`). -/
  | const (x : E)
  /-- The big-endian number of the `len ≤ 32` bytes at byte `offset` of the calldata (`CALLDATALOAD`, shifted or
  masked). -/
  | calldata (offset len : Nat)
  /-- `a + b` in `E`: the words' `XOR`. -/
  | add (a b : Nat)
  /-- `a · b` in `E`: `FIELD_MUL`, the product of the words' low 192 bits. -/
  | mul (a b : Nat)
  /-- `a^(2^64)`: `(c0, c1, c2) ↦ (c0, c2, c1 + c2)` by shifts and masks (membership's `Frobenius`). -/
  | frob (a : Nat)
  /-- The Keccak-256 transcript's seed: Keccak-256 of `Graph.seedPrefix` and the calldata's first `Graph.seedLen`
  bytes (no recorder writes it: both chains are SHAKE256-320). -/
  | seed
  /-- The SHAKE256-320 transcript's step (leanVM's `Hash`): SHAKE256 of the state `state`'s 40 bytes and of the
  calldata's bytes `from .. to`. -/
  | hash (state «from» to : Nat)
  /-- The Keccak-256 transcript's step on scalars: Keccak-256 of the state `state`'s word and of the scalars' words,
  in order (no recorder writes it since membership's chain is SHAKE256-320). -/
  | absorb (state : Nat) (scalars : List Nat)
  /-- The SHAKE256-320 transcript's seed (both chains'): SHAKE256 of `Graph.seedPrefix` and the calldata's first
  `Graph.seedLen` bytes, in the sponge buffer the contract keeps (`evm_link::sponge`). -/
  | shakeSeed
  /-- The SHAKE256-320 transcript's step (membership's `Hash`): SHAKE256 of the state `state`'s 40 bytes and of the
  scalars' words, in order. -/
  | shakeAbsorb (state : Nat) (scalars : List Nat)
  /-- A state's low 192 bits: a challenge. -/
  | low (h : Nat)
  /-- Challenge `k` (`1 ≤ k < 5`) of the wide draw whose hash is the node `h`: the sponge's rate bytes
  `16 + 24 k .. 40 + 24 k` after its last permutation, big-endian (π1-rec4's; no EVM code computes it). -/
  | wide (h k : Nat)
  /-- `(v >> shift) mod 2^width` of the word `v` (no mask when `width ≥ 64`). -/
  | bits (v shift width : Nat)
  /-- The ring switch's weight at a point (`ring_tower::weight_at`, `evm::kernel`'s code): kernel `kernel` of
  `Graph.kernels`, the point's `n` coordinates, `1 + r`'s `n`, then the map's six. -/
  | ringWeight (kernel n : Nat)
  deriving Inhabited, DecidableEq

/-- The nodes a node reads (a ring-weight node's are its kernel's). -/
def Node.operands (kernels : Array (List Nat)) : Node → List Nat
  | .add a b | .mul a b => [a, b]
  | .frob a | .low a | .wide a _ | .bits a _ _ | .hash a _ _ => [a]
  | .absorb s scalars | .shakeAbsorb s scalars => s :: scalars
  | .ringWeight k _ => kernels.getD k []
  | _ => []

/-- **A word** the contract writes: a node's value, a constant, the 32 bytes of the calldata at an offset. -/
inductive Word where
  | node (i : Nat)
  | const (w : Nat)
  | calldata (offset : Nat)
  deriving Inhabited, DecidableEq

/-- **A leanPCS claim's fields** as words (`evm_link::LeanClaim`): the root's first 32 bytes, a word whose top 8 bytes
are the root's last 8, the out-of-domain answer, the point's coordinates and the value (elements: the words' low 24
bytes). -/
structure Claim where
  rootHead : Word
  rootTail : Word
  ood : Word
  point : List Word
  value : Word
  deriving Inhabited, DecidableEq

/-- **A recorded graph** with how its contract is entered and seeded and what it returns: its nodes in creation order,
the ring-weight kernels' operands, the values required zero and then nonzero; the statement's `given` claim hashes
(calldata offset, count: 40 bytes each, which the contract copies unchecked) and its `claims`; the seed's constant
prefix (the transcript's name, then the circuit's commitment or the program's IV) and how many calldata bytes it then
hashes; the resolved claim's key and message lengths `k`, `m`; the calldata's length. -/
structure Graph where
  nodes : Array Node
  kernels : Array (List Nat)
  zero : List Nat
  nonzero : List Nat
  given : Nat × Nat
  claims : List Claim
  seedPrefix : Bytes
  seedLen : Nat
  keyLen : Nat
  msgLen : Nat
  inputLen : Nat
  deriving Inhabited

/-- **A well-formed graph**: every node reads only nodes before it, and every check and claim word names a node. The
recorders write only such graphs. -/
def Graph.WellFormed (g : Graph) : Prop :=
  (∀ i (h : i < g.nodes.size), ∀ a ∈ (g.nodes[i]).operands g.kernels, a < i) ∧
  (∀ a ∈ g.zero ++ g.nonzero, a < g.nodes.size) ∧
  (∀ c ∈ g.claims, ∀ id, Word.node id ∈ c.rootHead :: c.rootTail :: c.ood :: c.value :: c.point →
    id < g.nodes.size)

end Spec.Evm

end
