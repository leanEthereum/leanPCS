module

public import Spec.Frame.Frame

/-!
# Recorded verifier graphs

The language the PIOP contracts are generated from (`crates/evm_link`, `crates/membership/evm/src/record.rs`,
`crates/leanvm/statement`'s recorder): a straight-line graph of field operations, Keccak-256 transcript steps and
calldata reads, with the values it requires zero or nonzero and the words of the claims it returns.

Port in progress (WP0 froze the names): what is marked `STUB(WP-…)` is a placeholder, an `opaque`
constant or a placeholder body, which the named work package replaces by the transcription of the Rust,
keeping the name. The signatures are WP0's best reading of the Rust; the package that fills a stub may refine
its signature, and says so.
-/

@[expose] public section

namespace Spec.Evm

open LeanVM.Parameters

/-- **A node** of a recorded graph; operands are indices of earlier nodes. STUB(WP-S1): the constructors are the old
graphs' (`legacy/RecGraph/RecGraph/Node.lean`, `legacy/Implementation/Node.lean`), to be aligned with the deployed
recorders. -/
inductive Node where
  /-- A constant of `E`. -/
  | const (x : E)
  /-- The scalar of `len` bytes, big-endian, at byte `offset` of the calldata. -/
  | calldata (offset len : Nat)
  | add (a b : Nat)
  | mul (a b : Nat)
  /-- `a⁻¹` (`0` to `0`). -/
  | inv (a : Nat)
  /-- `a^(2^64)`. -/
  | frob (a : Nat)
  /-- The transcript's seed: the hash of its label. -/
  | seed
  /-- The transcript's step: the hash of the state `state` and of the calldata bytes `from .. to`. -/
  | hash (state «from» to : Nat)
  /-- The low 192 bits of a state: a challenge. -/
  | low (h : Nat)
  /-- Challenge `k` of the wide draw whose hash is the node `h`. -/
  | wide (h k : Nat)
  deriving Inhabited

/-- **A word** the contract writes: a node's value, a constant, a calldata word. -/
inductive Word where
  | node (i : Nat)
  | const (w : Nat)
  | calldata (offset : Nat)
  deriving Inhabited, DecidableEq

/-- **A recorded graph**: its nodes in creation order, the values required zero and then nonzero, the words of the
claims whose `pcs_statement` the contract returns (in order), and the calldata's length. -/
structure Graph where
  nodes : Array Node
  zero : List Nat
  nonzero : List Nat
  claims : List (List Word)
  inputLen : Nat
  deriving Inhabited

end Spec.Evm

end
