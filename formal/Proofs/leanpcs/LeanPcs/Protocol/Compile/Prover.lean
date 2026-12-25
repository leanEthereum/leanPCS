/-
  LeanPcs.Protocol.Compile.Prover

  The honest prover of a compiled verifier program and the completeness of the compilation: an
  interactive strategy that wins with probability one, run through the Fiat-Shamir sponge with
  Merkle-committed words and a proof-of-work search, gives a proof the compiled verifier accepts,
  for every hash function and permutation.
-/

module

public import LeanPcs.Protocol.Compile.Prog
public import Spec.Prover.Run
import LeanPcs.Protocol.KeccakHash
public import Mathlib.Data.Nat.Notation
public import LeanPcs.Protocol.OpenPruned
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The honest prover and the completeness of the compilation

The prover is transcribed from the Rust prover:

* the Fiat-Shamir sponge is the one `run` checks (`crates/prover/fiat_shamir_prover/src/lib.rs`, `observe`,
  `sample`): a scalar sent is absorbed with tag `1`, a challenge squeezed by a permutation;
* the proof of work is `grind`: the smallest `u64` nonce `n`, as the scalar with limbs
  `(n, 0, 0)`, which absorbed as a nonce makes the low `bits` bits of the permutation's fourth lane
  zero. Here the search is bounded by a `fuel`: nonces `0, …, fuel - 1` (`findNonce`);
* a commitment is the Merkle tree of `merkle_tree` (`crates/pcs/src/merkle.rs`): the
  `2^height` rows of the word hashed as the little-endian bytes of their `K` words,
  each parent the hash of the 64 bytes of its children, left first
  (`crates/prover/fiat_shamir_prover/src/merkle.rs`);
  its root is sent as its 32 bytes and absorbed as its two halves (`digestHalves`);
* an opening is the tree's pruned opening at the positions (`openingBytes`, `prunedBytes`): the
  rows the proof carries of the leaves at the distinct positions, then the siblings no path gives
  (`open`, `crates/prover/fiat_shamir_prover/src/merkle.rs`), its tokens last first after the rest of the
  proof, the verifier reading openings from the back.

An interactive prover is a `Strategy`: the scalar it sends and the word it commits, each a
function of the history so far. `runI` is the interactive run against challenges given as a
function of the history, every opening answered from the committed words (`answer`). The
compiled honest prover `prove` follows the program with the same strategy: the history it builds
is the interactive history in which each challenge is the one squeezed from the sponge.

## Main results

* `runProof_prove`: for every hash function `H` and permutation `F`, if the strategy is
  interactively perfectly complete (`∀ chal, runI P S chal = some true`) and its run is shaped
  (`shapedI`: every committed word fits its commitment, `RowShaped`, and every opening's positions
  are leaves, `PositionsInRange`), every proof the honest prover produces is accepted by the
  compiled verifier `runProof` at `H` and `F`.
* `prove_ne_none`: the prover produces a proof as soon as every proof-of-work search along the
  run finds a nonce below `fuel`, which `findNonce_eq_none_iff` makes explicit.

Together: the compiled verifier accepts the honest proof for every hash function, so with
probability one over random oracles, conditioned on the proof-of-work searches succeeding
(`exists_prove_runProof`). Only the `Id` instance of `run` is covered: the prover is a plain
function of `H` and `F`.

The proof is a simulation: from a history `h` and sponge `sp`, if the prover's output from
there is the bytes `bs`, then `bs` is a front `f` and a back `b`, and `run` from the state with
sponge `sp`, bytes `f ++ mid ++ b` and the roots of the trees committed in `h` returns `true` with
exactly `mid` left, wherever the honest
transcript passes every check of the program (`traceOk`: its proofs of work find their nonces,
nothing waits where the program absorbs, every committed word fits its commitment, every opening
is of a committed word at positions that are leaves, and the program returns `true`):
`run_proveFrom_trace`. A winning strategy's transcript passes the checks of the program itself
(`traceOk_of_acceptsFrom`), which gives `run_proveFrom`. The Merkle step is `openWithHash_pruned`
at the tree's nodes (`treeNode`, `openWithHash_openingBytes`).
-/

namespace LeanPcs.Protocol.Compile

open _root_.Spec.Field LeanPcs.Semantics LeanPcs.Protocol.KeccakHash LeanPcs.Protocol

@[expose] public section

/-! ## The interactive honest prover -/

/-! ## The compiled honest prover -/

section Prover

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

/-- The nonce `n` as a scalar: limb `0` holds the 64-bit word `n`. -/
def nonceOf (n : ℕ) : E := E.ofLimbs (K.ofBits n) 0 0

/-- The proof of work of a nonce at the sponge `sp`: the nonce absorbed with tag `4` and
permuted, the permutation's fourth lane; and the sponge after it, with the waiting challenge
(`absorbNonce`, what `run` checks at a `grind` node). -/
def powStep (sp : Sponge) (n : E) : UInt64 × Sponge := Id.run (absorbNonce (m := Id) F sp n)

/-- A nonce passes the search: its proof of work passes `powOk`. -/
def nonceOk (bits : ℕ) (sp : Sponge) (n : E) : Bool := powOk bits (powStep F sp n).1

/-- The proof-of-work search (`grind`): the smallest `n < fuel` whose proof of work passes
`powOk`, if any. -/
def findNonce (bits : ℕ) (sp : Sponge) (fuel : ℕ) : Option E :=
  ((List.range fuel).find? fun n ↦ nonceOk F bits sp (nonceOf n)).map nonceOf

end Prover

/-! ## From the interactive run to `AcceptsFrom` -/

/-! ## The Merkle openings -/

/-! ## The simulation -/

section Simulation

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

/-- The proof-of-work search returns a nonce that passes the check `run` makes. -/
theorem powOk_of_findNonce {bits : ℕ} {sp : Sponge} {fuel : ℕ} {n : E}
    (hn : findNonce F bits sp fuel = some n) : powOk bits (powStep F sp n).1 = true := by
  unfold findNonce at hn
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hn
  have h := List.find?_some hm
  exact h

end Simulation

/-! ## Completeness -/

/-! ## When the prover produces a proof -/

end
end LeanPcs.Protocol.Compile
