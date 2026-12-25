/-
  LeanPcs.Protocol.WithHash

  The nonce search over a given number of nonces, the oracle calls of the random-oracle steps, and
  the random-permutation model's oracles over them.
-/

module

public import LeanPcs.Common.FieldLaws
public import Spec.Verifier.Lib
public import LeanPcs.Protocol.HashKit
public import Security.Probability
public import LeanPcs.Protocol.ExperimentVcv

/-!
# A hash of their own

The statement hashes with `keccak256With F`, the sponge over the permutation `F`. Here the nonce
search (`findNonceBelow`) takes the number of nonces it tries, the form the proofs reason in;
Keccak-256 and Keccak-f[1600] are two oracle calls (`KeccakCalls`; `HashCalls` at any digest width,
with `callPermutation`) that the model answers (`keccakCallsOverRandomPermutation`: Keccak-256 the
sponge over the lazily sampled permutation, Keccak-f[1600] the permutation), with the adversary's
transcript of permutation queries (`PermutationTranscript`). The random-oracle steps of the proofs
replace the answers to the two calls.
-/

@[expose] public section

namespace LeanPcs.WhirProver

open Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
  LeanPcs.Protocol.Compile
open LeanPcs.Protocol.Verifier

section Run

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- The proof-of-work search over the nonces below `fuel`. -/
def findNonceBelow (bits : ℕ) (sp : Sponge) (fuel : ℕ) : m (Option E) :=
  searchM F bits sp 0 fuel

end Run

end LeanPcs.WhirProver

namespace LeanPcs

open Spec.Field LeanPcs.Semantics LeanPcs.Arithmetization LeanPcs.Protocol
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.Protocol.KeccakHash
open OracleComp OracleSpec
open Common (permutationOracleSpec PermutationEdges)
open scoped ENNReal

/-! ### The verifier with a hash, and the oracle calls -/

/-! ### The oracle calls -/

/-- The verifier's and the honest prover's calls: Keccak-256, a function from byte strings to
digests (queries `.inl x`), and Keccak-f[1600], a function from states to states (queries
`.inr s`). What answers them is the model's (`keccakCallsOverRandomPermutation`, below: the sponge
over a random permutation, and the permutation). -/
abbrev KeccakCalls : OracleSpec (Bytes ⊕ KeccakState) :=
  (Bytes →ₒ Digest256) + (KeccakState →ₒ KeccakState)

/-- A call to the hash. -/
def callKeccak256 (x : Bytes) : OracleComp KeccakCalls Digest256 := liftM (KeccakCalls.query (.inl x))

/-- A call to the permutation. -/
def callKeccakF1600 (s : KeccakState) : OracleComp KeccakCalls KeccakState :=
  liftM (KeccakCalls.query (.inr s))

/-- The calls of a verifier whose hash has digests of `dw` words: the hash, a function from byte
strings to digests (queries `.inl x`), and Keccak-f[1600] (queries `.inr s`). `KeccakCalls` at
`dw = 4`. -/
abbrev HashCalls (dw : ℕ) : OracleSpec (Bytes ⊕ KeccakState) :=
  (Bytes →ₒ Digest dw) + (KeccakState →ₒ KeccakState)

/-- A call to the permutation, beside a hash of digests of `dw` words. -/
def callPermutation {dw : ℕ} (s : KeccakState) : OracleComp (HashCalls dw) KeccakState :=
  liftM ((HashCalls dw).query (.inr s))

/-- A call to the hash on a message, at a hash kit: the query at the message followed by the kit's
suffix. -/
def _root_.LeanPcs.Protocol.Compile.HashKit.callHash {dw : ℕ} (kit : HashKit dw) (x : Bytes) :
    OracleComp (HashCalls dw) (Digest dw) :=
  liftM ((HashCalls dw).query (.inl (x ++ kit.tag)))

/-! ### The random permutation -/

/-- `π x`: a forward query to the lazily sampled uniform permutation
(`Common.lazyRandomPermutation`), whose state is the edges `(x, π x)` fixed so far, newest first.
The model's oracle is `permutationOracleSpec KeccakState`: `π` and `π⁻¹` on Keccak states, a query
`.forward x` or `.inverse y`. -/
noncomputable def lazyPermutationForward (x : KeccakState) :
    StateT (PermutationEdges KeccakState) ProbComp KeccakState :=
  Common.lazyRandomPermutation (.forward x)

/-- **The verifier's calls (`KeccakCalls`) in the random-permutation model**: Keccak-256 is the
sponge over the random permutation, Keccak-f[1600] is the random permutation. -/
noncomputable def keccakCallsOverRandomPermutation :
    QueryImpl KeccakCalls (StateT (PermutationEdges KeccakState) ProbComp)
  | .inl x => keccak256With lazyPermutationForward x
  | .inr s => lazyPermutationForward s

/-! ### The experiment -/

/-- A transcript: queries to `π` and `π⁻¹` with their answers, oldest first. -/
abbrev PermutationTranscript : Type := List (Common.PermutationQuery KeccakState × KeccakState)

/-- The adversary's oracles: a coin is uniform and not recorded; `π` and `π⁻¹` are the lazily
sampled permutation, each query and its answer appended to the transcript. -/
noncomputable def loggedRandomPermutationOracles :
    QueryImpl Common.RandomPermutationOracles
      (StateT (PermutationEdges KeccakState × PermutationTranscript) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr q => StateT.mk fun s ↦
    (fun r ↦ (r.1, (r.2, s.2 ++ [(q, r.1)]))) <$> (Common.lazyRandomPermutation q).run s.1

/-- **The random-permutation experiment of an adversary and a computation**: the adversary
against the lazily sampled permutation from no edge, its queries recorded; then a computation `V`
over the verifier's calls on its output, with Keccak-256 the sponge over the same permutation and
Keccak-f[1600] the permutation. The outputs, and the transcript. -/
noncomputable def RpmVcv.runAdversaryThen {α β : Type}
    (A : OracleComp Common.RandomPermutationOracles α)
    (V : α → OracleComp KeccakCalls β) : ProbComp ((α × β) × PermutationTranscript) := do
  let (z, perms, transcript) ← (simulateQ loggedRandomPermutationOracles A).run ([], [])
  let v ← (simulateQ keccakCallsOverRandomPermutation (V z)).run' perms
  return ((z, v), transcript)

/-! ### Completeness -/

end LeanPcs

end
