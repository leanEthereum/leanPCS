module

public import Spec.Frame.Oracle
public import Spec.Pi1.Verifier
public import Spec.Pi1.Record
public import Spec.KeccakVm.Holds

/-!
# π1-rec4 over permutations

π1-rec4's verifier and honest prover over permutations in any monad, for the games of `Security.Pi1` and
`Security.Recursion`. The verifier's Fiat–Shamir runs over `fs`; the prover's Fiat–Shamir over `fs`, its leanPCS
commitments and openings over `pcs`. Alone, π1 is run with both the random permutation; inside the recursion π2's
circuit computes π1's Fiat–Shamir with Keccak-f[1600] itself, so there `fs` is `Frame.keccakPermutation` while the
block opens π1's claims over the random permutation.

STUB(WP-S3), added by WP-Sec: the Spec package of π1 gives these names their bodies; the signatures are what the games
need.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters LeanVM.Semantics

/-- A program's IV, which the contract's IV binds (leanVM's program IV). STUB(WP-S3) -/
opaque programIv (program : KeccakVm.Program) : Bytes

/-- The setup commitment's shape at a shape (`setup_layout`). STUB(WP-S3) -/
opaque setupShape (shape : Shape) : LeanPcs.Shape := ⟨0, Frame.logInvRate⟩

/-- The setup's committed words: the bytecode's tuples and the memory's addresses (`setup_stack`). STUB(WP-S3) -/
opaque setupWords (program : KeccakVm.Program) (shape : Shape) : Vector K (2 ^ (setupShape shape).n) :=
  Vector.replicate _ 0

/-- **A π1 proof**: the stream, and each of its three claims' bytes with the claim's opening. -/
structure Proof where
  stream : Bytes
  openings : List (Bytes × Bytes)
  deriving Inhabited

/-- The witness fits the shape and the program: the prover's tables have the shape's heights. STUB(WP-S3) -/
opaque Fits (shape : Shape) (program : KeccakVm.Program) (witness : KeccakVm.Witness) : Bool

/-- The calldata of π1's recorded graph (`Data.graph`, `record`) on a public input and a stream. STUB(WP-S3) -/
opaque graphInput (publicInput stream : Bytes) : Bytes

/-- **π1-rec4's verifier with its Fiat–Shamir over `fs`**, at a shape, a program IV and the setup commitment: the
contract's IV (`contract_iv`), the reduction (`reduceWithK4`) of the stream for the public input, and its three claims'
bytes (`contract::expected_claims`), or `none`. STUB(WP-S3) -/
opaque verifyWith {m : Type → Type} [Monad m] (fs : KeccakState → m KeccakState) (shape : Shape) (programIv : Bytes)
    (setup : LeanPcs.Commitment) (publicInput stream : Bytes) : m (Option (List Bytes)) := pure none

/-- **π1-rec4's honest prover**, its Fiat–Shamir over `fs`, its commitments and openings (the setup's included) over
`pcs`: the stream and the three claims with their openings, or `none` (`prover::prove` at `KECCAK_REC4`).
STUB(WP-S3) -/
opaque proveWith {m : Type → Type} [Monad m] (fs pcs : KeccakState → m KeccakState) (shape : Shape)
    (program : KeccakVm.Program) (publicInput : Bytes) (witness : KeccakVm.Witness) : m (Option Proof) := pure none

end Spec.Pi1

end
