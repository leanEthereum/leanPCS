module

public import Spec.Pi1.Verifier
public import Spec.Frame.Oracle

/-!
# π1-rec4: the setup and the honest prover

`crates/leanvm/univariate/src/prover/setup.rs` (`f_stack`), `prover/columns.rs` (`setup_polys`) and
`prover/prove.rs`: the setup commitment `F`'s shape and words (the bytecode's sixteen tuple slots interleaved, the
memory's addresses), a proof (its stream, its three claims with their openings), when a witness fits a shape, and
the honest prover. The games of `Security.Pi1` and `Security.Recursion` run them over permutations.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters LeanVM.Semantics

/-- **The setup commitment's shape** at a shape (`f_stack`): the stack of `setup_columns`, at leanPCS's rate. -/
def setupShape (shape : Shape) : LeanPcs.Shape := ⟨(StackLayout.new (setupColumns shape)).vars, Frame.logInvRate⟩

/-- **The setup's committed words** at a shape (`f_stack` of `setup_polys`): word `slot + 16 k` the `k`-th
novel-basis coefficient of the bytecode's tuple slot `slot` (`Program.tuples`), then the coefficients of the memory's
addresses `g^i`, each column interpolated on the Cantor domain (`Column::from_values`), in the stack's blocks.
STUB(WP-π1c): the interpolation (`Column::from_values`) is the honest prover's, not yet transcribed. -/
opaque setupWords (program : KeccakVm.Program) (shape : Shape) : Vector K (2 ^ (setupShape shape).n) :=
  Vector.replicate _ 0

/-- **A π1 proof**: the stream, and each of its three claims' bytes with the claim's opening. -/
structure Proof where
  stream : Bytes
  openings : List (Bytes × Bytes)
  deriving Inhabited

/-- The six opcodes in table order (`OP_XOR … OP_SHA3`). -/
def opcodes : List KeccakVm.Opcode := [.xor, .mulNative, .setConstant, .deref, .jump, .sha3]

/-- **The witness fits the shape and the program**: the program has `2^logBytecode` instructions, the memory
`2^logMemory` words, and each table's executed rows round up to the shape's height (`Shape::heights`), so that the
prover's tables are the ones the verifier of the shape reads. -/
def Fits (shape : Shape) (program : KeccakVm.Program) (witness : KeccakVm.Witness) : Bool :=
  program.logSize == shape.logBytecode && witness.logMemory == shape.logMemory &&
    opcodes.length == shape.heights.length &&
    (opcodes.zip shape.heights).all fun (op, h) ↦ log2Ceil (witness.count program op) == h

/-- **π1-rec4's honest prover**, its Fiat–Shamir over `fs`, its commitments and openings (the setup's included) over
`pcs`, at a shape and the program's IV: the stream and the three claims with their openings, or `none`
(`prover::prove` at `KECCAK_REC4`). STUB(WP-π1c): a placeholder that proves nothing; the transcription of
`crates/leanvm/univariate/src/prover/` (the tables, the heap, Flock's prover, the quotients, leanPCS's commitments and
openings by `Spec.Schemes.LeanPcsProver`) is WP-π1c's. -/
def proveWith {m : Type → Type} [Monad m] (_fs _pcs : KeccakState → m KeccakState) (_shape : Shape)
    (_programIv : Bytes) (_program : KeccakVm.Program) (_publicInput : Bytes) (_witness : KeccakVm.Witness) :
    m (Option Proof) :=
  pure none

end Spec.Pi1

end
