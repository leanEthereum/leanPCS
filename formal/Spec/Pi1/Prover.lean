module

public import Spec.Pi1.Verifier
public import Spec.Frame.Oracle
public import Spec.Membership.Domain

/-!
# π1-rec4: the setup and the honest prover

`crates/leanvm/univariate/src/prover/setup.rs` (`f_stack`), `prover/columns.rs` (`setup_polys`,
`Column::from_values`), `prover/stack.rs` (`Stack::filled`), `crates/membership/quotient/src/{ntt,domain}.rs`
(`coefficients_from`, `subset_sums_from`: the additive transform to novel coefficients, then to basis-`B` ones) and
`prover/prove.rs`: the setup commitment `F`'s shape and words (the bytecode's sixteen tuple slots interleaved, the
memory's addresses, in basis `B`), a proof (its stream, its three claims with their openings), when a witness fits a
shape, and the honest prover. The games of `Security.Pi1` and `Security.Recursion` run them over permutations.
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters LeanVM.Semantics

/-- **The setup commitment's shape** at a shape (`f_stack`): the stack of `setup_columns`, at leanPCS's rate. -/
def setupShape (shape : Shape) : LeanPcs.Shape := ⟨(StackLayout.new (setupColumns shape)).vars, Frame.logInvRate⟩

/-! ## A column's coefficients (`Column::from_values`) -/

/-- **Values to novel coefficients** (`Column::from_values`: `quotient::ntt::coefficients_from(values, novel, 0)`, the
additive transform `domain::coefficients` at offset `0`, `Spec.Membership.coefficients`) of a column of `2^m` values at
`ω_0 … ω_(2^m − 1)`. -/
def novelCoefficients (m : Nat) (values : Array K) : Array K := Spec.Membership.coefficients m 0 values

/-- **Novel to `B` coefficients** (`subset_sums_from`: `b_k = Σ_(j ⊆ k) a_j`), one variable `l` at a time. -/
def subsetSums (m : Nat) (d : Array K) : Array K :=
  (List.range m).foldl (fun a l ↦ Array.ofFn (n := a.size) fun k ↦
    if k.val.testBit l then a.getD k.val 0 + a.getD (k.val - 2 ^ l) 0 else a.getD k.val 0) d

/-- **A column's `B` coefficients** (`Column::from_values(values).b`) of `2^m` values. -/
def bCoefficients (m : Nat) (values : Array K) : Array K := subsetSums m (novelCoefficients m values)

/-! ## The setup's words (`setup.rs`, `columns.rs`) -/

/-- `SEP_BYTECODE`'s `K` limb (`layout.rs`: `E::new(4, 0, 0)`, `g²`). -/
def sepBytecode : K := K.ofLane 4

/-- **Slot `s` of instruction `i`'s bytecode tuple** (`setup_polys`): `SEP_BYTECODE`, the pc `g^i`, a zero (the count
is the prover's), then the stacked bytecode's slots `3 … 15` (`Program.tuples`: the instruction's entry at slots
`3 … 10`, zeros after); zero past the program. -/
def tupleSlot (program : KeccakVm.Program) (s i : Nat) : K :=
  if s = 0 then sepBytecode
  else if s = 1 then KeccakVm.gk i
  else if s = 2 then 0
  else (program.tuples.getD i #[]).getD s 0

/-- **The setup's committed words** at a shape (`f_stack` of `setup_polys`, `Stack::filled`): the bytecode's sixteen
tuple slots' `B` coefficients interleaved (word `slot + 16 k` the `k`-th coefficient of slot `slot`, over the shape's
`2^logBytecode` instructions) at the `bytecodeTuple` block, the `B` coefficients of the memory's addresses `g^i`
(`2^logMemory` of them) at the `address` block, zero elsewhere. -/
def setupWords (program : KeccakVm.Program) (shape : Shape) : Vector K (2 ^ (setupShape shape).n) :=
  let layout := StackLayout.new (setupColumns shape)
  let n := 2 ^ shape.logBytecode
  let slots : Array (Array K) := Array.ofFn (n := 16) fun s ↦
    bCoefficients shape.logBytecode (Array.ofFn (n := n) fun i ↦ tupleSlot program s.val i.val)
  let addresses := bCoefficients shape.logMemory (Array.ofFn (n := 2 ^ shape.logMemory) fun i ↦ KeccakVm.gk i.val)
  let (_, tupleVars, tupleOffset) := (layout.limbs .bytecodeTuple).headD (0, 0, 0)
  let (_, addressVars, addressOffset) := (layout.limbs .address).headD (0, 0, 0)
  Vector.ofFn fun w ↦
    let w := w.val
    if tupleOffset ≤ w ∧ w < tupleOffset + 2 ^ tupleVars then
      let j := w - tupleOffset
      (slots.getD (j % 16) #[]).getD (j / 16) 0
    else if addressOffset ≤ w ∧ w < addressOffset + 2 ^ addressVars then
      addresses.getD (w - addressOffset) 0
    else 0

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
