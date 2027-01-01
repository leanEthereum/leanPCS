module

public import LeanPCS.Spec.Bytes

/-!
# The Keccak VM: instructions

The Keccak VM (`docs/pi1.md` §1) is leanVM `42422001`'s instruction set (`crates/leanvm_core/src/cpu/
isa.rs` there) with its hash instruction replaced by leanVM `9d50c92a3`'s `SHA3`: one step of that leanVM's cell
sponge over Keccak-f[1600].

Words are elements of `E = K[y]/(y³ + y + 1)`, `K = GF(2^64)`. Addresses are powers of the generator `g` of `K*`:
memory word `i` and bytecode slot `i` both sit at `g^i`. An operand `o` names the word at `fp · o`, written `[o]`.

* `XOR`, `MUL_NATIVE`, `SET_CONSTANT`, `DEREF`, `JUMP`: leanVM `42422001`'s, at opcodes `g^0 … g^4`.
* **`SHA3 m₀ m₁ m₂ m₃ tail cap out`** (opcode `g^5`) reads thirteen cells, `[o_m₀] … [o_m₃]`, `[g^k · o_tail]`
  (`k < 4`), `[g^k · o_cap]` (`k < 5`), holding the 25 lanes of a Keccak state in the order `sha3CellLanes`
  (`hash_flock::CELL_LANES`), and the thirteen cells `[g^k · o_out]` (`k < 13`), which must hold the state's
  `sha3Step`: `Keccak-f[1600](s ⊕ END_BIT · e₁₆)` (`primitives::hash::step`). A read cell is canonical: its `y²` limb
  zero, and the lone lane-16 cell's `y` limb too (`execute.rs`, `NotCanonical`).

The bytecode encoding (`entry`, `encodeSlots`) is the setup table's: sixteen `K` slots an instruction, the bus entry
`(opcode, op₁ … op₇)` at slots `3 … 10`; `SHA3`'s operands in the order of its bytecode flush
(`crates/leanvm/statement/src/layout.rs`, `flushes_sha3`).

The repository's Rust files and `docs/pi1.md` that this text names are those of commit `9c933c59a`.
-/

@[expose] public section

namespace LeanPCS.Spec.KeccakVm

open Spec.Field Spec.Keccak Spec.LeanIsa

/-- `g^i` in `K`. -/
def gk (i : Nat) : K := g ^ i

/-! ## Opcodes and instructions -/

/-- The six instructions, in bus-code order (`tables.rs`: `OP_XOR … OP_JUMP`, then `OP_SHA3 = 5`). -/
inductive Opcode where
  | xor
  | mulNative
  | setConstant
  | deref
  | jump
  | sha3
  deriving DecidableEq, Repr, Inhabited

/-- The opcode's index, `0 … 5`. -/
def Opcode.index : Opcode → Nat
  | .xor => 0
  | .mulNative => 1
  | .setConstant => 2
  | .deref => 3
  | .jump => 4
  | .sha3 => 5

/-- The bus code `g^index`. -/
def Opcode.code (op : Opcode) : K := gk op.index

/-- What a `DEREF` stores: the local word `[o₃]`, the return address, or the frame pointer (`isa.rs`). -/
inductive DerefMode where
  | cell
  | pc
  | fp
  deriving DecidableEq, Repr, Inhabited

/-- **An instruction** of the Keccak VM. -/
inductive Instr where
  /-- `[o_C] = [o_A] + [o_B]`. -/
  | xor (oA oB oC : K)
  /-- `[o_C] = [o_A] · [o_B]`. -/
  | mulNative (oA oB oC : K)
  /-- `[o] = k`. -/
  | setConstant (o : K) (k : E)
  /-- `[o₁]` is in `K`, and the word at `[o₁] · o₂` is the source `mode` selects (`derefSource`). -/
  | deref (o1 o2 o3 : K) (mode : DerefMode)
  /-- `[o_c]`, `[o_d]`, `[o_f]` are in `K`; jump to `([o_d], [o_f])` if `[o_c] ≠ 0`. -/
  | jump (oc od of : K)
  /-- One step of the cell sponge (`Sha3Cells`): read operands `o_m₀ … o_m₃`, `o_tail`, `o_cap`, written `o_out`. -/
  | sha3 (om0 om1 om2 om3 otail ocap oout : K)
  deriving DecidableEq, Inhabited

/-- The opcode of an instruction. -/
def Instr.opcode : Instr → Opcode
  | .xor .. => .xor
  | .mulNative .. => .mulNative
  | .setConstant .. => .setConstant
  | .deref .. => .deref
  | .jump .. => .jump
  | .sha3 .. => .sha3

/-- **A program**: `2^logSize` instructions, instruction `i` at address `g^i` (leanVM's bytecode, padded). -/
structure Program where
  logSize : Nat
  code : Array Instr
  deriving Inhabited

/-- The greatest bytecode log-size (`crates/verifier/src/layout.rs`, the bytecode bound). -/
def maxLogBytecode : Nat := 32

/-- A program of `2^logSize` instructions, `logSize ≤ 32`. -/
def Program.Valid (p : Program) : Prop := p.code.size = 2 ^ p.logSize ∧ p.logSize ≤ maxLogBytecode

instance (p : Program) : Decidable p.Valid := inferInstanceAs (Decidable (_ ∧ _))

/-! ## `SHA3`'s cells -/

/-- `END_BIT = 0x80 << 56` (`primitives::hash::END_BIT`): SHA3's last padding bit, in rate lane `16`. -/
def endBit : UInt64 := (0x80 : UInt64) <<< 56

/-- The rate lane `END_BIT` lives in. -/
def endLane : Nat := 16

/-- **One step of the cell sponge** (`primitives::hash::step`): XOR `END_BIT` into lane `16`, then Keccak-f[1600]. -/
def sha3Step (s : KeccakState) : KeccakState :=
  keccakF1600 (s.setIfInBounds endLane (F1600.lane s endLane ^^^ endBit))

/-- The number of cells a state occupies (`hash_flock::STATE_CELLS`). -/
def stateCells : Nat := 13

/-- The lanes state cell `c` holds, `(lo, hi)`, `none` a literal zero (`hash_flock::CELL_LANES`): lanes `0 … 15` two
to a cell, then lane `16` alone, then the capacity lanes `17 … 24`. -/
def sha3CellLanes (c : Nat) : Nat × Option Nat :=
  if c < 8 then (2 * c, some (2 * c + 1))
  else if c = 8 then (16, none)
  else (2 * c - 1, some (2 * c))

/-- The cell and limb (`0` or `1`) holding lane `l`: the inverse of `sha3CellLanes`. -/
def laneCell (l : Nat) : Nat × Nat :=
  if l < 16 then (l / 2, l % 2)
  else if l = 16 then (8, 0)
  else ((l + 1) / 2, (l + 1) % 2)

/-- The state thirteen cells hold (`hash_flock::state_of_cells`): lane `l` is the limb of the cell that holds it. -/
def stateOfCells (cells : Array E) : KeccakState :=
  Vector.ofFn fun l : Fin 25 ↦
    let (c, limb) := laneCell l.val
    let x := cells.getD c 0
    (if limb = 0 then x.c0 else x.c1).lane

/-- The thirteen cells holding a state (`hash_flock::cells_of_state`): a missing high lane and the `y²` limb zero. -/
def cellsOfState (s : KeccakState) : Array E :=
  (Array.range stateCells).map fun c ↦
    let (lo, hi) := sha3CellLanes c
    ⟨K.ofLane (F1600.lane s lo), (match hi with | some h => K.ofLane (F1600.lane s h) | none => 0), 0⟩

/-- A read cell is canonical (`execute.rs`, `NotCanonical`): its `y²` limb zero, and the lone lane-16 cell's `y` limb
too. -/
def Sha3Canonical (c : Nat) (x : E) : Prop :=
  x.c2 = 0 ∧ ((sha3CellLanes c).2 = none → x.c1 = 0)

instance (c : Nat) (x : E) : Decidable (Sha3Canonical c x) := inferInstanceAs (Decidable (_ ∧ _))

/-- **What `SHA3` checks**: thirteen canonical read cells, and the thirteen written cells hold `sha3Step` of the state
the read cells hold. -/
def Sha3Cells (input output : Array E) : Prop :=
  input.size = stateCells ∧ (∀ c < stateCells, Sha3Canonical c (input.getD c 0)) ∧
    output = cellsOfState (sha3Step (stateOfCells input))

instance (input output : Array E) : Decidable (Sha3Cells input output) := by
  unfold Sha3Cells; exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The frame-relative address of read cell `c` (`tables.rs::sha3_cells`, `layout.rs::flushes_sha3`): `o_m₀ … o_m₃`,
then `g^k · o_tail` (`k < 4`), then `g^k · o_cap` (`k < 5`). -/
def sha3InOffset (om0 om1 om2 om3 otail ocap : K) (c : Nat) : K :=
  if c < 4 then [om0, om1, om2, om3].getD c 0
  else if c < 8 then gk (c - 4) * otail
  else gk (c - 8) * ocap

/-- The frame-relative address of written cell `c`: `g^c · o_out`. -/
def sha3OutOffset (oout : K) (c : Nat) : K := gk c * oout

/-! ## The bytecode encoding -/

/-- The `DEREF` store-mode flags `(f_pc, f_fp)` (`isa.rs`). -/
def derefFlags : DerefMode → K × K
  | .cell => (0, 0)
  | .pc => (1, 0)
  | .fp => (0, 1)

/-- **The bus entry** of an instruction, `(opcode, op₁ … op₇)` (the bytecode flush's tuple, `layout.rs`). -/
def entry : Instr → List K
  | .xor oA oB oC => [Opcode.xor.code, oA, oB, oC, 0, 0, 0, 0]
  | .mulNative oA oB oC => [Opcode.mulNative.code, oA, oB, oC, 0, 0, 0, 0]
  | .setConstant o k => [Opcode.setConstant.code, o, k.c0, k.c1, k.c2, 0, 0, 0]
  | .deref o1 o2 o3 mode => [Opcode.deref.code, o1, o2, o3, (derefFlags mode).1, (derefFlags mode).2, 0, 0]
  | .jump oc od of => [Opcode.jump.code, oc, od, of, 0, 0, 0, 0]
  | .sha3 om0 om1 om2 om3 otail ocap oout => [Opcode.sha3.code, om0, om1, om2, om3, otail, ocap, oout]

/-- **The sixteen slots** of an instruction: the entry at slots `3 … 10`, zero elsewhere. -/
def encodeSlots (i : Instr) : Array K :=
  (#[0, 0, 0] ++ (entry i).toArray ++ #[0, 0, 0, 0, 0] : Array K)

/-- **The setup table's bytecode tuples**: each instruction's sixteen slots, in order. -/
def Program.tuples (p : Program) : Array (Array K) := p.code.map encodeSlots

end LeanPCS.Spec.KeccakVm

end
