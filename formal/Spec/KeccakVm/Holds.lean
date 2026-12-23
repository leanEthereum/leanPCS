module

public import Spec.KeccakVm.Machine

/-!
# The Keccak VM: the statement

`KvHolds program publicInput witness`: `witness` is a valid execution of `program` on `publicInput` (leanVM
`42422001`'s rule, `legacy/Lv42`'s `ValidExecution`, with the Keccak VM's `SHA3`). It is what π1 proves knowledge of.
The program is the one whose bytecode tuples (`Program.tuples`) the setup commitment's table holds: π1's contract
binds the setup commitment, not a program IV.
-/

@[expose] public section

namespace Spec.KeccakVm

open LeanVM.Parameters

/-- The least memory log-size, `2^16` words (`cpu/mod.rs`, `MIN_LOG_MEM`). -/
def minLogMemory : Nat := 16

/-- The greatest memory log-size, `2^32` words (`cpu/mod.rs`, `MAX_LOG_MEM`). -/
def maxLogMemory : Nat := 32

/-- **A witness**: an execution, its memory of `2^logMemory` words and its number of steps. -/
structure Witness where
  logMemory : Nat
  memory : Array E
  steps : Nat
  deriving Inhabited

/-- The memory has between `2^16` and `2^32` words and holds the public input in words `0` and `1`. -/
def HasPublicBoundary (input : PublicInput) (w : Witness) : Prop :=
  minLogMemory ≤ w.logMemory ∧ w.logMemory ≤ maxLogMemory ∧ w.memory.size = 2 ^ w.logMemory ∧
    w.memory[0]? = some input.word0 ∧ w.memory[1]? = some input.word1

/-- **A valid execution** of `program` on the 32-byte `publicInput`: the memory holds the public input, and
`witness.steps` steps from `(1, 1)` halt at `(finalPc, 1)`. -/
def ValidExecution (program : Program) (publicInput : Bytes) (witness : Witness) : Prop :=
  HasPublicBoundary (PublicInput.ofBytes publicInput) witness ∧
    run program witness.logMemory witness.memory witness.steps State.initial = some (State.final program)

/-- The number of instructions of opcode `op` an execution executes. -/
def Witness.count (program : Program) (w : Witness) (op : Opcode) : Nat :=
  runCount program w.logMemory w.memory op w.steps State.initial

/-- **The Keccak VM's statement**: `program` is a program (`2^logSize ≤ 2^32` instructions) and `witness` is a valid
execution of it on `publicInput`. (WP0's signature named the program by an IV; π1 binds the program through its
setup commitment's bytecode table, `Program.tuples`, so the statement takes the program.) -/
def KvHolds (program : Program) (publicInput : Bytes) (witness : Witness) : Prop :=
  program.Valid ∧ ValidExecution program publicInput witness

end Spec.KeccakVm

end

/-- info: 'Spec.KeccakVm.KvHolds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.KeccakVm.KvHolds
