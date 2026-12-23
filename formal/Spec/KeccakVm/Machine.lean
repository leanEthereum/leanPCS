module

public import Spec.KeccakVm.Isa

/-!
# The Keccak VM: the machine

leanVM `42422001`'s machine (`crates/leanvm_core/src/cpu/execute.rs` there), as `legacy/Lv42`'s `Spec/Isa.lean` states
it, with the Keccak VM's `SHA3` (leanVM `9d50c92a3`, `tables.rs::sha3_cells`). Two registers, `pc` and `fp`; the
memory is fixed before the run and only read: every instruction checks a relation on the words it reads, so all
nondeterminism is the choice of the memory. The machine starts at `(pc, fp) = (1, 1)` and halts when `pc` reaches the
last bytecode slot, where a valid execution has `fp = 1` (`HaltOutsideMain`).
-/

@[expose] public section

namespace Spec.KeccakVm

open LeanVM.Parameters LeanVM.Semantics

/-! ## Memory -/

/-- The index `i < count` with `g^i = a`, if any, from `i = start` (`gi = g^start`). -/
def findIndex (a : K) : (count start : Nat) → K → Option Nat
  | 0, _, _ => none
  | count + 1, start, gi => if gi = a then some start else findIndex a count (start + 1) (gi * g)

/-- **The index of an address** in a memory of `2^κ` words: `some i` when `a = g^i`, `i < 2^κ` (unique: `g` has
order `2^64 - 1`). -/
def gLog? (κ : Nat) (a : K) : Option Nat := findIndex a (2 ^ κ) 0 1

/-- The word at address `a` of the memory `memory` of `2^κ` words, if `a` is an address. -/
def readMemory (κ : Nat) (memory : Array E) (a : K) : Option E := (gLog? κ a).bind fun i ↦ memory[i]?

/-! ## One step -/

/-- **A machine state**: the program counter and the frame pointer. -/
structure State where
  pc : K
  fp : K
  deriving DecidableEq, Inhabited

/-- The next instruction, same frame: `(g · pc, fp)`. -/
def State.next (r : State) : State := ⟨g * r.pc, r.fp⟩

/-- The machine starts at `(1, 1)`. -/
def State.initial : State := ⟨1, 1⟩

/-- What a `DEREF` stores: the local word `[o₃]`, the return address `g² · pc`, or `fp`. -/
def derefSource : DerefMode → State → E → E
  | .cell, _, v3 => v3
  | .pc, r, _ => ofK (g ^ 2 * r.pc)
  | .fp, r, _ => ofK r.fp

/-- Read the words at the frame-relative offsets `offsets`; `none` if a read fails. -/
def readCells (read : K → Option E) (fp : K) (offsets : List K) : Option (Array E) :=
  (offsets.mapM fun o ↦ read (fp * o)).map List.toArray

/-- **Execute an instruction** with the memory reader `read`: read its words, check its relation, return the next
state; `none` if a read or a check fails. -/
def executeWith (read : K → Option E) (r : State) : Instr → Option State
  | .xor oA oB oC => do
    let vA ← read (r.fp * oA)
    let vB ← read (r.fp * oB)
    let vC ← read (r.fp * oC)
    guard (vC = vA + vB)
    pure r.next
  | .mulNative oA oB oC => do
    let vA ← read (r.fp * oA)
    let vB ← read (r.fp * oB)
    let vC ← read (r.fp * oC)
    guard (vC = vA * vB)
    pure r.next
  | .setConstant o k => do
    let v ← read (r.fp * o)
    guard (v = k)
    pure r.next
  | .deref o1 o2 o3 mode => do
    let p ← read (r.fp * o1)
    guard (IsInK p)
    let v3 ← read (r.fp * o3)
    let v2 ← read (p.c0 * o2)
    guard (v2 = derefSource mode r v3)
    pure r.next
  | .jump oc od of => do
    let c ← read (r.fp * oc)
    let d ← read (r.fp * od)
    let f ← read (r.fp * of)
    guard (IsInK c ∧ IsInK d ∧ IsInK f)
    pure (if c = 0 then r.next else ⟨d.c0, f.c0⟩)
  | .sha3 om0 om1 om2 om3 otail ocap oout => do
    let input ← readCells read r.fp ((List.range stateCells).map (sha3InOffset om0 om1 om2 om3 otail ocap))
    let output ← readCells read r.fp ((List.range stateCells).map (sha3OutOffset oout))
    guard (Sha3Cells input output)
    pure r.next

/-- The instruction at address `pc`. -/
def Program.fetch (p : Program) (pc : K) : Option Instr := (gLog? p.logSize pc).bind fun i ↦ p.code[i]?

/-- **One step**: fetch the instruction at `pc` and execute it on the memory of `2^κ` words. -/
def step (program : Program) (κ : Nat) (memory : Array E) (state : State) : Option State :=
  program.fetch state.pc >>= executeWith (readMemory κ memory) state

/-- The last bytecode slot, `g^(2^logSize - 1)`: reaching it halts the machine. -/
def Program.finalPc (p : Program) : K := gk (2 ^ p.logSize - 1)

/-- The machine halts at `(finalPc, 1)`. -/
def State.final (p : Program) : State := ⟨p.finalPc, 1⟩

/-- **`n` steps** from `state`: `none` if a step fails or the machine halts first (it halts when `pc` reaches
`finalPc`, whatever `fp` is: leanVM `42422001`'s executor stops at `pc == ending_pc`). -/
def run (program : Program) (κ : Nat) (memory : Array E) : Nat → State → Option State
  | 0, state => some state
  | n + 1, state =>
    if state.pc = program.finalPc then none else step program κ memory state >>= run program κ memory n

/-- The number of instructions of opcode `op` executed in `n` steps from `state`, stepping as `run` does; the count
stops at a step that fails. -/
def runCount (program : Program) (κ : Nat) (memory : Array E) (op : Opcode) : Nat → State → Nat
  | 0, _ => 0
  | n + 1, state =>
    match program.fetch state.pc, step program κ memory state with
    | some ins, some next => (if ins.opcode = op then 1 else 0) + runCount program κ memory op n next
    | _, _ => 0

/-- The last instruction is not a `JUMP`: the one condition knowledge soundness puts on a program. leanVM's compiler
pads the last slot with a `SET`; the verifier does not check it, and for bytecode whose last instruction is a `JUMP`
its constraints accept runs that are not valid executions. -/
def SentinelSafe (p : Program) : Prop :=
  ∀ ins, p.code[2 ^ p.logSize - 1]? = some ins → ins.opcode ≠ .jump

/-! ## The public input -/

/-- **The public input**: 256 bits, four `K` lanes. -/
structure PublicInput where
  lanes : Fin 4 → K

/-- The public input of 32 bytes: four big-endian 64-bit words (`transcript::statement_words`). -/
def PublicInput.ofBytes (b : Bytes) : PublicInput :=
  ⟨fun k ↦ K.ofLane ((b.drop (8 * k.val)).take 8 |>.foldl (fun acc x ↦ (acc <<< 8) ||| x.toUInt64) 0)⟩

/-- Memory word `0` holds `lane₀ + lane₁·y`. -/
def PublicInput.word0 (p : PublicInput) : E := ⟨p.lanes 0, p.lanes 1, 0⟩

/-- Memory word `1` holds `lane₂ + lane₃·y`. -/
def PublicInput.word1 (p : PublicInput) : E := ⟨p.lanes 2, p.lanes 3, 0⟩

end Spec.KeccakVm

end
