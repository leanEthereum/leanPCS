module

public import Spec.Pi1.Prover.Setup
public import Std.Data.HashMap

/-!
# π1-rec4's prover: the placed trace of an execution

`crates/leanvm/univariate/src/prover/trace.rs` (`Trace::load`, `placement`, `Trace::place`) and
`crates/leanvm/univariate/src/domain.rs` (`active_positions`), on the trace leanVM `9d50c92a3` writes
(`dump_keccak/trace_dump.rs`): the Keccak VM's execution of the program on the witness's memory, one row an executed
instruction in its opcode's table (`Spec.KeccakVm.tables`' columns), the memory's limbs and final counts, the
bytecode's final counts.

* **A row** holds the registers, the operands, the values read and, for each memory read and the bytecode read, its
  count `g^k`, `k` the reads of that address before it (in execution order, a row's reads in its flushes' order): a
  read pulls its tuple with `g^k` and pushes it with `g^(k + 1)` (`Flushes.counted`). `JUMP`'s `w` is `v_cond⁻¹` (`0`
  at `0`) and `b` is `1` unless `v_cond = 0`; `SHA3`'s lanes are the states its thirteen read and thirteen written
  cells hold (`stateOfCells`).
* **The final counts**: `g^k` of each memory word and each instruction, `k` its reads.
* **Placement** (`Trace::place`): a height-`r` table's `rows` active rows at `active_positions(rows, r)`, in order, its
  padding rows elsewhere; a padding row is zero but for its counters, `1`, and `SHA3`'s output lanes, those of the step
  of the zero state (`Keccak-f(END_BIT · e₁₆)`, `Trace::load`).
* **Order**: a table's active rows in execution order, but `SHA3`'s in leanVM's interleaved order
  (`TraceState.ordered`), as the dump writes them.
-/

@[expose] public section

namespace Spec.Pi1.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec.KeccakVm

/-- **The placed trace** (the Rust's `Trace`, `placed`): the shape (its row counts the execution's), each table's
columns (opcode order, column order of `KeccakVm.tables`) as `2^height` values in the verifier's row order, the
memory's three limbs and its final counts (`2^logMemory` each), the bytecode's final counts (`2^logBytecode`), the
public input. -/
structure Trace where
  shape : Shape
  tables : Array (Array (Array K))
  memory : Array (Array K)
  bytecodeFinal : Array K
  publicInput : Bytes
  deriving Inhabited

/-! ## Placement (`domain::active_positions`, `trace::placement`) -/

/-- **`active_positions(rows, r)`**: all `2^r` rows if `rows = 2^r`; otherwise for each set bit `b` of `rows`, from
the top, the `2^b` rows from `2^r − 2^(b+1)`. -/
def activePositions (rows r : Nat) : List Nat :=
  if rows = 2 ^ r then List.range rows
  else (List.range r).reverse.flatMap fun b ↦
    if rows.testBit b then List.range' (2 ^ r - 2 ^ (b + 1)) (2 ^ b) else []

/-- Each position's active row, if it holds one: active row `k` at `activePositions rows r`'s `k`-th position. -/
def rowAt (rows r : Nat) : Array (Option Nat) :=
  (activePositions rows r).zipIdx.foldl (fun a (p, k) ↦ a.set! p (some k)) (Array.replicate (2 ^ r) none)

/-! ## The execution -/

/-- `g^0, …, g^(n − 1)`. -/
def gPowers (n : Nat) : Array K :=
  ((List.range n).foldl (fun (a, x) _ ↦ (a.push x, x * g)) ((#[] : Array K), (1 : K))).1

/-- The index of each of the powers. -/
def powerIndex (powers : Array K) : Std.HashMap UInt64 Nat :=
  powers.zipIdx.foldl (fun m (x, i) ↦ m.insert x.lane i) {}

/-- **The run's state**: the registers, each memory word's and each instruction's reads so far, and each table's
rows so far. -/
structure TraceState where
  pc : K
  fp : K
  memoryReads : Array Nat
  bytecodeReads : Array Nat
  rows : Array (Array (Array K))

/-- What a run reads from: the program, the memory, the indices of the addresses and of the instructions, `g^k`. -/
structure TraceEnv where
  program : Program
  memory : Array E
  memoryIndex : Std.HashMap UInt64 Nat
  bytecodeIndex : Std.HashMap UInt64 Nat
  powers : Array K

/-- `g^k`, from the table when it holds it. -/
def TraceEnv.pow (env : TraceEnv) (k : Nat) : K := env.powers.getD k (gk k)

/-- **Reads**, in order: each address's word and count `g^k` (`k` its reads before), the counts updated; `none` if
an address is not a memory word. -/
def readWords (env : TraceEnv) : List K → Array Nat → Option (List (E × K) × Array Nat)
  | [], reads => some ([], reads)
  | a :: rest, reads => do
    let i ← env.memoryIndex[a.lane]?
    let v ← env.memory[i]?
    let k := reads.getD i 0
    let (out, reads) ← readWords env rest (reads.set! i (k + 1))
    pure ((v, env.pow k) :: out, reads)

/-- A word's three limbs. -/
def limbs (v : E) : List K := [v.c0, v.c1, v.c2]

/-- The 25 lanes of the state thirteen cells hold. -/
def stateLanes (cells : List E) : List K := (stateOfCells cells.toArray).toList.map K.ofLane

/-- **An instruction's row** at `(pc, fp)` with `g^bk` its bytecode count: its reads (in its flushes' order,
`readWords`), the row, the next state and the counts updated; `none` if an address is not a memory word. A
`DEREF` reads `ptr = [o₁]`, then the target `ptr · o₂`, then the local word `[o₃]`. -/
def instrRow (env : TraceEnv) (pc fp bc : K) (reads : Array Nat) :
    Instr → Option (List K × (K × K) × Array Nat)
  | .xor oA oB oC | .mulNative oA oB oC => do
    let (rs, reads) ← readWords env [fp * oA, fp * oB, fp * oC] reads
    pure ([pc, fp, oA, oB, oC] ++ limbs (rs.getD 0 default).1 ++ limbs (rs.getD 1 default).1 ++ rs.map (·.2) ++
      [bc], (g * pc, fp), reads)
  | .setConstant o k => do
    let (rs, reads) ← readWords env [fp * o] reads
    pure ([pc, fp, o] ++ limbs k ++ rs.map (·.2) ++ [bc], (g * pc, fp), reads)
  | .deref o1 o2 o3 mode => do
    let (rp, reads) ← readWords env [fp * o1] reads
    let ptr := (rp.getD 0 default).1.c0
    let (rs, reads) ← readWords env [ptr * o2, fp * o3] reads
    pure ([pc, fp, o1, o2, o3, (Spec.KeccakVm.derefFlags mode).1, (Spec.KeccakVm.derefFlags mode).2, ptr] ++ limbs (rs.getD 1 default).1 ++
      (rp ++ rs).map (·.2) ++ [bc], (g * pc, fp), reads)
  | .jump oc od of => do
    let (rs, reads) ← readWords env [fp * oc, fp * od, fp * of] reads
    let c := (rs.getD 0 default).1.c0
    let d := (rs.getD 1 default).1.c0
    let f := (rs.getD 2 default).1.c0
    pure ([pc, fp, oc, od, of, c, d, f] ++ rs.map (·.2) ++ [bc, c⁻¹, if c = 0 then 0 else 1],
      if c = 0 then (g * pc, fp) else (d, f), reads)
  | .sha3 om0 om1 om2 om3 otail ocap oout => do
    let (rs, reads) ← readWords env ((List.range stateCells).map (fun c ↦ fp * sha3InOffset om0 om1 om2 om3 otail ocap c) ++
      (List.range stateCells).map (fun c ↦ fp * sha3OutOffset oout c)) reads
    pure ([pc, fp, om0, om1, om2, om3, otail, ocap, oout] ++ stateLanes ((rs.take stateCells).map (·.1)) ++
      stateLanes ((rs.drop stateCells).map (·.1)) ++ rs.map (·.2) ++ [bc], (g * pc, fp), reads)

/-- **One step**: the instruction at `pc`, its row appended to its table's, its reads and its bytecode read counted;
`none` if `pc` or an address is out of range. -/
def traceStep (env : TraceEnv) : TraceState → Option TraceState
  | ⟨pc, fp, memoryReads, bytecodeReads, rows⟩ => do
    let i ← env.bytecodeIndex[pc.lane]?
    let ins ← env.program.code[i]?
    let bk := bytecodeReads.getD i 0
    let (row, next, memoryReads) ← instrRow env pc fp (env.pow bk) memoryReads ins
    pure ⟨next.1, next.2, memoryReads, bytecodeReads.set! i (bk + 1), rows.modify ins.opcode.index (·.push row.toArray)⟩

/-- **`n` steps** from a state, as `KeccakVm.run`: `none` if a step fails or `pc` reaches the last slot first. -/
def traceRun (env : TraceEnv) : Nat → TraceState → Option TraceState
  | 0, s => some s
  | n + 1, s => if s.pc = env.program.finalPc then none else traceStep env s >>= traceRun env n

/-! ## leanVM's order of the `SHA3` rows -/

/-- Three of `steps`, then one of `dummies`, in turn; the steps left over after the last dummy at the end. -/
def weave {α : Type} : List α → List α → List α
  | steps, [] => steps
  | steps, d :: ds => steps.take 3 ++ d :: weave (steps.drop 3) ds

/-- **leanVM `9d50c92a3`'s `hash_flock::interleave_dummies`**: rows whose number is a multiple of four have their
last quarter moved onto every fourth row, each after three of the others in order; other rows are left alone. -/
def interleaveDummies {α : Type} (rows : Array α) : Array α :=
  if rows.size % 4 = 0 then
    (weave (rows.toList.take (3 * (rows.size / 4))) (rows.toList.drop (3 * (rows.size / 4)))).toArray
  else rows

/-- **The run's rows in the trace's order**: leanVM's interpreter interleaves the `SHA3` rows
(`interleaveDummies`) and the dump keeps that order (`dump_keccak/trace_dump.rs`), a permutation of the executed rows;
the other tables in execution order. -/
def TraceState.ordered (s : TraceState) : TraceState := { s with rows := s.rows.modify opSha3 interleaveDummies }

/-! ## The placed tables -/

/-- **The padding row's value** of table `t`'s column `c` (`Trace::load`, `Trace::place`): `1` for a counter, the
lane of `sha3Step` of the zero state for `SHA3`'s output lane, `0` otherwise. -/
def paddingValue (t c : Nat) : K :=
  let table := tables.getD t default
  if c ∈ table.countColumns then 1
  else
    let name := table.columns.getD c ""
    if t = opSha3 ∧ name.startsWith "out_" then
      K.ofLane (LeanVM.Semantics.Keccak.lane (sha3Step (Vector.replicate 25 0)) ((name.drop 4).toString.toNat?.getD 0))
    else 0

/-- **A placed table** of `2^r` rows from its active rows: column by column. -/
def placeTable (t r : Nat) (rows : Array (Array K)) : Array (Array K) :=
  let at_ := rowAt rows.size r
  Array.ofFn (n := (tables.getD t default).width) fun c ↦
    Array.ofFn (n := 2 ^ r) fun p ↦ match at_.getD p.val none with
      | some k => (rows.getD k #[]).getD c.val 0
      | none => paddingValue t c.val

/-- **The placed trace** of the witness's execution of the program (`witness.steps` steps from `(1, 1)`), if the run
succeeds and fits the shape (`Fits`: the program's and the memory's sizes, each table's height) and the public input
has the Rust's 32 bytes (`Trace::public_input`); its shape carries the execution's row counts. -/
def traceOf (shape : Shape) (program : Program) (publicInput : Bytes) (witness : Witness) : Option Trace := do
  let lm := shape.logMemory
  let lb := shape.logBytecode
  guard (program.logSize = lb ∧ program.code.size = 2 ^ lb ∧ witness.logMemory = lm ∧
    witness.memory.size = 2 ^ lm ∧ shape.heights.length = nTables ∧ publicInput.length = 32)
  let powers := gPowers (2 ^ max lm lb)
  let env : TraceEnv := ⟨program, witness.memory, powerIndex (powers.extract 0 (2 ^ lm)),
    powerIndex (powers.extract 0 (2 ^ lb)), powers⟩
  let start : TraceState :=
    ⟨1, 1, Array.replicate (2 ^ lm) 0, Array.replicate (2 ^ lb) 0, Array.replicate nTables #[]⟩
  let s := (← traceRun env witness.steps start).ordered
  let counts := s.rows.toList.map (·.size)
  guard (counts.map log2Ceil = shape.heights)
  pure ⟨⟨lm, lb, counts⟩,
    (Array.range nTables).map (fun t ↦ placeTable t (shape.heights.getD t 0) (s.rows.getD t #[])),
    (Array.range 3).map (fun k ↦ witness.memory.map fun v ↦ (limbs v).getD k 0) ++
      #[s.memoryReads.map env.pow],
    s.bytecodeReads.map env.pow, publicInput⟩

end Spec.Pi1.Prover

end
