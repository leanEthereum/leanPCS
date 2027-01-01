/-
  Lv42.Spec.Isa

  Adapted from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch mumbai, commit
  f0393df4, file lean_vm/LeanVM/Spec/Isa.lean. MIT OR Apache-2.0; see AGENTS.md. `LeanVM` renamed
  `Lv42`. Changed: the hash instruction is not ported (the Keccak VM, `KeccakVmProofs.KeccakVm`, has its `SHA3` at
  opcode `g^5`); the programs, runs and valid executions are not kept (the Keccak VM's are `KeccakVm.Isa`'s).

  leanISA, the leanVM instruction set without its hash instruction: memory, instructions, one step; and the bus entry
  of an instruction.
-/

module

public import KeccakVmProofs.Lv42.Parameters.Field

/-!
# leanISA

The leanVM instruction set, from §2 of the leanVM specification at
`3f7dc2196e43ca60034c5803eb307c050b4f91d9`, without its hash instruction: the five instructions
the Keccak VM (`KeccakVmProofs.KeccakVm`) shares, which adds its own hash instruction `SHA3` at opcode `g^5`.

Words are elements of `E = K[y]/(y³ + y + 1)`, `K = GF(2^64)`. Addresses are powers of the
generator `g` of `K*`: memory word `i` and bytecode slot `i` both sit at `g^i`. The machine has two
registers, `pc` and `fp`. The memory is fixed before the run and only read: every instruction
checks a relation on the words it reads, so all nondeterminism is the choice of the memory.

`entry` gives an instruction's eight-coordinate bus entry (specification §8.1, slots 3 to 10),
through which the verifier receives a program.
-/

namespace Lv42.Parameters
open LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

@[expose] public section

/-! ## Opcodes -/

/-- The five instructions, in bus-code order (`tables.rs:99-104`; the sixth code, `g^5`, is the hash
instruction's, the Keccak VM's `SHA3`). -/
inductive Opcode
  | xor
  | mulNative
  | setConstant
  | deref
  | jump
  deriving DecidableEq, Repr

/-- The bus code of an opcode: `g^0, …, g^4` in constructor order (specification §6.4). -/
def Opcode.code : Opcode → K
  | .xor => addressOfIndex 0
  | .mulNative => addressOfIndex 1
  | .setConstant => addressOfIndex 2
  | .deref => addressOfIndex 3
  | .jump => addressOfIndex 4

/-! ## Size bounds (specification §2, §6.2) -/

/-- The least memory log-size, `2^16` cells (`cpu/mod.rs:50`, `MIN_LOG_MEM`). -/
def minLogMem : ℕ := 16

/-- The greatest memory log-size, `2^32` cells (`cpu/mod.rs:51`, `MAX_LOG_MEM`). -/
def maxLogMem : ℕ := 32

/-- The greatest bytecode log-size (`crates/verifier/src/layout.rs:418`; `MAX_LOG_BYTECODE`,
`cpu/mod.rs:64` at `a386121f`, is removed at `127510d1`). -/
def maxLogBytecode : ℕ := 32

end
end Lv42.Parameters

namespace Lv42.Semantics

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Lv42.Parameters

@[expose] public section

/-! ## Memory -/

open Classical in
/-- The index of an address: `some i` when `a = g^i` with `i < 2^κ`, otherwise `none`. -/
noncomputable def gLog? (κ : ℕ) (a : K) : Option (Fin (2 ^ κ)) :=
  if h : ∃ i : Fin (2 ^ κ), a = addressOfIndex i then some (Classical.choose h) else none

/-- A memory of `2^κ` words, by index. -/
abbrev MemImage (κ : ℕ) : Type := Fin (2 ^ κ) → E

/-- The word at address `a`, if `a` is an address. -/
noncomputable def MemImage.read {κ : ℕ} (L : MemImage κ) (a : K) : Option E :=
  (gLog? κ a).map L

/-- The public input: 256 bits, as four `K` lanes. -/
structure PublicInput where
  /-- The four lanes. -/
  lanes : Fin 4 → K
  deriving DecidableEq

/-- Memory word `0` holds `lane₀ + lane₁·y`. -/
def PublicInput.word0 (p : PublicInput) : E := E.ofLimbs (p.lanes 0) (p.lanes 1) 0

/-- Memory word `1` holds `lane₂ + lane₃·y`. -/
def PublicInput.word1 (p : PublicInput) : E := E.ofLimbs (p.lanes 2) (p.lanes 3) 0

/-! ## Instructions and programs

An operand `o` names the word at `fp · o`, written `[o]`. -/

/-- What a `DEREF` stores: a local word, the return address, or the frame pointer. -/
inductive DerefMode
  | cell
  | pc
  | fp
  deriving DecidableEq, Repr

/-- The five instructions. -/
inductive Instr
  /-- `[o_C] = [o_A] + [o_B]`. -/
  | xor (oA oB oC : K)
  /-- `[o_C] = [o_A] · [o_B]`. -/
  | mulNative (oA oB oC : K)
  /-- `[o] = k`. -/
  | setConstant (o : K) (k : E)
  /-- `[o₁]` is in `K`, and the word at address `[o₁] · o₂` is the source `mode` selects
  (`derefSource`); `[o₃]` is read in every mode. -/
  | deref (o1 o2 o3 : K) (mode : DerefMode)
  /-- `[o_c]`, `[o_d]`, `[o_f]` are in `K`; jump to `([o_d], [o_f])` if `[o_c] ≠ 0`. -/
  | jump (oc od of : K)
  deriving DecidableEq

/-- The opcode of an instruction. -/
def Instr.opcode : Instr → Opcode
  | .xor .. => .xor
  | .mulNative .. => .mulNative
  | .setConstant .. => .setConstant
  | .deref .. => .deref
  | .jump .. => .jump

/-! ## One step -/

/-- The registers: the program counter and the frame pointer. -/
structure Regs (F : Type) where
  /-- The program counter. -/
  pc : F
  /-- The frame pointer. -/
  fp : F
  deriving Repr

/-- The next instruction, same frame: `(g · pc, fp)`. -/
def Regs.next (r : Regs K) : Regs K := ⟨g * r.pc, r.fp⟩

/-- What a `DEREF` stores: the local word `[o₃]`, the return address `g² · pc`, or `fp`. -/
def derefSource : DerefMode → Regs K → E → E
  | .cell, _, v3 => v3
  | .pc, r, _ => ofK (g ^ 2 * r.pc)
  | .fp, r, _ => ofK r.fp

/-- Execute an instruction with the memory reader `read`: read its words, check its relation, and
return the next registers; `none` if a read or a check fails. -/
def executeWith (read : K → Option E) (r : Regs K) : Instr → Option (Regs K)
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
    let v2 ← read (p.limb 0 * o2)
    guard (v2 = derefSource mode r v3)
    pure r.next
  | .jump oc od of => do
    let c ← read (r.fp * oc)
    let d ← read (r.fp * od)
    let f ← read (r.fp * of)
    guard (IsInK c ∧ IsInK d ∧ IsInK f)
    pure (if c = 0 then r.next else ⟨d.limb 0, f.limb 0⟩)

/-- Execute an instruction on the memory `L`. -/
noncomputable def execute {κ : ℕ} (L : MemImage κ) (r : Regs K) : Instr → Option (Regs K) :=
  executeWith L.read r

/-! ## Valid executions -/

/-- The machine starts at `(pc, fp) = (1, 1)`. -/
def Regs.initial : Regs K := ⟨1, 1⟩

end
end Lv42.Semantics

namespace Lv42.Arithmetization

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Lv42.Parameters Lv42.Semantics

@[expose] public section

/-! ## The bytecode encoding (specification §8.1) -/

/-- The `DEREF` store-mode flags `(f_pc, f_fp)`: `cell ↦ (0, 0)`, `pc ↦ (1, 0)`, `fp ↦ (0, 1)`
(`isa.rs:68-75`; specification §7.4). -/
def derefFlags : DerefMode → K × K
  | .cell => (0, 0)
  | .pc => (1, 0)
  | .fp => (0, 1)

/-- The bus entry of an instruction, `(opcode, op₁, …, op₇)`: slots 3 to 10 of specification §8.1,
the eight public columns of `cpu/layout.rs:221-282`. -/
def entry : Instr → Vector K 8
  | .xor oA oB oC => #v[Opcode.xor.code, oA, oB, oC, 0, 0, 0, 0]
  | .mulNative oA oB oC => #v[Opcode.mulNative.code, oA, oB, oC, 0, 0, 0, 0]
  | .setConstant o k => #v[Opcode.setConstant.code, o, k.limb 0, k.limb 1, k.limb 2, 0, 0, 0]
  | .deref o1 o2 o3 mode =>
      #v[Opcode.deref.code, o1, o2, o3, (derefFlags mode).1, (derefFlags mode).2, 0, 0]
  | .jump oc od of => #v[Opcode.jump.code, oc, od, of, 0, 0, 0, 0]

end
end Lv42.Arithmetization
