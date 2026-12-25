/-
  Lv42.Arithmetization.Completeness.RowsBase

  Adapted from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch mumbai, commit
  f0393df4, file lean_vm/LeanVM/Arithmetization/Completeness/Rows.lean. MIT OR Apache-2.0; see
  AGENTS.md. `LeanVM` renamed `Lv42`.

  The row of an instruction executed at a state: the table it belongs to, the raw row, and what
  it sends on the bus as a function of the state, the successor and the read counts.

  This module is its instruction-set-independent part (shared by the Keccak VM), with
  every name kept; the rest of the upstream module is not ported.
-/

module

public import KeccakVmProofs.Lv42.Arithmetization.Completeness.MessagesBase

@[expose] public section

/-!
# The messages of an executed instruction's row

`sendsOf` is what a row of an opcode table sends, in the shape every table shares: the state pull
and push, the bytecode pull and push of the entry `e` at `pc` (`bcMsgOf`), and per read a memory
pull of `(addr, count, v)` and a push of `(addr, g·count, v)` (`memMsgOf`). `rowSends_mk` reads a
component's sends (`Completeness.MessagesBase`'s `rowSends`) off its row circuit.
-/

namespace Lv42.Arithmetization

open LeanVM.Parameters hiding Opcode minLogMem maxLogMem maxLogBytecode
open Lv42.Parameters Lv42.Semantics
open Air.Flat (Component)
open Lv42.Flat (component)

/-! ## The messages -/

/-- The array a memory message `(addr, count, v)` flattens to. -/
def memMsgOf (a c : K) (v : Vector K 3) : Array K := #[a, c, v[0], v[1], v[2]]

/-- The array a bytecode message `(pc, count, entry)` flattens to. -/
def bcMsgOf (pc c : K) (e : Vector K 8) : Array K :=
  #[pc, c, e[0], e[1], e[2], e[3], e[4], e[5], e[6], e[7]]

/-- What a row sends: the state pull `(pc, fp)` and push `next`, the bytecode pull of `e` at `pc`
with count `rbc` and the push with count `g·rbc`, then for each read `(addr, count, v)` the
memory pull and the memory push with count `g·count`, in the circuits' order. -/
def sendsOf (pc fp : K) (next : Regs K) (rbc : K) (e : Vector K 8)
    (reads : List (K × K × Vector K 3)) : List (String × Array K) :=
  [(StatePull.name, #[pc, fp]), (StatePush.name, #[next.pc, next.fp]),
    (BytecodePull.name, bcMsgOf pc rbc e), (BytecodePush.name, bcMsgOf pc (g * rbc) e)] ++
  reads.flatMap fun x ↦
    [(MemPull.name, memMsgOf x.1 x.2.1 x.2.2), (MemPush.name, memMsgOf x.1 (g * x.2.1) x.2.2)]

/-- A row circuit's sends are those of its main at the row variable. -/
theorem rowSends_mk {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]
    (c : GeneralFormalCircuit K Input Output) (env : Environment K) :
    rowSends (component c) env =
      (((c.main (varFromOffset Input 0)).operations (size Input)).interactionValues env).map
        (fun i ↦ (i.channel.name, i.msg)) := rfl

end Lv42.Arithmetization
