-- Ported (WP-K) from `formal/Lv42/Lv42/Arithmetization/Completeness/RowsBase.lean` (the leanerVM-`mumbai`-based tree)
-- onto leanVM `3f48028f`'s pins and Clean `b41c196b`.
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
# The row of an executed instruction

The witness of `constraintCompleteness` writes one row per executed state, in the table of the
opcode the program holds there. `rowOf mem pc fp cnt rbc ins` is that row for the instruction `ins`
executed from `(pc, fp)` over the image `mem`: the typed row of `Arithmetization.Tables`
(`xorRowOf` and its siblings, with the `JUMP` table's honest local witnesses appended), as a raw
row. Its memory reads carry the counts `cnt 0, cnt 1, …` in the order the circuit reads them, and
its bytecode read the count `rbc`.

`sendsOf` is what any such row sends, in the shape every table shares (`Completeness.Messages`):
the state pull and push, the bytecode pull and push of `entry ins` at `pc`, and per read a
memory pull of `(addr, count, v)` and a push of `(addr, g·count, v)`. `readAddrs` lists the
cells an instruction reads, and the memory reads of the row are those cells with the limbs the
image holds there. The master lemma `rowOf_sends` says that if the instruction executes
from `(pc, fp)` to `next` then the row sends exactly `sendsOf` with `next`, and
`readAddrs_valid` that every cell it reads is an address of the image. Both are per table,
from the table's relation (`*_refines_iff`) and the closed forms of `Completeness.Messages`.

## Wrong readings excluded

* The messages carry the limbs the image holds, not the row's own formulas: the third read of an
  `XOR` row carries `v_A + v_B`, and that this is the word at `fp·o_C` is the execution's
  (`xor_refines_iff`), never the row's. A row for an instruction that does not execute sends
  something else, and the bus rejects it.
* The `DEREF` target cell is `p·o_2` for the pointer `p` the image holds at `fp·o_1`, not
  `fp·o_2`: its address is the one read that depends on another.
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
