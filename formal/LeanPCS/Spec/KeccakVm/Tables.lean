module

public import LeanPCS.Spec.Scalar
public import LeanPCS.Spec.KeccakVm.Isa

/-!
# The Keccak VM: the tables

`crates/leanvm/statement/src/layout.rs` (leanVM 42422001's `crates/verifier/src/layout.rs`, with leanVM 9d50c92a3's
`SHA3` table in the hash instruction's slot): the six instruction tables (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`,
`SHA3`), their columns, their bus flushes as forms of degree at most two in the columns, and `JUMP`'s constraints.

A **form** is `layout::Form`: a map from monomials (`[]` is `1`, `[i]` the column `x_i`, `[i, j]` with `i ≤ j` the
product `x_i x_j`) to coefficients of `E`, kept in the map's order (lexicographic on the monomials), a zero
coefficient kept where one was added. A **flush** pairs a pushed tuple with a pulled one; a tuple is a list of forms.

The repository's Rust files that this text names are those of commit `9c933c59a`.
-/

@[expose] public section

namespace LeanPCS.Spec.KeccakVm

open Spec.Field Spec.Scalar

/-- `BUS_BITS`: the bus carries tuples of `2^4` elements. -/
def busBits : Nat := 4

/-- `K_BITS`. -/
def kBits : Nat := 64

/-- The order of `BTreeMap<Vec<usize>, _>`'s keys: lexicographic, a prefix first. -/
def monomialLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && monomialLt as bs)

/-- **A form** (`Form`): its monomials and coefficients, in the map's order. -/
structure Form where
  terms : List (List Nat × E)
  deriving Inhabited

/-- The form of one term (`Form::term`). -/
def Form.term (monomial : List Nat) (coefficient : E) : Form := ⟨[(monomial, coefficient)]⟩

/-- `entry(monomial).or_insert(0) += value`, in the map's order. -/
def Form.addAt : List (List Nat × E) → List Nat → E → List (List Nat × E)
  | [], m, v => [(m, 0 + v)]
  | (m', c) :: rest, m, v =>
    if m == m' then (m', c + v) :: rest
    else if monomialLt m m' then (m, 0 + v) :: (m', c) :: rest
    else (m', c) :: Form.addAt rest m v

/-- `self += weight · other` (`Form::add_scaled`). -/
def Form.addScaled (self other : Form) (weight : E) : Form :=
  ⟨other.terms.foldl (fun acc (m, c) ↦ Form.addAt acc m (weight * c)) self.terms⟩

instance : Add Form := ⟨fun a b ↦ a.addScaled b 1⟩

/-- `Form::sum`: from the zero form. -/
def Form.sum (forms : List Form) : Form := forms.foldl (· + ·) ⟨[]⟩

/-- `constant(value)`. -/
def constant (value : E) : Form := .term [] value

/-- `col(index, exponent)`: `g^exponent · x_index`. -/
def col (index exponent : Nat) : Form := .term [index] (gpow exponent)

/-- `prod(a, b, exponent)`: `g^exponent · x_a x_b`. -/
def prod (a b exponent : Nat) : Form := .term [min a b, max a b] (gpow exponent)

/-- `SEP_STATE`. -/
def sepState : E := 1

/-- `SEP_MEM`. -/
def sepMem : E := Spec.Scalar.gen

/-- `SEP_BYTECODE = g²`. -/
def sepBytecode : E := eK 4

/-- **A table's flushes** (`Flushes`): its pushed tuples and its pulled tuples, pairwise. -/
structure Flushes where
  push : List (List Form)
  pull : List (List Form)
  deriving Inhabited

/-- `pair(push, pull)`. -/
def Flushes.pair (f : Flushes) (push pull : List Form) : Flushes := ⟨f.push ++ [push], f.pull ++ [pull]⟩

/-- `state_derived(pc, fp, npc, nfp)`: push `(SEP_STATE, npc, nfp)`, pull `(SEP_STATE, pc, fp)`. -/
def Flushes.stateDerived (f : Flushes) (pc fp : Nat) (npc nfp : Form) : Flushes :=
  f.pair [constant sepState, npc, nfp] [constant sepState, col pc 0, col fp 0]

/-- `state_step(pc, fp)`: to `(g · pc, fp)`. -/
def Flushes.stateStep (f : Flushes) (pc fp : Nat) : Flushes := f.stateDerived pc fp (col pc 1) (col fp 0)

/-- `counted(prefix, count, suffix)`: push the tuple with `g · count`, pull it with `count`. -/
def Flushes.counted (f : Flushes) (pre : List Form) (count : Nat) (suffix : List Form) : Flushes :=
  f.pair (pre ++ [col count 1] ++ suffix) (pre ++ [col count 0] ++ suffix)

/-- `bytecode(pc, count, opcode, operands)`: `(SEP_BYTECODE, pc, count, g^opcode, operands…)`. -/
def Flushes.bytecode (f : Flushes) (pc count opcode : Nat) (operands : List Form) : Flushes :=
  f.counted [constant sepBytecode, col pc 0] count ([constant (gpow opcode)] ++ operands)

/-- `memory(address, count, values)`: `(SEP_MEM, address, count, v₀, v₁, v₂)`. -/
def Flushes.memory (f : Flushes) (address : Form) (count : Nat) (values : List Form) : Flushes :=
  f.counted [constant sepMem, address] count values

/-- `memory_cols(address, count, columns)`: the cell's limbs the named columns, the missing top ones zero. -/
def Flushes.memoryCols (f : Flushes) (address : Form) (count : Nat) (columns : List Nat) : Flushes :=
  f.memory address count ((List.range 3).map fun limb ↦ (columns[limb]?.map (col · 0)).getD (constant 0))

/-- The opcodes, each the index of its table (`OP_XOR` … `OP_SHA3`). -/
def opXor : Nat := 0
def opMul : Nat := 1
def opSet : Nat := 2
def opDeref : Nat := 3
def opJump : Nat := 4
def opSha3 : Nat := 5

/-- `N_TABLES`. -/
def nTables : Nat := 6

/-- `ARITH_COLUMNS` (`XOR`, `MUL`). -/
def arithColumns : List String :=
  ["pc", "fp", "o_a", "o_b", "o_c", "va_0", "va_1", "va_2", "vb_0", "vb_1", "vb_2", "cnt_a", "cnt_b", "cnt_c",
    "cnt_bc"]

/-- `SET_COLUMNS`. -/
def setColumns : List String := ["pc", "fp", "o", "k_0", "k_1", "k_2", "cnt", "cnt_bc"]

/-- `DEREF_COLUMNS`. -/
def derefColumns : List String :=
  ["pc", "fp", "o1", "o2", "o3", "f_pc", "f_fp", "ptr", "v3_0", "v3_1", "v3_2", "cnt_ptr", "cnt_target", "cnt_local",
    "cnt_bc"]

/-- `JUMP_COLUMNS`. -/
def jumpColumns : List String :=
  ["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "cnt_c", "cnt_d", "cnt_f", "cnt_bc", "w", "b"]

/-- `SHA3_STATE_CELLS`. -/
def sha3StateCells : Nat := 13

/-- `SHA3_COLUMNS`: the operands, the 25 input and 25 output lanes, one read count a cell in flush order, the
bytecode count. -/
def sha3Columns : List String :=
  ["pc", "fp", "o_m0", "o_m1", "o_m2", "o_m3", "o_tail", "o_cap", "o_out"] ++
    (List.range 25).map (s!"in_{·}") ++ (List.range 25).map (s!"out_{·}") ++
    (List.range (2 * sha3StateCells)).map (s!"cnt_{·}") ++ ["cnt_bc"]

/-- `cols(columns, [name])`: the column's index. -/
def colIndex (columns : List String) (name : String) : Nat := columns.idxOf name

/-- `TOWER_LANES`: the terms of each limb of `E`'s product, `(j, k)` for `va_j · vb_k`. -/
def towerLanes : List (List (Nat × Nat)) :=
  [[(0, 0), (1, 2), (2, 1)], [(0, 1), (1, 0), (1, 2), (2, 1), (2, 2)], [(0, 2), (1, 1), (2, 0), (2, 2)]]

/-- `flushes_arith(opcode, multiply)`. -/
def flushesArith (opcode : Nat) (multiply : Bool) : Flushes :=
  let c := colIndex arithColumns
  let (pc, fp, oA, oB, oC) := (c "pc", c "fp", c "o_a", c "o_b", c "o_c")
  let va := ["va_0", "va_1", "va_2"].map c
  let vb := ["vb_0", "vb_1", "vb_2"].map c
  let operands := [col oA 0, col oB 0, col oC 0, constant 0, constant 0]
  let result := if multiply then
      towerLanes.map fun lane ↦ Form.sum (lane.map fun (j, k) ↦ prod va[j]! vb[k]! 0)
    else (List.range 3).map fun i ↦ col va[i]! 0 + col vb[i]! 0
  ((((default : Flushes).stateStep pc fp).bytecode pc (c "cnt_bc") opcode operands
    |>.memoryCols (prod fp oA 0) (c "cnt_a") va).memoryCols (prod fp oB 0) (c "cnt_b") vb).memory
    (prod fp oC 0) (c "cnt_c") result

/-- `flushes_set()`. -/
def flushesSet : Flushes :=
  let c := colIndex setColumns
  let k := ["k_0", "k_1", "k_2"].map c
  let operands := [col (c "o") 0, col k[0]! 0, col k[1]! 0, col k[2]! 0, constant 0]
  (((default : Flushes).stateStep (c "pc") (c "fp")).bytecode (c "pc") (c "cnt_bc") opSet operands).memoryCols
    (prod (c "fp") (c "o") 0) (c "cnt") k

/-- `flushes_deref()`: the target's value `(1 + f_pc + f_fp) v3 + f_pc g² pc + f_fp fp`, limb by limb. -/
def flushesDeref : Flushes :=
  let c := colIndex derefColumns
  let (pc, fp, fPc, fFp, ptr) := (c "pc", c "fp", c "f_pc", c "f_fp", c "ptr")
  let v3 := ["v3_0", "v3_1", "v3_2"].map c
  let gated := fun lane ↦ [col lane 0, prod fPc lane 0, prod fFp lane 0]
  let store := [Form.sum (gated v3[0]! ++ [prod fPc pc 2, prod fFp fp 0]), Form.sum (gated v3[1]!),
    Form.sum (gated v3[2]!)]
  let operands := [col (c "o1") 0, col (c "o2") 0, col (c "o3") 0, col fPc 0, col fFp 0]
  ((((default : Flushes).stateStep pc fp).bytecode pc (c "cnt_bc") opDeref operands).memoryCols
    (prod fp (c "o1") 0) (c "cnt_ptr") [ptr] |>.memory (prod ptr (c "o2") 0) (c "cnt_target") store).memoryCols
    (prod fp (c "o3") 0) (c "cnt_local") v3

/-- `flushes_jump()`: `next_pc = b·dest + (b + 1)·g·pc`, `next_fp = b·frame + (b + 1)·fp`. -/
def flushesJump : Flushes :=
  let c := colIndex jumpColumns
  let (pc, fp, cond, dest, frame, b) := (c "pc", c "fp", c "v_cond", c "v_pc", c "v_fp", c "b")
  let operands := [col (c "o_c") 0, col (c "o_d") 0, col (c "o_f") 0, constant 0, constant 0]
  (((((default : Flushes).stateDerived pc fp (prod b dest 0 + prod b pc 1 + col pc 1)
      (prod b frame 0 + prod b fp 0 + col fp 0)).bytecode pc (c "cnt_bc") opJump operands).memoryCols
    (prod fp (c "o_c") 0) (c "cnt_c") [cond]).memoryCols (prod fp (c "o_d") 0) (c "cnt_d") [dest]).memoryCols
    (prod fp (c "o_f") 0) (c "cnt_f") [frame]

/-- `flushes_sha3()`: the state step, the bytecode read of the seven operands, then the thirteen input cells and the
thirteen output cells, each read with its own count, two lanes and a zero top but the lone lane-16 cell. -/
def flushesSha3 : Flushes :=
  let c := colIndex sha3Columns
  let (pc, fp) := (c "pc", c "fp")
  let om := ["o_m0", "o_m1", "o_m2", "o_m3"].map c
  let (oTail, oCap, oOut) := (c "o_tail", c "o_cap", c "o_out")
  let operands := (om ++ [oTail, oCap, oOut]).map (col · 0)
  let inputAddress := fun cell ↦
    if cell < 4 then prod fp om[cell]! 0 else if cell < 8 then prod fp oTail (cell - 4) else prod fp oCap (cell - 8)
  let start := ((default : Flushes).stateStep pc fp).bytecode pc (c "cnt_bc") opSha3 operands
  [(0, "in"), (1, "out")].foldl (fun f (side, pre) ↦
    (List.range sha3StateCells).foldl (fun f cell ↦
      let address := if side = 0 then inputAddress cell else prod fp oOut cell
      let count := c s!"cnt_{side * sha3StateCells + cell}"
      let (lo, hi) := sha3CellLanes cell
      let lanes := [c s!"{pre}_{lo}"] ++ (hi.map fun h ↦ [c s!"{pre}_{h}"]).getD []
      f.memoryCols address count lanes) f) start

/-- **A table** (`Table`): its opcode (its index, `g^opcode` its bytecode tag), its columns, its flushes. A padding
row is zero. -/
structure Table where
  opcode : Nat
  columns : List String
  flushes : Flushes
  deriving Inhabited

/-- `Table::width`. -/
def Table.width (t : Table) : Nat := t.columns.length

/-- `Table::count_columns`: the columns named `cnt…`, in order. -/
def Table.countColumns (t : Table) : List Nat :=
  (List.range t.width).filter fun i ↦ (t.columns[i]?.getD "").startsWith "cnt"

/-- **The Keccak VM's tables** (`tables()`): leanVM 42422001's five and `SHA3`. -/
def tables : List Table :=
  [⟨opXor, arithColumns, flushesArith opXor false⟩, ⟨opMul, arithColumns, flushesArith opMul true⟩,
    ⟨opSet, setColumns, flushesSet⟩, ⟨opDeref, derefColumns, flushesDeref⟩, ⟨opJump, jumpColumns, flushesJump⟩,
    ⟨opSha3, sha3Columns, flushesSha3⟩]

/-- `JUMP`'s constraints on a row (`jump_constraints`): `b + v_cond w` and `v_cond (b + 1)`. -/
def jumpConstraints (row : List E) : List E :=
  let c := fun name ↦ row.getD (colIndex jumpColumns name) 0
  [c "b" + c "v_cond" * c "w", c "v_cond" * (c "b" + 1)]

/-- `Table::constraints`: `JUMP`'s two, none for the others. -/
def Table.constraints (t : Table) (row : List E) : List E := if t.opcode = opJump then jumpConstraints row else []

/-- A form's value on a row (`Form::evaluate`). -/
def Form.evaluate (f : Form) (row : List E) : E :=
  f.terms.foldl (fun acc (m, c) ↦ acc + m.foldl (fun x i ↦ x * row.getD i 0) c) 0

/-- The Keccak-f block's word of state `A_j`'s lane `l` (`keccak_flock::state_word`) at `j = -1` (the input port's
`C` word) and `j = 23` (the output port's `X` word). -/
def portSlot (input : Bool) (l : Nat) : Nat := if input then 4 * l + 2 else 4 * l

/-- `keccak_slot(name)`: input lane `l` is the block's input port word, output lane `l` its output port word. -/
def keccakSlot (name : String) : Option Nat :=
  if name.startsWith "in_" then ((name.drop 3).toString.toNat?).map (portSlot true)
  else if name.startsWith "out_" then ((name.drop 4).toString.toNat?).map (portSlot false)
  else none

/-- `keccak_slot_offset(name)`: `END_BIT` (`SHA3_END_BIT`) for `in_16`, else `0`. -/
def keccakSlotOffset (name : String) : UInt64 := if name == "in_16" then endBit else 0

end LeanPCS.Spec.KeccakVm

end
