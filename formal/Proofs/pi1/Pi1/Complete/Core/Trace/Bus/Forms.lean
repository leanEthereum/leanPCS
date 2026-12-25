-- New here: the six tables' flush forms as polynomials in their columns, read off once by the kernel.
module

public import Pi1.Complete.Core.Trace.Bus.Defs
public import KeccakVmProofs.Tables

/-!
# The tables' tuples as polynomials

Each table's push and pull tuples (`Spec.KeccakVm.tables`' flushes), padded to sixteen entries, are polynomials in the
row's columns: `rawSide j push` writes them down in the bus's terms (`stS` the state, `btS` the instruction, `mtS` a
memory word), and the kernel checks they are the forms' normal forms (`side_eq_0` … `side_eq_5`, by
`decide +kernel` on `KeccakVmProofs.Tables.specSide`). A row's padded tuples are then these polynomials' values on the
row (`rowTuples_eq`).
-/

@[expose] public section

namespace Pi1.Complete.Core.Trace.Bus

open LeanVM.Parameters Spec.KeccakVm Spec.Pi1 Spec.Pi1.Prover Pi1.Complete.Core
open KeccakVmProofs.Tables (SP spEval spNorm tupSP formSP rowE CoeffsInK specTable specSide)

/-! ## Polynomials in the row's columns -/

/-- The coefficient `g^e` as a word of `K` (`gpow e`'s limb `0`). -/
def kc (e : ℕ) : K := (gpow e).c0

/-- A constant. -/
def cst (c : K) : SP := [([], c)]

/-- Column `i` times `g^e`. -/
def vr (i : ℕ) (e : ℕ := 0) : SP := [([i], kc e)]

/-- Columns `i` and `j` times `g^e`. -/
def pr (i j : ℕ) (e : ℕ := 0) : SP := [([min i j, max i j], kc e)]

/-- Sixteen entries, the missing ones zero. -/
def pad (l : List SP) : List SP := l ++ List.replicate (16 - l.length) []

/-- The state's tuple. -/
def stS (pc fp : SP) : List SP := pad [cst sepState.c0, pc, fp]

/-- An instruction's tuple: its pc, its count, its opcode `g^op`, its operands. -/
def btS (pc cnt : SP) (op : ℕ) (ops : List SP) : List SP := pad ([cst sepBytecode.c0, pc, cnt, cst (kc op)] ++ ops)

/-- A memory word's tuple: its address, its count, its limbs. -/
def mtS (a cnt : SP) (vals : List SP) : List SP := pad ([cst sepMem.c0, a, cnt] ++ vals)

/-- The count's exponent of a side: `g · c` pushed, `c` pulled. -/
def ce (push : Bool) : ℕ := if push then 1 else 0

/-- `XOR`'s and `MUL`'s result limbs: `va + vb`, or the tower product's limbs (`towerLanes`). -/
def arithResult (mul : Bool) : List SP :=
  if mul then
    [[([5, 8], 1), ([6, 10], 1), ([7, 9], 1)],
      [([5, 9], 1), ([6, 8], 1), ([6, 10], 1), ([7, 9], 1), ([7, 10], 1)],
      [([5, 10], 1), ([6, 9], 1), ([7, 8], 1), ([7, 10], 1)]]
  else [[([5], 1), ([8], 1)], [([6], 1), ([9], 1)], [([7], 1), ([10], 1)]]

/-- `SHA3`'s address of read cell `c` (`sha3InOffset` times `fp`). -/
def sha3InAddr (c : ℕ) : SP := if c < 4 then pr 1 (2 + c) else if c < 8 then pr 1 6 (c - 4) else pr 1 7 (c - 8)

/-- `SHA3`'s limbs of cell `c` from the lane columns from `base`. -/
def sha3Limbs (base c : ℕ) : List SP :=
  [vr (base + (sha3CellLanes c).1), ((sha3CellLanes c).2.map fun h ↦ vr (base + h)).getD [], []]

/-- **The tuples of table `j`**, pushed or pulled, as polynomials in its columns. -/
def rawSide (j : ℕ) (push : Bool) : List (List SP) :=
  let e := ce push
  match j with
  | 0 | 1 =>
    [if push then stS (vr 0 1) (vr 1) else stS (vr 0) (vr 1),
      btS (vr 0) (vr 14 e) j [vr 2, vr 3, vr 4, [], []],
      mtS (pr 1 2) (vr 11 e) [vr 5, vr 6, vr 7],
      mtS (pr 1 3) (vr 12 e) [vr 8, vr 9, vr 10],
      mtS (pr 1 4) (vr 13 e) (arithResult (j == 1))]
  | 2 =>
    [if push then stS (vr 0 1) (vr 1) else stS (vr 0) (vr 1),
      btS (vr 0) (vr 7 e) 2 [vr 2, vr 3, vr 4, vr 5, []],
      mtS (pr 1 2) (vr 6 e) [vr 3, vr 4, vr 5]]
  | 3 =>
    [if push then stS (vr 0 1) (vr 1) else stS (vr 0) (vr 1),
      btS (vr 0) (vr 14 e) 3 [vr 2, vr 3, vr 4, vr 5, vr 6],
      mtS (pr 1 2) (vr 11 e) [vr 7, [], []],
      mtS (pr 7 3) (vr 12 e)
        [[([8], 1), ([5, 8], 1), ([6, 8], 1), ([0, 5], kc 2), ([1, 6], 1)],
          [([9], 1), ([5, 9], 1), ([6, 9], 1)], [([10], 1), ([5, 10], 1), ([6, 10], 1)]],
      mtS (pr 1 4) (vr 13 e) [vr 8, vr 9, vr 10]]
  | 4 =>
    [if push then stS [([6, 13], 1), ([0, 13], kc 1), ([0], kc 1)] [([7, 13], 1), ([1, 13], 1), ([1], 1)]
      else stS (vr 0) (vr 1),
      btS (vr 0) (vr 11 e) 4 [vr 2, vr 3, vr 4, [], []],
      mtS (pr 1 2) (vr 8 e) [vr 5, [], []],
      mtS (pr 1 3) (vr 9 e) [vr 6, [], []],
      mtS (pr 1 4) (vr 10 e) [vr 7, [], []]]
  | _ =>
    [if push then stS (vr 0 1) (vr 1) else stS (vr 0) (vr 1),
      btS (vr 0) (vr 85 e) 5 [vr 2, vr 3, vr 4, vr 5, vr 6, vr 7, vr 8]] ++
      (List.range 13).map (fun c ↦ mtS (sha3InAddr c) (vr (59 + c) e) (sha3Limbs 9 c)) ++
      (List.range 13).map (fun c ↦ mtS (pr 1 8 c) (vr (72 + c) e) (sha3Limbs 34 c))

/-! ## The kernel's check -/

set_option maxRecDepth 100000 in
/-- Table `0`'s push and pull sides are the normalized `rawSide`. -/
theorem side_eq_0 : specSide 0 .push = (rawSide 0 true).map (·.map spNorm) ∧
    specSide 0 .pull = (rawSide 0 false).map (·.map spNorm) := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
/-- Table `1`'s push and pull sides are the normalized `rawSide`. -/
theorem side_eq_1 : specSide 1 .push = (rawSide 1 true).map (·.map spNorm) ∧
    specSide 1 .pull = (rawSide 1 false).map (·.map spNorm) := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
/-- Table `2`'s push and pull sides are the normalized `rawSide`. -/
theorem side_eq_2 : specSide 2 .push = (rawSide 2 true).map (·.map spNorm) ∧
    specSide 2 .pull = (rawSide 2 false).map (·.map spNorm) := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
/-- Table `3`'s push and pull sides are the normalized `rawSide`. -/
theorem side_eq_3 : specSide 3 .push = (rawSide 3 true).map (·.map spNorm) ∧
    specSide 3 .pull = (rawSide 3 false).map (·.map spNorm) := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
/-- Table `4`'s push and pull sides are the normalized `rawSide`. -/
theorem side_eq_4 : specSide 4 .push = (rawSide 4 true).map (·.map spNorm) ∧
    specSide 4 .pull = (rawSide 4 false).map (·.map spNorm) := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
/-- Table `5`'s push and pull sides are the normalized `rawSide`. -/
theorem side_eq_5 : specSide 5 .push = (rawSide 5 true).map (·.map spNorm) ∧
    specSide 5 .pull = (rawSide 5 false).map (·.map spNorm) := by
  simp only [specSide, KeccakVmProofs.Tables.sideForms, KeccakVmProofs.Tables.specTable_five,
    Spec.KeccakVm.flushesSha3, KeccakVmProofs.Tables.colIndex_eq_fun, KeccakVmProofs.Tables.sha3Columns_toList,
    String.toList_append, KeccakVmProofs.Tables.toString_string, KeccakVmProofs.Tables.toString_nat,
    Nat.toList_repr, KeccakVmProofs.Tables.toDigits_ten]
  constructor <;> decide +kernel

end Pi1.Complete.Core.Trace.Bus

end
